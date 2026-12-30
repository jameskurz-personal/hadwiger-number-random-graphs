module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-!
# Constrained-prefix crossover, the dense `β = 1` constant, and the binomial pushforward

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

This module checks the *scalar and one-dimensional Gaussian* parts of the all-`n` argument:

* Part A: the conditioning polynomial with the displayed `-x/2` term;
* Part B: the penalty `C(A, V) = (√(V/2) - √(max A 0))₊²`: variational formula, monotonicity,
  convexity in `A`, slope, and square-root modulus of continuity;
* Part C: the capped second-moment identity and its two corner conditions;
* Part D: the Karp-Sipser constant `(1 + γ + γ²/2)/2`, `γ e^γ = 1`, and the block count bound;
* Part E: slope identities and the law of `⌊t + σ Z⌋`, with and without the clip at `⌊n/s⌋`.

It does not formalize random graphs, clique minors, the second-moment sums, or any limit theorem.
-/

@[expose] public section

namespace HadwigerGnp.RemCrossover

open Real Set MeasureTheory ProbabilityTheory

/-! ### Part A: the conditioning polynomial -/

/-- The coefficient of `D²/v` in the prefix second moment, with the exact term `-x/2`. -/
theorem conditioning_polynomial (x : ℝ) :
    1 - (2 - x ^ 2) ^ 2 / 2 + (1 - x) ^ 2 - x / 2 = -(x * (1 - x) * (5 - x - x ^ 2)) / 2 := by
  ring

/-- It is at most `-(3/2) x (1 - x)` on `[0, 1]`. -/
theorem conditioning_polynomial_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - (2 - x ^ 2) ^ 2 / 2 + (1 - x) ^ 2 - x / 2 ≤ -(3 / 2) * (x * (1 - x)) := by
  rw [conditioning_polynomial]
  have h : 0 ≤ x * (1 - x) := mul_nonneg h0 (by linarith)
  have h2 : 3 ≤ 5 - x - x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h]

/-- Exact gap to the version with `-x²/2`. -/
theorem conditioning_polynomial_gap (x : ℝ) :
    (1 - (2 - x ^ 2) ^ 2 / 2 + (1 - x) ^ 2 - x ^ 2 / 2) -
      (1 - (2 - x ^ 2) ^ 2 / 2 + (1 - x) ^ 2 - x / 2) = x * (1 - x) / 2 := by
  ring

/-! ### Part B: the constrained-prefix penalty -/

/-- `C(A, V) = (√(V/2) - √(max A 0))₊²`. -/
noncomputable def penalty (A V : ℝ) : ℝ := (max (√(V / 2) - √(max A 0)) 0) ^ 2

theorem penalty_nonneg (A V : ℝ) : 0 ≤ penalty A V := sq_nonneg _

theorem penalty_of_nonpos {A V : ℝ} (hA : A ≤ 0) (hV : 0 ≤ V) : penalty A V = V / 2 := by
  unfold penalty
  rw [max_eq_right hA, sqrt_zero, sub_zero, max_eq_left (sqrt_nonneg _),
    sq_sqrt (by positivity)]

theorem penalty_eq_zero {A V : ℝ} (h : V / 2 ≤ A) : penalty A V = 0 := by
  unfold penalty
  have : √(V / 2) ≤ √(max A 0) := sqrt_le_sqrt (h.trans (le_max_left _ _))
  rw [max_eq_right (by linarith)]
  norm_num

theorem penalty_pos {A V : ℝ} (hV : 0 < V) (h : A < V / 2) : 0 < penalty A V := by
  unfold penalty
  have : √(max A 0) < √(V / 2) :=
    sqrt_lt_sqrt (le_max_right _ _) (max_lt h (by positivity))
  exact pow_pos (lt_max_of_lt_left (by linarith)) 2

/-- The expanded formula in the active range. -/
theorem penalty_active {A V : ℝ} (hA : 0 ≤ A) (h : A ≤ V / 2) :
    penalty A V = V / 2 + A - √(2 * A * V) := by
  unfold penalty
  have hV : 0 ≤ V / 2 := hA.trans h
  have hs : √A ≤ √(V / 2) := sqrt_le_sqrt h
  have hm : √(V / 2) * √A = √(2 * A * V) / 2 := by
    rw [← sqrt_mul hV, show V / 2 * A = 2 * A * V / 2 ^ 2 by ring,
      sqrt_div' _ (by positivity), sqrt_sq (by norm_num)]
  rw [max_eq_left hA, max_eq_left (by linarith), sub_sq, sq_sqrt hV, sq_sqrt hA]
  linarith

theorem penalty_antitone (V : ℝ) : Antitone fun A => penalty A V := by
  intro A A' h
  have h1 : √(max A 0) ≤ √(max A' 0) := sqrt_le_sqrt (max_le_max_right 0 h)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2

theorem penalty_mono (A : ℝ) : Monotone fun V => penalty A V := by
  intro V V' h
  have h1 : √(V / 2) ≤ √(V' / 2) := sqrt_le_sqrt (by linarith)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2

/-- Variational formula: the penalty is the least Gaussian cost `(√V - u)²/2` among
displacements `u` that the prefix budget allows, `u²/2 ≤ A`. -/
theorem penalty_isLeast {A V : ℝ} (hA : 0 ≤ A) :
    IsLeast ((fun u : ℝ => (√V - u) ^ 2 / 2) '' {u | u ^ 2 / 2 ≤ A}) (penalty A V) := by
  have hV2 : √V = √2 * √(V / 2) := by
    rw [← sqrt_mul (by norm_num)]
    congr 1
    ring
  have hA2 : √(2 * A) = √2 * √A := sqrt_mul (by norm_num) A
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hp : penalty A V = (max (√V - √(2 * A)) 0) ^ 2 / 2 := by
    unfold penalty
    rw [max_eq_left hA, hV2, hA2, ← mul_sub]
    have : max (√2 * (√(V / 2) - √A)) 0 = √2 * max (√(V / 2) - √A) 0 := by
      rw [mul_max_of_nonneg _ _ (sqrt_nonneg 2), mul_zero]
    rw [this, mul_pow, h2]
    ring
  rw [hp]
  constructor
  · refine ⟨min (√V) (√(2 * A)), ?_, ?_⟩
    · have h0 : 0 ≤ min (√V) (√(2 * A)) := le_min (sqrt_nonneg _) (sqrt_nonneg _)
      have h1 := pow_le_pow_left₀ h0 (min_le_right (√V) (√(2 * A))) 2
      rw [sq_sqrt (by positivity)] at h1
      change min (√V) (√(2 * A)) ^ 2 / 2 ≤ A
      linarith
    · change (√V - min (√V) (√(2 * A))) ^ 2 / 2 = _
      rcases le_total (√V) (√(2 * A)) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
      · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : u ≤ √(2 * A) := le_sqrt_of_sq_le (by
      have : u ^ 2 / 2 ≤ A := hu
      linarith)
    change _ ≤ (√V - u) ^ 2 / 2
    rcases le_total (√V) (√(2 * A)) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      have := sq_nonneg (√V - u)
      linarith
    · rw [max_eq_left (sub_nonneg.mpr h)]
      have := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left hu' (√V)) 2
      linarith

/-- The penalty is convex in the prefix margin on `[0, ∞)`. -/
theorem penalty_convexOn (V : ℝ) : ConvexOn ℝ (Ici 0) fun A => penalty A V := by
  refine ⟨convex_Ici 0, ?_⟩
  intro A hA B hB a b ha hb hab
  have hA' : (0 : ℝ) ≤ A := hA
  have hB' : (0 : ℝ) ≤ B := hB
  have hc := strictConcaveOn_sqrt.concaveOn.2 hA hB ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  have hAB : 0 ≤ a * A + b * B := add_nonneg (mul_nonneg ha hA') (mul_nonneg hb hB')
  unfold penalty
  rw [max_eq_left hA', max_eq_left hB', max_eq_left hAB]
  set c := √(V / 2)
  set X := max (c - √A) 0
  set Y := max (c - √B) 0
  have hX : c - √A ≤ X := le_max_left _ _
  have hY : c - √B ≤ Y := le_max_left _ _
  have hX0 : 0 ≤ X := le_max_right _ _
  have hY0 : 0 ≤ Y := le_max_right _ _
  have h1 : max (c - √(a * A + b * B)) 0 ≤ a * X + b * Y := by
    apply max_le _ (by positivity)
    have e : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY hb]
  calc (max (c - √(a * A + b * B)) 0) ^ 2 ≤ (a * X + b * Y) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) h1 2
    _ ≤ a * X ^ 2 + b * Y ^ 2 := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X - Y))]

/-- Slope in the active range: `∂C/∂A = 1 - √(V/2)/√A`, which is negative there. -/
theorem penalty_hasDerivAt {A V : ℝ} (hA : 0 < A) (h : A < V / 2) :
    HasDerivAt (fun x => penalty x V) (1 - √(V / 2) / √A) A := by
  have hs : √A ≠ 0 := (sqrt_pos.mpr hA).ne'
  have h1 : HasDerivAt (fun x => (√(V / 2) - √x) ^ 2) (1 - √(V / 2) / √A) A := by
    have := ((hasDerivAt_sqrt hA.ne').const_sub (√(V / 2))).pow 2
    convert this using 1
    field_simp
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hA h] with x hx
  unfold penalty
  have : √x ≤ √(V / 2) := sqrt_le_sqrt hx.2.le
  rw [max_eq_left hx.1.le, max_eq_left (by linarith)]

theorem penalty_slope_neg {A V : ℝ} (hA : 0 < A) (h : A < V / 2) :
    1 - √(V / 2) / √A < 0 := by
  have : 1 < √(V / 2) / √A :=
    (one_lt_div (sqrt_pos.mpr hA)).mpr (sqrt_lt_sqrt hA.le h)
  linarith

/-- Uniform square-root modulus, valid across both ends of the active range. -/
theorem penalty_modulus {A A' V : ℝ} (h : A ≤ A') :
    penalty A V - penalty A' V ≤ √(2 * V) * √(A' - A) := by
  unfold penalty
  set c := √(V / 2)
  set x := √(max A 0)
  set y := √(max A' 0)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hc : 0 ≤ c := sqrt_nonneg _
  have hxy : x ≤ y := sqrt_le_sqrt (max_le_max_right 0 h)
  have hd : y ≤ x + √(A' - A) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : x ^ 2 = max A 0 := sq_sqrt (le_max_right _ _)
    have e2 : √(A' - A) ^ 2 = A' - A := sq_sqrt (by linarith)
    have e3 : max A' 0 ≤ max A 0 + (A' - A) :=
      max_le (by linarith [le_max_left A 0]) (by linarith [le_max_right A 0])
    nlinarith [mul_nonneg hx (sqrt_nonneg (A' - A))]
  have hcV : √(2 * V) = 2 * c := by
    rw [show 2 * V = 2 ^ 2 * (V / 2) by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  rw [hcV]
  set p := max (c - x) 0
  set q := max (c - y) 0
  have hp : p ≤ c := max_le (by linarith) hc
  have hq : q ≤ c := max_le (by linarith) hc
  have hq0 : 0 ≤ q := le_max_right _ _
  have hp0 : 0 ≤ p := le_max_right _ _
  have hpq : p - q ≤ √(A' - A) := by
    have : p ≤ q + √(A' - A) :=
      max_le (by linarith [le_max_left (c - y) 0]) (by positivity)
    linarith
  have hqp : q ≤ p := max_le_max_right 0 (by linarith)
  nlinarith [mul_le_mul hpq (show p + q ≤ 2 * c by linarith) (by positivity) (sqrt_nonneg _)]

/-! ### Part C: the capped second moment and its corners -/

theorem capped_identity (x y V : ℝ) :
    (x * (1 - y) + 3 / 2 - x * (2 - y)) * V = V / 2 + (1 - x) * V := by
  ring

/-- Main exponent of eq. (16) plus the capped gain. -/
noncomputable def cappedExponent (l0 l1 A B F V x y : ℝ) : ℝ :=
  -x * (1 - x) * l0 - y * (1 - y) * l1 - x * (1 - y) * A - y * (1 - x) * B - x * y * F +
    (x * (1 - y) + 3 / 2 - x * (2 - y)) * V

/-- Shared prefix, fresh completion: negative exactly when `A > V/2`. -/
theorem corner_prefix (l0 l1 A B F V : ℝ) :
    cappedExponent l0 l1 A B F V 1 0 < 0 ↔ V / 2 < A := by
  unfold cappedExponent
  constructor <;> intro h <;> linarith

/-- Exponent of the extension second moment, main terms of eq. (11). -/
noncomputable def extensionExponent (E V l y : ℝ) : ℝ :=
  -y * (E - V / 2) - y * (1 - y) * (l - V / 2)

/-- Fully shared completion: negative exactly when `E > V/2`. -/
theorem corner_extension (E V l : ℝ) : extensionExponent E V l 1 < 0 ↔ V / 2 < E := by
  unfold extensionExponent
  constructor <;> intro h <;> linarith

/-- With the extension margin `E > V/2` and quadratic coefficient `l ≥ V/2`,
the extension exponent is negative on `(0, 1]`. -/
theorem extension_neg {E V l y : ℝ} (hE : V / 2 < E) (hl : V / 2 ≤ l) (h0 : 0 < y)
    (h1 : y ≤ 1) : extensionExponent E V l y < 0 := by
  unfold extensionExponent
  have := mul_pos h0 (sub_pos.mpr hE)
  have := mul_nonneg (mul_nonneg h0.le (sub_nonneg.mpr h1)) (sub_nonneg.mpr hl)
  linarith

/-! ### Part D: the dense case `β = 1` -/

theorem gamma_exists_unique : ∃! g : ℝ, 0 < g ∧ g * exp g = 1 := by
  have hc : ContinuousOn (fun g : ℝ => g * exp g) (Icc 0 1) := by fun_prop
  have h1 : (1 : ℝ) ∈ Icc ((0 : ℝ) * exp 0) (1 * exp 1) := by
    constructor
    · simp
    · linarith [add_one_le_exp (1 : ℝ)]
  obtain ⟨g, hg, he⟩ := intermediate_value_Icc zero_le_one hc h1
  have he' : g * exp g = 1 := he
  have hpos : 0 < g := by
    rcases hg.1.lt_or_eq with h | h
    · exact h
    · rw [← h] at he'
      simp at he'
  refine ⟨g, ⟨hpos, he'⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  rcases lt_trichotomy k g with h | h | h
  · have := mul_lt_mul h (exp_lt_exp.mpr h).le (exp_pos k) hpos.le
    linarith
  · exact h
  · have := mul_lt_mul h (exp_lt_exp.mpr h).le (exp_pos g) hk.le
    linarith

theorem gamma_lower {g : ℝ} (h : g * exp g = 1) : 0.5671 < g := by
  by_contra hn
  have hg : g ≤ 0.5671 := not_lt.mp hn
  have hb := exp_bound' (x := 0.5671) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  have hu : exp 0.5671 < 1.76315 := by
    refine hb.trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1 : g * exp g ≤ 0.5671 * exp 0.5671 := by
    have := exp_le_exp.mpr hg
    have e1 := exp_pos g
    nlinarith
  linarith

theorem gamma_upper {g : ℝ} (h : g * exp g = 1) : g < 0.5672 := by
  by_contra hn
  have hg : 0.5672 ≤ g := not_lt.mp hn
  have hb := sum_le_exp_of_nonneg (x := 0.5672) (by norm_num) 8
  have hu : 1.7633 < exp 0.5672 := by
    refine lt_of_lt_of_le ?_ hb
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h1 : 0.5672 * exp 0.5672 ≤ g * exp g :=
    mul_le_mul hg (exp_le_exp.mpr hg) (exp_pos _).le (by linarith)
  linarith

/-- The limit of `h/n` at `β = 1`, as a function of `γ`. -/
noncomputable def denseConst (g : ℝ) : ℝ := (1 + g + g ^ 2 / 2) / 2

theorem denseConst_bounds {g : ℝ} (h : g * exp g = 1) :
    0.8639 < denseConst g ∧ denseConst g < 0.8641 := by
  have h1 := gamma_lower h
  have h2 := gamma_upper h
  unfold denseConst
  constructor <;> nlinarith

/-- The ceiling formula evaluates to `1` at `β = 1`. -/
theorem ceiling_formula_at_one : (1 : ℝ) / (⌈(1 : ℝ) ^ (-(1 / 2) : ℝ)⌉₊ : ℝ) = 1 := by
  simp

/-- The true constant lies strictly between the neighbouring values `1/2` and `1`. -/
theorem denseConst_separated {g : ℝ} (h : g * exp g = 1) :
    1 / 2 < denseConst g ∧
      denseConst g < 1 / (⌈(1 : ℝ) ^ (-(1 / 2) : ℝ)⌉₊ : ℝ) := by
  have := denseConst_bounds h
  rw [ceiling_formula_at_one]
  constructor <;> linarith [this.1, this.2]

/-- Counting bound: with `a ≤ α` singleton blocks and `b` larger blocks, `2 (a + b) ≤ n + α`. -/
theorem block_count {n α a b : ℕ} (ha : a ≤ α) (hn : a + 2 * b ≤ n) :
    2 * (a + b) ≤ n + α := by
  omega

/-! ### Part E: slopes and the binomial pushforward -/

/-- `√(2p/(1-p))`: response of the log moment to one standard deviation of the edge count,
in units of `s² ln n` at full coverage. -/
noncomputable def edgeScale (p : ℝ) : ℝ := √(2 * p / (1 - p))

theorem edgeScale_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < edgeScale p :=
  sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Prefix-binding slope: (`β S u` per standard deviation) over (`(1 + κ) u` per step),
requiring `1 + κ > 0` for ordinary division. -/
theorem slope_prefix {S b k u : ℝ} (hu : u ≠ 0) (hk : 0 < 1 + k) :
    b * S * u / ((1 + k) * u) = b * S / (1 + k) := by
  have hk' : 1 + k ≠ 0 := hk.ne'
  field_simp [hu, hk']

/-- Implicit slope of `F - C(A, V)` when `C` has `A`-slope `-l`; `u = s² ln n`, `J` = step of `F`. -/
noncomputable def crossSlope (S b u J l : ℝ) : ℝ := (1 + l * b) * (S * u) / (J + l * u)

/-- At `l = 0` (penalty inactive) with `J = 2 u R'` and `R' > 0`, the slope is `S / (2 R')`. -/
theorem crossSlope_zero {S b u R' : ℝ} (hu : u ≠ 0) (hR : 0 < R') :
    crossSlope S b u (2 * u * R') 0 = S / (2 * R') := by
  unfold crossSlope
  have hR' : R' ≠ 0 := hR.ne'
  field_simp [hu, hR']
  ring

/-- Across the crossover the slope stays between `β S` and `S u / J`. -/
theorem crossSlope_between {S b u J l : ℝ} (hS : 0 ≤ S) (hu : 0 < u) (hJ : 0 < J)
    (hl : 0 ≤ l) (hbJ : b * J ≤ u) :
    b * S ≤ crossSlope S b u J l ∧ crossSlope S b u J l ≤ S * u / J := by
  unfold crossSlope
  have hd : 0 < J + l * u := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hbJ hS]
  · rw [div_le_div_iff₀ hd hJ]
    have h := mul_le_mul_of_nonneg_left hbJ (mul_nonneg (mul_nonneg hS hu.le) hl)
    nlinarith

/-- The crossover slope is antitone in the penalty slope `l`. -/
theorem crossSlope_antitone {S b u J l l' : ℝ} (hS : 0 ≤ S) (hu : 0 < u) (hJ : 0 < J)
    (hl : 0 ≤ l) (hll : l ≤ l') (hbJ : b * J ≤ u) :
    crossSlope S b u J l' ≤ crossSlope S b u J l := by
  unfold crossSlope
  have hl' : 0 ≤ l' := hl.trans hll
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_nonneg (mul_nonneg hS hu.le)
    (mul_nonneg (sub_nonneg.mpr hll) (sub_nonneg.mpr hbJ))
  nlinarith

/-- An affine margin with positive step is nonnegative exactly up to the rounded threshold. -/
theorem margin_iff_le_floor {step t c z : ℝ} (hs : 0 < step) (j : ℤ) :
    0 ≤ step * (t - j) + step * c * z ↔ j ≤ ⌊t + c * z⌋ := by
  rw [Int.le_floor, show step * (t - j) + step * c * z = step * (t + c * z - j) by ring,
    mul_nonneg_iff_of_pos_left hs, sub_nonneg]

/-- Tail of the rounded threshold under any law `μ`. -/
theorem pushforward_tail (μ : Measure ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) (j : ℤ) :
    μ {z | j ≤ ⌊t + c * z⌋} = μ (Ici ((j - t) / c)) := by
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_Ici, Int.le_floor, div_le_iff₀ hc]
  constructor <;> intro h <;> linarith

/-- Tail of the clipped law: above the cap it is empty, below it nothing changes. -/
theorem clipped_tail (μ : Measure ℝ) (t c : ℝ) (N j : ℤ) :
    μ {z | j ≤ min N ⌊t + c * z⌋} = if j ≤ N then μ {z | j ≤ ⌊t + c * z⌋} else 0 := by
  split_ifs with h
  · simp [le_min_iff, h]
  · simp [le_min_iff, h]

/-- The standard normal law charges every half-line `(-∞, a)`. -/
theorem gaussian_Iio_pos (a : ℝ) : 0 < gaussianReal 0 1 (Iio a) := by
  have := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero)).isOpenPosMeasure
  exact isOpen_Iio.measure_pos _ nonempty_Iio

/-- No two consecutive integers carry the clipped rounded Gaussian, for any `σ > 0`. -/
theorem clipped_two_point_lt_one {c : ℝ} (hc : 0 < c) (t : ℝ) (N a : ℤ) :
    gaussianReal 0 1 {z | min N ⌊t + c * z⌋ = a ∨ min N ⌊t + c * z⌋ = a + 1} < 1 := by
  set b : ℝ := ((min N a : ℤ) - t) / c
  have hsub : {z | min N ⌊t + c * z⌋ = a ∨ min N ⌊t + c * z⌋ = a + 1} ⊆ (Iio b)ᶜ := by
    intro z hz hzb
    have hz1 : c * z < (min N a : ℤ) - t := by
      have : z < ((min N a : ℤ) - t) / c := hzb
      rw [lt_div_iff₀ hc] at this
      linarith
    have hf : ⌊t + c * z⌋ < min N a := Int.floor_lt.mpr (by linarith)
    have h1 : ⌊t + c * z⌋ < N := hf.trans_le (min_le_left _ _)
    have h2 : ⌊t + c * z⌋ < a := hf.trans_le (min_le_right _ _)
    have h3 : min N ⌊t + c * z⌋ = ⌊t + c * z⌋ := min_eq_right h1.le
    rcases hz with h | h <;> omega
  refine (measure_mono hsub).trans_lt ?_
  rw [prob_compl_eq_one_sub measurableSet_Iio]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (gaussian_Iio_pos b).ne'

/-- The same without the clip. -/
theorem two_point_lt_one {c : ℝ} (hc : 0 < c) (t : ℝ) (a : ℤ) :
    gaussianReal 0 1 {z | ⌊t + c * z⌋ = a ∨ ⌊t + c * z⌋ = a + 1} < 1 := by
  refine lt_of_le_of_lt (measure_mono ?_) (clipped_two_point_lt_one hc t (a + 1) a)
  intro z hz
  have hz' : ⌊t + c * z⌋ = a ∨ ⌊t + c * z⌋ = a + 1 := hz
  change min (a + 1) ⌊t + c * z⌋ = a ∨ min (a + 1) ⌊t + c * z⌋ = a + 1
  omega

/-- A slope with `σ K < 1/2` leaves at most two consecutive values over `|z| ≤ K`. -/
theorem two_values_of_small_slope {c K : ℝ} (hc : 0 ≤ c) (h : c * K < 1 / 2) (t : ℝ) :
    ∃ a : ℤ, ∀ z, |z| ≤ K → ⌊t + c * z⌋ = a ∨ ⌊t + c * z⌋ = a + 1 := by
  refine ⟨⌊t - c * K⌋, fun z hz => ?_⟩
  have hz' := abs_le.mp hz
  have h1 : c * z ≤ c * K := mul_le_mul_of_nonneg_left hz'.2 hc
  have h2 : -(c * K) ≤ c * z := by nlinarith [mul_le_mul_of_nonneg_left hz'.1 hc]
  have l1 : ⌊t - c * K⌋ ≤ ⌊t + c * z⌋ := Int.floor_mono (by linarith)
  have l2 : ⌊t + c * z⌋ < ⌊t - c * K⌋ + 2 := by
    rw [Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (t - c * K)]
  omega

end HadwigerGnp.RemCrossover
