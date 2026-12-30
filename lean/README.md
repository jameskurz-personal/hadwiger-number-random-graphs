# HadwigerGnp: Companion Lean 4.37.0 Proof-Engine Library

A standalone Lean 4.37.0 and Mathlib library for the paper [*Concentration of the Hadwiger Number of Random Graphs*](../paper/paper.pdf) by James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)).

## Verify in One Command

```bash
cd lean
./verify_all.sh
```

| Gate | What runs | What it establishes |
| :--- | :--- | :--- |
| 1. Sources | Comment-stripped scan across all 10 library, challenge, and audit files | Lean 4.37.0 is pinned. Every file begins with `module`. Zero `sorry`, `axiom`, `admit`, or `native_decide` across all 9 built proof files (`3,921` built lines; `4,291` total lines including the `370`-line stub). `PalomarChallenge.lean` imports only Mathlib and holds 26 intentional theorem stubs. `PalomarSolution.lean` is pure term-mode (`0 by/sorry/private/native_decide`). |
| 2. Build | `lake build --wfail` and `lake build PalomarChallenge` | All 9 proof-side modules compile cleanly from source with zero warnings and zero errors (`7,755` jobs). |
| 3. Kernel replay | `lake env leanchecker -v HadwigerGnp PalomarSolution Audit` | The Lean kernel independently replays and accepts all 9 built modules from compiled `.olean` files. |
| 4. Axioms | `lake env lean Audit.lean` + `tools/AxiomSweep.lean` | All 135 named declarations in `Audit.lean` (`71` core + `26` Palomar twins + `38` crossover/dense/Gaussian declarations) and all `425` project constants (`50,246` reachable constants including Mathlib and core) depend strictly on `[propext, Classical.choice, Quot.sound]`. |
| 5. Statements | `tools/KernelCompare.lean comparator_hadwiger_gnp.json` | All 26 flagship theorem types and all 33 transparent definitions (type and value) in `PalomarSolution.lean` match `PalomarChallenge.lean` with 0 mismatches. |

**Requirements:** [elan](https://github.com/leanprover/elan), `git`, and Python 3. Prebuilt Mathlib `.olean` files are fetched via `lake exe cache get`. Logs are written to `.lake/verify/`.

## Scope (Explicit Boundary)

This library machine-checks **109 finite combinatorial, negative-association, scalar-algebraic, convexity, and one-dimensional Gaussian measure theorems** (plus 26 verbatim Palomar-packaged twins; **135 audited declarations total**). It **does not** formalize random graphs $G(n, M)$ or $G(n, p)$, clique minors, second-moment sums, Stirling/Edgeworth expansions, Karp–Sipser's theorem, or the asymptotic Theorems 1–4. All random-graph limit theorems are proved on paper in [`../paper/paper.pdf`](../paper/paper.pdf).

## Module Map

| File | Lines | Audited Decls | Coverage |
| :--- | ---: | ---: | :--- |
| `HadwigerGnp/BlockNegativeAssociation.lean` | 781 | 15 | Block-conditioned negative association, Joag-Dev–Proschan Property P7 on finite Boolean products, multi-block upper bound, exact marginal factor, log-ratio bound |
| `HadwigerGnp/DecouplingAndPivotal.lean` | 523 | 12 | Connectivity–adjacency overlap and Cauchy–Schwarz decoupling, pivotal-edge double-counting over `Finset.powersetCard`, edge-count domination, extension principle |
| `HadwigerGnp/NonEquitableDeficit.lean` | 546 | 14 | Non-equitable deficit identity $k_s + D_- = m + D_+$, large-block lower bound $k_d \ge k - 2D_+$, pigeonhole bound, deterministic pair-overlap gap $d(e,f) \le s^2 - s$ |
| `HadwigerGnp/V1PolynomialAndC2.lean` | 447 | 16 | $V_1$ polynomial non-positivity, Stage-2 $S^2$ and orthogonal falling-factorial double cancellations, outside pivotal-vertex bounds |
| `HadwigerGnp/RegimeBAndGaussianScale.lean` | 478 | 14 | 2D Regime B algebraic identity, transition-window standard deviation algebra, standard normal PDF normalization, two-point non-concentration bound |
| `HadwigerGnp/RemCrossoverAndDense.lean` | 454 | 38 | Exact $-x/2$ conditioning polynomial; constrained-prefix penalty $C(A, V) = (\sqrt{V/2} - \sqrt{A_+})_+^2$ (variational formula, monotonicity, convexity, derivative, square-root modulus); capped second-moment identity and corners; dense $\beta = 1$ constant $(1 + \gamma + \gamma^2/2)/2 \in (0.8639, 0.8641)$ and block-count inequality; crossover slope bounds; clipped rounded Gaussian tails and strict two-point non-concentration |
| `HadwigerGnp.lean` | 42 | -- | Root import module |
| `PalomarSolution.lean` | 350 | 26 | Pure term-mode verbatim forwarding wrappers for `PalomarChallenge.lean` |
| `Audit.lean` | 300 | -- | `#check` + `#print axioms` across all 135 audited declarations |
| **Built subtotal (9 modules, 0 `sorry`)** | **3,921** | **135** | **135/135 audited in `Audit.lean`; 9/9 replayed by `leanchecker`** |
| `PalomarChallenge.lean` (stub) | 370 | (26 stubs) | Mathlib-only statement stub (26 intentional `sorry`s by design) |
| `tools/AxiomSweep.lean` & `tools/KernelCompare.lean` | 158 | -- | Standalone kernel verification runners (Gates 4 and 5) |

See [`formalization.yaml`](formalization.yaml) for machine-readable alignment metadata.
