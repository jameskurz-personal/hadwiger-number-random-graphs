# Concentration of the Hadwiger Number of Random Graphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Once the edge count is fixed, the largest clique minor in a dense random graph almost always has one of two consecutive sizes. To find such a minor, look for disjoint connected groups with at least one edge between every two groups.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 statements](lean/PalomarChallenge.lean) · [Verification scripts](verify/)

## Main theorems

For fixed edge probability $p \in (0, 1)$, Bollobás, Catlin, and Erdős (1980) showed that the Hadwiger number $h(G(n, p))$ is $(1 + o(1)) n / \sqrt{\log_{1/(1-p)} n}$ with high probability (extended to sparse densities by Fountoulakis, Kühn, and Osthus (2008), with expansion bounds by Krivelevich and Sudakov (2009)), while vertex-exposure martingales bound its spread only at scale $\sqrt{n}$. Conditioning on the edge count separates the intrinsic location from global edge-count fluctuations.

- **Fixed edge count (Theorem 1).** For $0 < p \le 1 - \varepsilon$ with $-\ln(1 - p)\ln n / (\ln\ln n)^2 \to \infty$ (in particular at every fixed density) and $M = p\binom{n}{2} + O(n)$, $h(G(n, M))$ concentrates on two deterministic consecutive integers $\{T - 1, T\}$ with high probability along the full sequence $n \to \infty$. The acceptance test determining $T$ incorporates the constrained-prefix crossover penalty $C(A, V) = (\sqrt{V/2} - \sqrt{\max(A, 0)})_+^2$. For fixed $p$ at $M_0(n) = \lfloor p\binom{n}{2}\rfloor$, one-point concentration holds on a set of natural density $1$.
- **Independent edges at fixed density (Theorem 2).** In binomial $G(n, p)$ for fixed $p \in (0, 1)$, $h(G(n, p))$ lies in the conditional pair $\{T(e(G)) - 1, T(e(G))\}$ with high probability along all $n$. Away from scale jumps it follows a rounded Gaussian law, and at jumps a clipped rounded Gaussian law. Two-point concentration holds along a subsequence if and only if $n/n_s \to \infty$ and $(n_{s+1} - n)/s^2 \to \infty$.
- **Sparse and critical regimes (Theorem 3).** When $p \to 0$ with $p \gg (\ln\ln n)^2 / \ln n$, $h(G(n, p))$ is two-point concentrated along the full sequence, with natural-density-$1$ one-point concentration for $p = 1/\ln\ln n$ and $p = c(\ln n)^{-C}$ ($0 < C < 1$) in both $G(n, p)$ and $G(n, M)$ ($M = p\binom{n}{2} + o(n)$). At the critical percolation boundary $p = 1/n$, each of $h \in \{3, 4, 5\}$ has probability bounded away from zero.
- **Very dense graphs (Theorem 4).** For $1 - p = n^{-\beta}$ with fixed $\beta > 0$, $h(G(n, p))/n \to 1/\lceil\beta^{-1/2}\rceil$ in probability for $\beta \neq 1$, and $h(G(n, p))/n \to (1 + \gamma + \gamma^2/2)/2 \approx 0.86398$ ($\gamma e^\gamma = 1$) at $\beta = 1$. Across the window $1 - p = c/n$ ($c > 0$ fixed), $0 \le \lfloor (n + \alpha(\overline{G}))/2\rfloor - h(G) = O_{\mathbb{P}}(1)$, giving a continuous transition from $1$ down to $1/2$ governed by the limiting independence ratio of $G(n, c/n)$.

## Reproducing the checks

```sh
./verify_all.sh --python-only
```

To run both the Python checks and the Lean 4.37.0 build and audit (requires [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh
```

See [`lean/README.md`](lean/README.md) for the Lean module map and verification details.

## Layout

- [`paper/`](paper/): Manuscript (`paper.tex` and `paper.pdf`).
- [`lean/`](lean/): Lean 4.37.0 library (`HadwigerGnp`) checking finite combinatorial, negative-association, scalar-algebraic, convexity, and one-dimensional Gaussian components used in the proofs.
- [`verify/`](verify/): Five deterministic Python scripts checking finite graphs, high-precision crossover calculations, binomial jump laws, the critical $K_5$-minor witness $Q_{10}$, and Karp–Sipser leaf removal.

## About

**Scope.** The Lean 4.37.0 library machine-checks finite combinatorial, negative-association, scalar-algebraic, convexity, and one-dimensional Gaussian lemmas (see [`lean/README.md`](lean/README.md)). It does not formalize random-graph probability spaces $G(n, M)$ or $G(n, p)$, clique minors, second-moment sums, Karp–Sipser's theorem, or Theorems 1–4, which are proved on paper in [`paper/paper.pdf`](paper/paper.pdf).

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, exposition, verification scripts, and Lean code. I have not checked every line of every written proof by hand, and the manuscript has not yet undergone external human peer review. I take responsibility for the claims and welcome corrections at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code and Lean files are released under the [MIT License](LICENSE). The manuscript, figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is in [CITATION.cff](CITATION.cff). Archival lineage: [Zenodo Concept DOI 10.5281/zenodo.25645471](https://doi.org/10.5281/zenodo.25645471) (`v1.0.0`: [25645472](https://doi.org/10.5281/zenodo.25645472)) and [Hexagon 2612.08099](https://hexagonmath.org/2612.08099).
