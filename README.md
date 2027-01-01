# Finite Euclidean trace criteria for a positive scalar spectral threshold

Grigory I. Rubtsov · Institute for Nuclear Research of the Russian Academy of Sciences · [ORCID](https://orcid.org/0000-0002-6106-2673)

[Preprint (PDF)](paper.pdf) · [LaTeX](paper/main.tex) · [References](paper/references.tex) · [Lean guide](LEAN.md) · [Verification](verification/results.txt) · [Log](log.md)

## What can be read from the traces?

Take one transfer spectrum, with multiplicity and a finite symmetry label. Count every ordered pair in the same class with energy difference in a fixed interval $(a,b)$ and initial state in a cold set carrying probability at least $1-e^{-P/(2(t+1))}$. For $0\le l<a<b<u$ let $J^+$ be the shifted thermal pair sum in $(l,u)$ with no initial restriction.

Theorem 1 constructs a polynomial reading $Y_n$ using class traces at $t+j\eta$, $0\le j\le4n+2$, and two cold normalization traces. Every equal-energy pair contributes zero. With the adaptive degree,

$$
\tfrac12 e^{-2-tb} N \le Y_n \le (u e^{2+u}/a)^2 J^+ + \tfrac14.
$$

Theorem 2 uses a single antisymmetric square instead. For positive transfer kernels and finite abelian symmetry labels this is a weighted variance of an explicit observable on four spatial boundaries. The two degree and leakage estimates are compared in Section 3. The method requires exact traces. Signed polynomial coefficients can lead to severe numerical cancellation.

## Relevance to [PC-141, YM-E2](https://openrsi.foundation/openrsi-physics/yang-mills/YM-E2/)

Theorem 3 gives a conditional lower count at a prescribed transfer momentum, including zero. Under the marked bounds and moment limit in Section 4, a light mass forces at least order $V^{h-1}$ such transitions. Corollary 4 turns a polynomial upper bound on either reading at logarithmic time into a scalar threshold. Theorem 5 constructs exponentially many transitions in a compact free electromagnetic model even at exact momentum and unchanged flux. This limits deductions from thermodynamics alone.

**Open inputs.** The paper does not prove the polynomial upper bound for Wilson spectra, all marked convergence hypotheses for the refining family or transfer to the selected centered trace. It does not solve YM-E2.

## Reproduction

Use Lean 4.35.0 via elan and Python 3 with the standard library. From the repository root run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
bash verification/check.sh
```

The cache command can be omitted if dependencies are already built. The pinned Mathlib revision is in [lakefile.toml](lakefile.toml). The driver runs finite checks, builds 15 modules and replays the local proof terms in the Lean kernel. [LEAN.md](LEAN.md) distinguishes formal inputs and paper arguments.

Rebuild the PDF with `bash paper/build.sh` using TeX Live, Latin Modern and microtype. PDF bytes may depend on the distribution.

## Attribution

See [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) and [NOTICE](NOTICE). Code is under [Apache-2.0](LICENSES/Apache-2.0.txt) and the article and documentation are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt).
