# Endpoint dependence of the spectrum on the integer time scale

John M. Davis · December 12, 2026

[PDF](paper/characteristic-limit-4100.pdf) · [LaTeX](paper/characteristic-limit-4100.tex) · [Lean proof](Characteristic4100.lean) · [Axiom audit](audit.txt)

With the right boundary at ρ(b) in Bohner and Peterson’s printed (4.51), every real parameter is an eigenvalue for the integer example. With the right boundary at b as in AFTS, the same data give an empty spectrum. The two characteristic functions are constant, so the divergence conclusion of Theorem 4.100 fails in each case. The shifted inner product in (4.55) equals one for every pair of parameters. The generalized zero count is zero throughout.

## Build the proof

Install Lean through elan. From the repository root, run the following commands. The toolchain file selects Lean 4.36.0 and the Lake manifest pins all dependencies, including [AFTS revision 28a1f474](https://github.com/timescales-lean/TimeScales/tree/28a1f47482f58a00d91088b7914eacc8bb51e6c1).

```sh
lake exe cache get
lake build
lake env lean Characteristic4100.lean
```

The final command prints the axiom dependencies of eight theorems. Compare its output with the declarations in [audit.txt](audit.txt). Each depends only on `propext`, `Classical.choice`, and `Quot.sound`.

## Build the paper

Use a TeX distribution with amsart, amssymb, geometry, and hyperref. Run pdfLaTeX twice to resolve references.

```sh
cd paper
pdflatex -halt-on-error characteristic-limit-4100.tex
pdflatex -halt-on-error characteristic-limit-4100.tex
```

## Licenses

The Lean source is distributed under [Apache-2.0](LICENSES/Apache-2.0.txt). The paper and LaTeX source are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
