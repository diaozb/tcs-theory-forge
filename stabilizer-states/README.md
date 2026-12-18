# The Tensor Spectrum of Stabilizer States and the Failure of Cancellation

**[Zibo Diao](https://github.com/diaozb) · Tsinghua University**

[Paper](paper.pdf) · [LaTeX](source.zip) · [中文完整推导](proof.md) · [BibTeX](../CITATIONS.bib)

For an odd cycle of length at least five, can three copies of a graph state admit a decomposition into just two indecomposable states? Section 5 treats the cancellation question. Section 4 derives the spectrum identity. The geometric evaluation uses the [abelian cut formula](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7050). The odd-cycle argument is independent of that input.

## Reproduction

Extract the source archive and run `pdflatex -no-shell-escape main.tex` three times. The bibliography is included.

The [finite checks](checks/) cover mixed local groups, odd cycles and path examples. The [phase](checks/phase/) and [cycle](checks/odd_ring/) formalizations cover algebraic subclaims. Run each `check.py` with `--lean PATH_TO_LEAN` using Lean 4.34.1 and compare the output with the corresponding `verification.json`. The formalizations leave the general Hilbert-space and analytic arguments to the paper.
