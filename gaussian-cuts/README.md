# Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation

**[ZiBo Diao](https://github.com/diaozb) · Tsinghua University**

[Paper](paper.pdf) · [LaTeX](source.zip) · [Supplementary proofs in Chinese](supplement.pdf) · [中文原稿](proof.md) · [BibTeX](../CITATIONS.bib)

Theorem A gives a Gaussian cut formula for subgroup codes of finite groups. Theorems B and C describe a sixteen-party example whose full cut profile lies outside the stabilizer cone, although every fixed merger admits a binary realization. The matching code can depend on the merger.

## Reproduction

Extract the source archive and run `pdflatex -no-shell-escape main.tex` three times. To rebuild the supplementary proofs, run `xelatex -no-shell-escape supplement.tex` twice with the TeX Live Chinese collection installed.

The [finite checks](checks/) cover a 960-word example, a group of order 2,048, all 65,536 subsets and all 120 pairwise mergers. They do not verify the general Gaussian cut theorem. Sections 21–23 of the supplement discuss the separation and coarsening results. Section 25 describes the dependencies and limitations.
