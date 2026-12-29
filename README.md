# TCS Theory Forge

**[Zibo Diao](https://github.com/diaozb) · Tsinghua University**

I study how far AI systems can go in developing mathematical arguments. This collection presents the resulting papers and the evidence behind them. Each entry links to the manuscript, its LaTeX source, and the original derivation.

## Papers

| Paper | Manuscript | Materials |
| --- | --- | --- |
| The Tensor Spectrum of Stabilizer States and the Failure of Cancellation | [PDF](stabilizer-states/paper.pdf) | [LaTeX](stabilizer-states/source.zip) · [Supplement](stabilizer-states/) |
| Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation | [PDF](gaussian-cuts/paper.pdf) | [LaTeX](gaussian-cuts/source.zip) · [Supplement](gaussian-cuts/) |
| Four-Party Stabilizer States: Unique Factorization and a Filtering Gap | [PDF](four-party-stabilizers/paper.pdf) | [LaTeX](four-party-stabilizers/source.zip) · [Supplement](four-party-stabilizers/) |
| The Exact Detour Formula for Hidden Permutations with Two Controls | [PDF](the-exact-detour-formula-for-hidden-permutations-with-802f9531/paper.pdf) | [LaTeX](the-exact-detour-formula-for-hidden-permutations-with-802f9531/source.zip) · [Supplement](the-exact-detour-formula-for-hidden-permutations-with-802f9531/) |
| A Single-Copy Gap for Tensor Support Functionals on the Boundary | [PDF](a-single-copy-gap-for-tensor-support-functionals-dd2deb7a/paper.pdf) | [LaTeX](a-single-copy-gap-for-tensor-support-functionals-dd2deb7a/source.zip) · [Supplement](a-single-copy-gap-for-tensor-support-functionals-dd2deb7a/) |
| The Minimum Geometric Cost of Quantum Code Spaces | [PDF](the-minimum-geometric-cost-of-quantum-code-spaces-b782beac/paper.pdf) | [LaTeX](the-minimum-geometric-cost-of-quantum-code-spaces-b782beac/source.zip) · [Supplement](the-minimum-geometric-cost-of-quantum-code-spaces-b782beac/) |
| Equal Tensor Spectra and a Uniform Local Filtering Gap | [PDF](equal-tensor-spectra-and-a-uniform-local-filtering-27c90933/paper.pdf) | [LaTeX](equal-tensor-spectra-and-a-uniform-local-filtering-27c90933/source.zip) · [Supplement](equal-tensor-spectra-and-a-uniform-local-filtering-27c90933/) |
<!-- end papers -->

## Citation

Please cite the individual paper using [BibTeX](CITATIONS.bib). For a particular argument, include the theorem or section number and link to the commit you used. For the project as a whole, use [the collection citation](CITATION.cff).

## Scope and verification

Zibo Diao organized the research. OpenAI Codex produced mathematical arguments, programs and manuscripts. Gemini and Claude critiqued the underlying drafts. The papers are preprints. Their general proofs, references and originality await independent human review.

Run `python -I verify.py` with Python 3.11 or later to reproduce the finite examples in the first two papers. Run [the four-party checks](four-party-stabilizers/verify.py) with `python -I four-party-stabilizers/verify.py`. The programs use the standard library. For corrections, please identify the paper, the claim and the affected equation or section.
