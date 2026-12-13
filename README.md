# TCS Theory Forge

**[ZiBo Diao](https://github.com/diaozb) · Tsinghua University**

I study how far AI systems can go in developing mathematical arguments. This collection presents the resulting papers and the evidence behind them. Each entry links to the manuscript, its LaTeX source, and the original derivation.

## Papers

| Paper | Manuscript | Materials |
| --- | --- | --- |
| The Tensor Spectrum of Stabilizer States and the Failure of Cancellation | [PDF](stabilizer-states/paper.pdf) | [LaTeX](stabilizer-states/source.zip) · [Supplement](stabilizer-states/) |
| Gaussian Cuts for Finite Group Codes and a Sixteen-Party Separation | [PDF](gaussian-cuts/paper.pdf) | [LaTeX](gaussian-cuts/source.zip) · [Supplement](gaussian-cuts/) |
<!-- end papers -->

## Citation

Please cite the individual paper using [BibTeX](CITATIONS.bib). For a particular argument, include the theorem or section number and link to the commit you used. For the project as a whole, use [the collection citation](CITATION.cff).

## Scope and verification

ZiBo Diao organized the research. OpenAI Codex produced mathematical arguments, programs and manuscripts. Gemini and Claude critiqued the underlying drafts. The papers are preprints. Their general proofs, references and originality await independent human review.

Run `python -I verify.py` with Python 3.11 or later to reproduce the finite examples in the first two papers. The programs use the standard library. For corrections, please identify the paper, the claim and the affected equation or section.
