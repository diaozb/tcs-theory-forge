# Four-Party Stabilizer States: Unique Factorization and a Filtering Gap

**[Zibo Diao](https://github.com/diaozb) · Tsinghua University**

[Paper](paper.pdf) · [LaTeX source](source.zip) · [Original derivation in Chinese](proof.md) · [Finite checks](verify.py) · [BibTeX](../CITATIONS.bib)

## Results

The paper classifies pure qubit stabilizer states shared by at most four labeled parties. Each party may act jointly on all its qubits. Theorems 1–3 give unique factorization under party-local Clifford operations, equality of the Clifford and unitary equivalence relations, and indecomposability against arbitrary pure factors. The five-party example in Theorem 4 is the five-cycle instance of the [earlier odd-cycle construction](https://hexagonmath.org/2612.01744v1).

At local dimension eight, two irreducible binary cubics already give different perfect factors with identical ordinary Euclidean spectral values. Corollary 2 bounds normalized squared fidelity by $1-2^{-34}$ under any product of local linear maps with nonzero output, for every equal positive number of input and target copies. Theorem 7 treats fixed catalysts separately. Its conclusion does not give a uniform gap over catalysts.

## Reproduction

Extract the source archive and run pdfLaTeX on main.tex three times. The bibliography is included. The original Chinese derivation is preserved for comparison. The English paper updates the literature discussion, including [Rudd's unitary rigidity theorem](https://github.com/tavisrudd/ame-lu/tree/a0d1ee564eb3e065b303e6cdaba628515f03375f).

Run the following command from this directory with Python 3.11 or later. Only the standard library is required.

    python -I verify.py

The program checks 288 labelings of the twelve graph representatives in [Englbrecht, Kraft, and Kraus, Figure 4](https://arxiv.org/pdf/2203.04202v2#page=14). Their orbits cover 43 labeled types on two through ten qubits. For two through six qubits per party, the perfect examples have counts 1, 2, 4, 6 and 12. The JSON output includes basis changes and binary coefficient masks for each polynomial power.

## Verification status

Zibo Diao organized the AI-led investigation. The finite checks concern examples. The general proofs and literature comparison await independent human review.
