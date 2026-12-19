# Products of maximum packings of four-sets

Javi Lopez · 18 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](LEAN.md) · [Supplementary checks](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-packing-products/actions/workflows/verify.yml) · [Erdős #719](https://www.erdosproblems.com/719)

## Results

A packing of four-sets has no repeated triple. Write m for its maximum size. Arrange members of the family in m groups of one or two options. The two options in a pair share a triple. Options in different groups share no triple. Hence any choice of one per group is a maximum packing.

Call an option without a partner a single. Two members touch if they have a triple in common, including equality.

- **Theorem 1.** At most 3m triples suffice to cover all members that touch both options in some pair or touch at most one single. In particular this covers the whole family whenever every member touching two or more singles touches both options of some pair.
- **Theorem 2.** With at most two singles, 3m triples always suffice to cover the whole family.

These structural conditions allow unbounded packing size and face multiplicity. Section 10 gives a partial solution of the Erdős–Sauer decomposition problem for tetrahedron families satisfying the tests component by component, and explains the higher-rank implication through links.

## Proof

A local obstruction at a single has six distinct witnesses. When its four lists have distinct tips we use a bipartite matching. For lists drawing on two recurring tips we share triples across witnesses and use a three-coloring. The two-single argument permits prescribing two directions at the first single, using at most four of the six options available at the second.

The [Lean proof](LEAN.md) establishes both theorems and Section 10, including mixtures of the two product criteria and their use in higher-rank links. [Theorem 1 in cardinalities](formal/ProOneStatement.lean) contains no auxiliary witness hypotheses. The formal proof of Theorem 2 sharpens the four-witness bound in Section 4 to **three** by fixing one pivot. The Python examples are separate from the formal proof.

## Reproduction and attribution

Run `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. No third-party Python packages are needed. Full details are in [checks/README.md](checks/README.md). To rebuild the PDF, run `tectonic --untrusted paper.tex` with the TeX Gyre fonts available in the TeX bundle. A rebuild may change the PDF bytes.

The [source notes](THIRD-PARTY-NOTICES.md) identify the earlier methods. Javi Lopez directed the work and used OpenAI Codex extensively for research, proof development, testing, coding and writing.

The code is under [MIT](LICENSE). The article, documentation and numerical output are under [CC BY 4.0](LICENSE-DATA).
