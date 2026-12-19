# Source notes

The independent options argument adapts Nguyen Minh Vuong's Lemma 2.2 for triangle packings. We use the four-set exchange setting and the link reduction of Cinna Davis and contributors. The paper describes these connections.

- [Erdős, Section IV.3](https://users.renyi.hu/~p_erdos/1981-16.pdf#page=8)
- [Aharoni and Zerbib, A generalization of Tuza’s conjecture](https://arxiv.org/abs/1611.07497)
- [Vuong, A third of the way from 3 to 2, Lemma 2.2](https://arxiv.org/abs/2612.12882)
- [Davis and contributors, multiplicity three](https://github.com/1337isnot1337/solved-conjectures/blob/f52a94a8521f3c746e514e5f06e9d9279bb65230/docs/research-results/erdos-sauer-multiplicity/MULTIPLICITY.md)
- [Davis and contributors, link reduction](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md)

The local checks are independently written. The workflow invokes GitHub's checkout and artifact actions by pinned commit.

The general definitions, decomposition lemmas and build scripts reuse the author’s [previous Lean project](https://github.com/Javilop/erdos-719-twenty-three/tree/1cdd2979f1fab9fd198f8cba680d5607010e5f8e) under MIT. The product proofs are new. The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.

The modules ProOneDivisions, ProOneOrderedLinks and ProOneCones reuse the author's [link project](https://github.com/Javilop/erdos-719-link-covers/tree/6929656f4423321bcf5b69bb7e81b2a28060f6a1/formal) under MIT. The module names and local import paths were adjusted. Theorem 1 uses the [finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Combinatorics/Hall/Finite.lean) and [bipartite double counting](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Combinatorics/Enumerative/DoubleCounting.lean) in Mathlib.
