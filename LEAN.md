# Two singles in Lean 4

[Paper](paper.pdf) · [Theorem 2](formal/ProductTwo.lean) · [Decomposition](formal/ProductBridge.lean) · [Public workflow](https://github.com/Javilop/erdos-719-packing-products/actions/workflows/verify.yml)

## Scope

The proof in Lean covers Theorem 2 and its direct consequence for triple systems in Section 10. It applies to arbitrary finite families of four-sets, with no bound on their order or packing number. It needs a maximum product with at most two singles in each independent piece. It uses no numerical tables or externally certified hypotheses. The full Theorem 1 with arbitrarily many singles, and the extension through links, are written arguments in the paper.

The following declarations are in the namespace `Sauer.Products`.

- [`Choices`](formal/ProductChoices.lean) takes a family F, a maximum packing M, a finite index set s and a map G from indices to groups. There are exactly as many positions as members of M. Every group is nonempty and contained in F. Distinct groups avoid one another across all choices. Thus every transversal is maximum. The lemma `Choices.one_position` in [ProductList](formal/ProductList.lean) shows that two rows of one group necessarily touch. No enumeration of maximum products is assumed.
- [`Choices.atMostTwo`](formal/ProductTwo.lean) adds that the members of F have size four, the groups have at most two options each and at most two groups have exactly one. It produces a family of triples of size at most three times the size of M covering every member of F. The empty family is allowed.
- [`TwoSingleProduct`](formal/ProductBridge.lean) uses the groups themselves as indices. Nonempty groups at distinct positions cannot coincide, by cross-avoidance. [`ByPieces`](formal/ProductBridge.lean) allows a union of families without contacts between them. Each piece must have its own product as above. The theorem `joined` combines their covers and packings.
- [`erdos_719_products`](formal/ProductBridge.lean) applies that result to the family of **all** tetrahedra of a triple system. Its conclusion uses the five original [Formal Conjectures definitions](formal/Statement.lean). The comparison script specialises the upstream statement to rank three and checks the addition of exactly the displayed product hypothesis. This is a restricted result on [Erdős #719](https://www.erdosproblems.com/719).

## A shorter prescription in Section 4

The proof in [ProductPivot](formal/ProductPivot.lean), [ProductHelpers](formal/ProductHelpers.lean) and [ProductOrder](formal/ProductOrder.lean) needs at most **three** paired groups where the paper allows four. Take the two lists A and B. If B is empty, the remaining payment goes to the first direction. Otherwise choose a pivot t in B outside A if possible, and any pivot in B if B is contained in A.

For each w in A different from t, use a witness of w against the same t and pay for w in both directions. The list inequality at t bounds the number of these witnesses by three. Distinct w require distinct groups. If t lies outside A, only the second direction needs the last payment. If B is contained in A, the only possible outstanding tip on either side is t. One triple covers it in both directions. Each helper precludes at most one of the six direction pairs at the other single, by [ProductKey](formal/ProductKey.lean).

## Reproduce from a clean checkout

Use Lean and Mathlib v4.33.1 on a system with Git, curl, Python 3 and the Lean toolchain. The workflow installs Lean on Ubuntu using the pinned helper in `ci`. The unmodified paper and the Python examples have their own job.

```bash
sha256sum --check SHA256SUMS
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > ../axioms.txt
python3 -B ../ci/upstream.py --axioms ../axioms.txt
lake env leanchecker --fresh -v Audit
cd ..
python3 -B ci/negative-lean.py
```

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 24 local Lean files counting the audit module. The axiom check reads 92 reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile ten unedited declarations or copies, then change one premise or conclusion per copy. A proof error is required in each changed copy. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
