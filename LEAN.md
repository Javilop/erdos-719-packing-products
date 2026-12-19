# Products of maximum packings in Lean 4

[Paper](paper.pdf) · [Theorem 1 in cardinalities](formal/ProOneStatement.lean) · [Theorem 2](formal/ProductTwo.lean) · [Link reduction](formal/ProOneLinks.lean) · [Workflow](https://github.com/Javilop/erdos-719-packing-products/actions/workflows/verify.yml)

## Scope

The formal proof covers Theorems 1 and 2, the sufficient intersection test for singles, the decomposition result for mixed components and the link reduction of Section 10. The results apply to arbitrary finite families. They give sufficient conditions for [Erdős #719](https://www.erdosproblems.com/719). All three restricted decomposition statements use the [Formal Conjectures definitions](formal/Statement.lean).

### Theorem 1

[`Sauer.Products.products_literal`](formal/ProOneStatement.lean) states all the assumptions and conclusions with finite sets, cardinalities and inclusions. Each group consists of one or two members of a family of four-sets. Options at different positions intersect in at most two points. No subfamily with all intersections of distinct members of size at most two has more members than the number of groups.

A choice of one option per group attains this bound. If a pair within a group failed to share a triple, both options together with choices elsewhere would give a larger packing. The passage to a maximum packing is in [ProOneSizes](formal/ProOneSizes.lean) and the one-position argument is in [ProductList](formal/ProductList.lean).

The conclusion pays at most three triples per group. It covers every member T satisfying either test.

- There is a group of size two whose members each share at least three points with T.
- At most one group of size one has a member sharing at least three points with T.

[`Choices.product_cover` and `Choices.product_all`](formal/ProOneTheorem.lean) give the target and the resulting full-cover criterion. [ProOneLiteral](formal/ProOneLiteral.lean) proves that a target missing every whole pair has a unique singleton contact and is local there. [ProOneSpreadOut](formal/ProOneSpreadOut.lean) gives the sufficient condition that distinct singles have at most one common point.

### Sections 5 to 9

All the following steps are internal proofs in the namespace `Sauer.Products.Main`. They take no external witness data, matching or coloring as an assumption.

- **Lists and witnesses.** [Need.classify](formal/ProOneTypes.lean) separates the two list types of a rigid single. [Need.shape](formal/ProOneShape.lean) gives the two initial shapes of a witness. [Crooked.false and Need.watch](formal/ProOneFourth.lean) exclude the second shape by following neighboring pairs of directions. [Need.six](formal/ProOneSix.lean) maps the six two-subsets of a single to distinct paired positions.
- **Simultaneous choices.** [Need.saturated](formal/ProOneSat.lean) determines which group a local contact can meet. [Scene.four](formal/ProOnePack.lean) applies the packing bound to four simultaneous replacements. [Witness.dispute](formal/ProOneConflict.lean) and [Ask.dispute](formal/ProOneCompare.lean) show that a distinct-tip request in conflict with a different label forces both singles to have distinct tips and their outside pairs to intersect.
- **Matching.** The proof first separates the requests a group can honor together. For a remaining distinct-tip single, each of its groups has a conflicting request. [at_most_six](formal/ProOneBound.lean) bounds the demand per group by three labels and at most two singles per label. [choices_D](formal/ProOneHall.lean) double-counts the incidences on arbitrary subfamilies and applies Hall's theorem. [Plan.other](formal/ProOnePlan.lean) keeps those assignments disjoint from groups reserved for repeated tips.
- **Three colors.** [Bags.bound](formal/ProOneToll.lean) counts the triples made of a requested point and both tips. Each occurs at three or more paired groups. [Bags.one_per_pair](formal/ProOneCodes.lean) records a point pair together with its unordered tip pair. Instead of making separate random choices, [cheap_colour](formal/ProOneColour.lean) colors all points at once. Remove all edges incident to one point, color the remainder, and choose a color for that point creating at most one monochromatic edge per three removed edges on average. Distinct tip pairs retain their separate charges even if the point pair coincides.
- **Assembly.** [Scene.charge_pairs](formal/ProOneMaster.lean) covers the contacts of all whole pairs and delivers one requested triple to each rigid single. [Sole.clean](formal/ProOneRedeem.lean) covers the local members with at most three additional triples per single.

### Theorem 2 and its rank-three case

The following declarations are in the namespace `Sauer.Products`.

- [`Choices`](formal/ProductChoices.lean) takes a family F, a maximum packing M, a finite index set s and a map G from indices to groups. There are exactly as many positions as members of M. Every group is nonempty and contained in F. Distinct groups avoid one another across all choices. Thus every transversal is maximum. The lemma `Choices.one_position` in [ProductList](formal/ProductList.lean) shows that two rows of one group necessarily touch. No enumeration of maximum products is assumed.
- [`Choices.atMostTwo`](formal/ProductTwo.lean) adds that the members of F have size four, the groups have at most two options each and at most two groups have exactly one. It produces a family of triples of size at most three times the size of M covering every member of F. The empty family is allowed.
- [`TwoSingleProduct`](formal/ProductBridge.lean) uses the groups themselves as indices. Nonempty groups at distinct positions cannot coincide, by cross-avoidance. [`ByPieces`](formal/ProductBridge.lean) allows a union of families without contacts between them. Each piece must have its own product as above. The theorem `joined` combines their covers and packings.
- [`erdos_719_products`](formal/ProductBridge.lean) applies that result to the family of **all** tetrahedra of a triple system. Its conclusion uses the five original [Formal Conjectures definitions](formal/Statement.lean). The comparison script specialises the upstream statement to rank three and checks the addition of exactly the displayed product hypothesis. This is a restricted result on [Erdős #719](https://www.erdosproblems.com/719).

## A shorter prescription in Section 4

The proof in [ProductPivot](formal/ProductPivot.lean), [ProductHelpers](formal/ProductHelpers.lean) and [ProductOrder](formal/ProductOrder.lean) needs at most **three** paired groups where the paper allows four. Take the two lists A and B. If B is empty, the remaining payment goes to the first direction. Otherwise choose a pivot t in B outside A if possible, and any pivot in B if B is contained in A.

For each w in A different from t, use a witness of w against the same t and pay for w in both directions. The list inequality at t bounds the number of these witnesses by three. Distinct w require distinct groups. If t lies outside A, only the second direction needs the last payment. If B is contained in A, the only possible outstanding tip on either side is t. One triple covers it in both directions. Each helper precludes at most one of the six direction pairs at the other single, by [ProductKey](formal/ProductKey.lean).

## Mixed pieces and higher ranks

[`ByProducts`](formal/ProOneBridge.lean) partitions the tetrahedron family into pieces with no touching members across pieces. Every piece satisfies one of the two product criteria. In particular one can take the touching components. The theorem `erdos_719_by_products` proves the resulting rank-three statement.

[`ProductLinks`](formal/ProOneLinks.lean) records the recursive structure of Section 10. A leaf has face size three and satisfies `ByProducts`, or its family is empty. A branch specifies a point, a reduction of the projected family, a maximum packing M of that projection and a reduction of the family left after deleting members containing the point or a member of M. No cover is part of this input. The declaration `ProductLinks.enough` obtains the cover by induction. The theorem `erdos_719_product_links` concludes the restricted decomposition statement in the upstream variables.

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

The dependency fetch is for a clean directory. It checks out the precise revisions in the manifest. The release includes 68 local Lean files counting the audit module. The axiom check reads 249 reports and permits only `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay is a separate step. The negative controls first recompile twenty-six unedited declarations or copies, then change one premise or conclusion per copy. A proof error is required in each changed copy. Those tests measure sensitivity of these proofs to the edits. They do not decide whether the altered claims are true.
