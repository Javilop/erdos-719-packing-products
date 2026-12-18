# Supplementary checks

Use Python 3.10 or later with assertions enabled. From the repository root run

```sh
python3 -B checks/verify.py
```

The driver runs both files in fresh interpreters and compares the output to `counts.txt`. A changed count fails the comparison.

- `geometry.py` constructs two local members with different directions and tips and enumerates possible ordered witnesses directly from intersection sizes. Their combined ground has at most seven points. The fifth point of the witness outside the two local members, if needed, uses a single fresh label. For the six-witness check, the direction lists are ordered by nonincreasing size. New tips take the next free names in order of appearance. The extra point in form A is either already named or the next unused name. Form B is tried at either possible common point. The script tests actual face intersections, compares all local contacts with their three prescribed witnesses and checks both choices of payment. A final small test allows identifications between the two outer pairs in Section 7. The counts include isomorphic configurations.
- `examples.py` builds instances from Section 11. It checks covers, product conditions and full closure under taking the tetrahedra of the triple shadow. A maximum independent set recursion on the contact graph checks the packing sizes without assuming the product is optimal. Four negative controls remove a face, repeat a group, duplicate an end and add an isolated member.

The checks are illustrative. In particular, the general simultaneous-choice argument, Hall's theorem and the expectation in Section 9 are used directly in the paper.
