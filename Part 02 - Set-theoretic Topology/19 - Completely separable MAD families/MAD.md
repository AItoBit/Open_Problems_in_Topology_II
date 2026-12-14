# Completely separable MAD families

M. Hrušák and P. Simon, *Open Problems in Topology II* (2007), pp. 179–184.

## Checked results

[MAD.lean](MAD.lean) gives an explicit transfinite construction **assuming the continuum hypothesis** (CH). In the file CH is the input equality $\mathfrak c=\aleph_1$ to the relevant theorems. No extra axiom is declared.

* `complete_of_CH` produces an infinite completely separable MAD family.
* `extend_of_CH` extends any countably infinite almost disjoint cover of the natural numbers to such a family under the same hypothesis.
* `refinement_of_CH` works uniformly for every infinite MAD family $A$. It produces an infinite almost disjoint family refining $I^+(A)$.
* `complete_iff_self_refines` proves the chapter's equivalence under the explicit assumption that the family covers all of ℕ. This qualification matters for the literal definition on p. 179. A MAD family can omit a point. The singleton consisting of that point cannot be covered or contain a member. In contrast, the positive-set condition ignores finite changes to the underlying set.
* `not_countable` proves unconditionally that an infinite MAD family cannot be countable.

### How the recursion works

Call a set small for a family if it is included, up to finitely many points, in a finite union of members. For a countable family and a nonsmall set $M$, enumerate the family and at stage $i$ choose a point of $M$ above $i$ outside the first $i+1$ sets. The resulting infinite subset is almost disjoint from every member.

Well-order the subsets of ℕ in order type the initial ordinal of the continuum. Under CH every initial segment is countable. At a nonsmall stage take a diagonal subset as above, and optionally thin it to satisfy a prescribed condition available inside every infinite set. At a small stage record an empty marker, removed from the final family. The theorem `build` implements this choice by well-founded recursion. Distinct nonempty outputs have finite intersection because the later stage avoided the earlier one.

Start with an infinite countable partition of ℕ and impose no thinning requirement. Every set either contains an output or is small. A finite remainder can be covered exactly using the partition. Every infinite set in the latter case has infinite intersection with one of its finitely many covering sets. This proves maximality and complete separability.

For Problem 3 start instead with a countably infinite subfamily of the given MAD family $A$. Require every new output to be included in a member of $A$, which is possible by maximality. A positive set intersects infinitely many members of $A$ infinitely, so it cannot be small for the new family. A finite union of the new sets is included in a finite union of members of $A$, and every other member of $A$ meets it only finitely. Thus each positive set contains a selected output.

## Chapter ledger

| Problem | Margin | Scope |
| --- | --- | --- |
| 1 | 405 | Existence checked under CH. Unconditional existence is not established here. |
| 2 | 406 | Classification of partitionable MAD families by cardinal is pending. |
| 3 | 407 | Universal disjoint refinement checked under CH. The unrestricted statement remains outside the proof. |
| 4 | 408 | Countably infinite almost disjoint covers extend under CH. The proposed implication from universal refinement alone for arbitrary nowhere MAD families is pending. |
| 5 | Same topic as 407 | No independent formal proof of the continuum-many-open-sets reformulation for nowhere dense sets. |
| 6 | 409 | The two-open-sets version is pending. |
| 7 | Same topic as 407 | The maximal-element reformulation for nowhere dense sets is pending. |
| 8 | 410 | Totally MAD existence in ZFC and under the stated bounding-number hypothesis is pending. |
| 9 | 411 | **Yes in the literature.** Shelah proves existence if the continuum is below $\aleph_\omega$, which includes the entire requested range through $\aleph_2$. The Lean construction here covers CH only. |
| 10 | 412 | Cohen indestructibility is pending. |
| 11 | 413 | Sacks indestructibility is pending. The chapter flags the flaw in its reference [13]. |
| 12 | 414 | The unconditional lower bound on the MAD number follows from uncountability. The upper bound from the dominating-number hypothesis is pending. |

The cited stronger result is S. Shelah, [*MAD Saturated Families and SANE Player*](https://doi.org/10.4153/CJM-2011-057-1), *Canadian Journal of Mathematics* **63** (2011), 1416–1435, [author's copy](https://shelah.logic.at/files/95027/935.pdf). Pending means unresolved in these files. The ledger does not certify the current literature status of every question.

Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Running `lean MAD.lean` with that Mathlib on the search path checked all eight named proofs. Each axiom report lists only `propext`, `Classical.choice` and `Quot.sound`.
