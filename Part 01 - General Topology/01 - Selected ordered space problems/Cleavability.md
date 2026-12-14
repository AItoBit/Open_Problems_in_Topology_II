# Order criteria for Questions 3–5

[Lean proofs](Cleavability.lean) · Namespace `OrderedCleavage` · Chapter 1, p. 4, margin numbers 4–6.

The equivalences hold for every Hausdorff space with a linear order and a convex open base. They impose no bound on cellularity. They give order criteria, still with a test for every subset. A classification by familiar classes of ordered spaces, or the novelty of these criteria, is not asserted. [Bennett, Byerly and Lutzer, *Cleavability in Ordered Spaces*, pp. 1–3 and §4](https://www.math.wm.edu/~lutzer/papers/BennettByerlyLutzer.pdf) explain the distinction between general cozero-set tests and characterizations using the order.

## Reading the order

Mark a point on the left when its inclusive upper ray is open and on the right when its inclusive lower ray is open. The relation `Guard L R x S` requires $x\in S$ and a short open interval in $S$ on each unmarked side of $x$. For example, on an unmarked left side it requires some $a<x$ with $(a,x)\subseteq S$. The two marks and the linear order suffice to evaluate this relation. By `guard_iff`, it holds exactly for neighborhoods. Convex neighborhoods provide the intervals. Conversely the intervals, together with the inclusive rays at marked points, provide a neighborhood.

## Questions 3 and 5

Fix **any** dense subset $D$. Say that $S$ holds near $x$ on $D$ when $D^c\cup S$ satisfies the guard at $x$. In particular, when $x\in D$ this requires $x\in S$.

A code consists of subsets $B_q$ of $D$ indexed by rational $q$. At each $x$ some $B_q$ must hold near $x$ on $D$, and some complement must also hold there. For every $p<q$ require either $B_q$ or the complement of $B_p$ to hold near $x$ on $D$. No nesting or openness is imposed on the sets $B_q$ themselves.

A code distinguishes $x,y$ when, in one orientation, $B_p$ holds near $x$ and the complement of $B_q$ holds near $y$, on $D$, for some $p<q$.

| Question | Criterion for every subset $A$ | Lean theorem |
| --- | --- | --- |
| 3 | There is a countable sequence of codes such that every pair across $A$ and its complement is distinguished by some code. | `cleavesSeparable_iff_dense_test` |
| 5 | One code distinguishes all such pairs. | `cleavesReal_iff_dense_test` |

For each code let $U_q$ consist of the points where $B_q$ holds near the point on $D$. Density excludes simultaneous positive and negative readings of a single bit. The gap condition ensures that for $p<q$ every point of $U_p$ has a neighborhood in $U_q$, and every point outside $U_q$ has a neighborhood disjoint from $U_p$. The infimum of the rational indices containing a point is therefore finite and continuous, and a distinguishing gap gives strictly different infima. Conversely a continuous real function supplies rational sublevel sets. For a separable metrizable target, distances to a dense sequence distinguish all distinct images. In the reverse direction, combine countably many continuous real functions into a map to the separable metrizable space of real sequences. The file also proves that the target universe can be reduced without restricting the domain.

## Question 4

By `openDivisible_iff_one_sided`, for every suborder $B$ one needs a countable family of subsets of $B$. For each $y\in B$ and $x\notin B$, one member containing $y$ must miss a left interval at $x$ unless that side is marked. A possibly different member containing $y$ must do the same on the right. Membership of $y$ is required even on marked sides. Taking interiors of complements of pairwise intersections gives the desired countable family of open sets for $A=X\setminus B$. Conversely, intersect $B$ with complements of the original open sets to obtain the one-sided witnesses.

## Verification

Run `lake env lean Cleavability.lean` in a Lean 4.24.0 project with Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The file was checked directly with Lean and the matching Mathlib search path. All 23 theorem declarations were audited with `#print axioms`. The only dependencies reported were `propext`, `Classical.choice`, and `Quot.sound`.
