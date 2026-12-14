# Homogeneous compacta

Jan van Mill, Chapter 21, pp. 189–195 (2007). The [Lean development](Homogeneous.lean) treats compact Hausdorff spaces. It proves two special cases of Rudin's problem, a reduction for countable tightness and the full implication from Problem 4 to Problem 2. None of the four unrestricted questions is settled here.

## Results and limits

| Problem | Margin | Verified result | Missing step |
| --- | --- | --- | --- |
| 1 | 424 | `dyadic_convergence` covers every infinite Hausdorff continuous image of a Cantor cube. `convergence` allows any prescribed limit in an infinite homogeneous compactum with one Gδ point. | Existence of a nontrivial convergent sequence for arbitrary infinite homogeneous compacta. |
| 2 | 425 | `problem4_implies_problem2` constructs a family of disjoint nonempty open sets of cardinality strictly above the continuum, conditional on Problem 4. | Unconditional existence or a general upper bound ruling it out. |
| 3 | 426 | `first_countable_iff` characterizes first countability of a nonempty homogeneous compactum by the existence of one Gδ point. | Deriving the Gδ point from countable tightness alone. |
| 4 | 427 | `dyadic_source` supplies the homogeneous compact source for every dyadic space. `unbounded_cellularity` proves a necessary consequence of an affirmative answer for all compacta. | Constructing a source for arbitrary compacta or an obstruction for some target. |

## Proofs

**Convergence in dyadic spaces.** Let f map the cube of zeros and ones continuously onto an infinite Hausdorff space X. Every basic neighborhood in the cube contains a point with finite support. The images of these points are dense in X, so they cannot be finite. Choose a sequence of distinct such images and a finite-support lift for each. The union S of the supports is countable. Restrict the lifts to S, extract a convergent subsequence in its compact first-countable cube, and extend by zero outside S. The extension is continuous coordinate by coordinate. Applying f produces an injective convergent sequence. This argument needs no homogeneity assumption. Coordinatewise switches of bits give the cube's homogeneity and hence the dyadic case of Problem 4.

**The role of a Gδ point.** Shrink a countable separating family of neighborhoods of x to closed neighborhoods. The compact complement of each open neighborhood of x misses some finite intersection of these closed sets. Thus the finite intersections give a countable neighborhood base. A homeomorphism taking y to x carries the base back to y. Conversely, in a T₁ space any countable neighborhood base at x separates x from every other point. Once first countability holds, compactness yields a convergent subsequence of an injection of the naturals. A further homeomorphism takes its limit to any prescribed point.

**Large disjoint families.** For any index set I, consider the subspace of its Cantor cube with at most one nonzero coordinate. A point outside this subspace already has two coordinates witnessing the failure, so the subspace is closed and compact. Its one-coordinate cylinders where the selected coordinate equals one are nonempty, open and pairwise disjoint. A continuous surjection from a homogeneous compactum would pull them back to a family with the same properties. Take I to be the power set of the power set of the naturals. Cantor's theorem gives cardinality strictly greater than the continuum. The Lean formulations of Problems 2 and 4 quantify over spaces in the first type universe, which includes this choice of I.

## References and checks

* [R. de la Vega, *Countable Tightness, Elementary Submodels and Homogeneity*](https://arxiv.org/abs/math/0501076) proves the ZFC cardinal bound by the continuum under countable tightness and homogeneity. Chapter 21, §3 explains the further deduction of first countability under CH. Neither result is used as an axiom here.
* [J. van Mill, ed., *Open problems in van Douwen's papers*](https://staff.science.uva.nl/j.vanmill/Collections/eric.pdf), §1, Question 3, discusses the strict cellularity threshold.
* Chapter 21, §§1 and 4 gives background on the dyadic case and on the implication between Problems 4 and 2.

These are targeted references. Pending items describe the scope of this development. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Homogeneous.lean`. All six printed reports list only `propext`, `Classical.choice` and `Quot.sound`.
