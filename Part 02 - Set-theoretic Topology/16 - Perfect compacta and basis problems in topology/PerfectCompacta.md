# Perfect compacta and basis problems

Gary Gruenhage and Justin Tatch Moore, Chapter 16, pp. 151–159 (2007). The [Lean development](PerfectCompacta.lean) gives direct reductions for Questions 3 and 5, relates Questions 1 and 7, and proves the necessary direction surrounding Question 16. The numbered problems are not fully resolved here.

In this chapter, a **perfect compactum** is compact Hausdorff with every closed set a Gδ. Using “no isolated points” instead would change the questions. A star in the source refers to Woodin’s axiom (∗). An implication proved for a fixed space does not establish a consistency statement or discharge a forcing hypothesis.

## What Lean proves

* `PremetricTwo` records a continuous surjection onto a metric space with no triple of distinct points in one fiber. `metric_fibers_of_two` proves that its fibers in a T₁ domain are metrizable, using finiteness. This supplies the direction from the conclusion in Q1 to that in Q7.
* `product_factor` starts with such a map f on a compact product X × Y. If the assignment x ↦ f(x,·) distinguishes points, it embeds X into the metric function space C(Y,M). Otherwise two rows coincide. Two identical columns would then collapse three distinct corners of a rectangle. Thus the column assignment embeds Y into C(X,M).
* `midpoint_test` uses a continuous symmetric, idempotent midpoint operation m with m(x,y) distinct from both endpoints for x ≠ y. If two functions z ↦ f(m(x,z)) and z ↦ f(m(y,z)) coincide, evaluation at x and y puts x, m(x,y) and y in one fiber. Therefore the function assignment embeds the compact domain into a metric function space. `convex_metrizable` verifies these hypotheses for convex subsets of real topological vector spaces. It needs no local convexity, but it does need the order-two map. Obtaining the map using perfect normality alone remains outside the proof.
* `network_forbids_uncountable_weak_separation` assigns a network member inside each chosen relative neighborhood and containing its point. Equal assigned sets would violate weak separation, giving an injection into a countable family.

## Problem ledger

| Question | Margin | Scope and unresolved step |
| --- | --- | --- |
| 1 | 363 | Fremlin's consistency question. `PremetricTwo` encodes the mapping conclusion. No model construction. |
| 2 | 364 | Consistency of a fixed three-element basis for uncountable first-countable regular spaces. Pending. |
| 3 (∗) | 365 | Conditional proof by `product_factor`. The order-two property of the product is the extra assumption. |
| 4 (∗) | 366 | Local connectedness alone does not provide the continuous strict midpoint used here. Pending. |
| 5 | 367 | Conditional proof by `convex_metrizable`. Perfect normality is not used to derive the extra map. |
| 6 (∗) | 368 | Existence of an uncountable Sorgenfrey subspace for every nonmetrizable perfect compactum. Pending. |
| 7 (∗) | 369 | `metric_fibers_of_two` supplies the metric-fiber property under the stronger order-two hypothesis. |
| 8 (∗) | 370 | The converse upgrade from metric fibers to a possibly different order-two map remains pending. |
| 9 (∗) | 371 | An Aronszajn subtree of the given tree of initial restrictions. Pending. |
| 10 (∗) | 372 | Rank bound for scattered subspaces of the square, including the locally compact variant. Pending. |
| 11 | 373 | Consistency of a zero-dimensional perfect compactum mapping onto each perfect compactum. Pending. |
| 12 (∗) | 374 | Finding a closed subspace with uncountably many clopen subsets. Pending. |
| 13 (∗) | 375 | Countability from first countability and hereditary functional countability. Pending. |
| 14 (∗) | 376 | Uncountable discrete subset of a functionally countable subspace of a countably tight compactum. Pending. |
| 15 | 377 | Consistency of the Sorgenfrey or countable-network dichotomy for first-countable spaces of countable spread. Pending. |
| 16 | 378 | The Lean result proves necessity. Consistency of sufficiency for spaces with no uncountable weakly separated subspace remains pending. |
| 17(a,b) | 379–380 | The two proposed sufficient conditions involve countable spread of the square or hereditary separability and hereditary Lindelöfness of the countable power. Neither consistency result is proved here. |

## Sources and checks

* [Gruenhage and Moore, author manuscript](https://pi.math.cornell.edu/~justin/Ftp/basisprob.pdf), especially §§1–2 and the distinction between questions under (∗) and consistency questions.
* [Juhász, Soukup and Szentmiklóssy, *The class C(ω₁) and countable net weight*](https://arxiv.org/abs/2307.11014). Their CH result concerns the stronger requirement of an uncountable mutually included subfamily for every uncountable neighborhood assignment. Ruling out an uncountable weakly separated family requires only a mutually included pair.
* [Juhász, Soukup and Szentmiklóssy, *Forcing countable networks for spaces satisfying R(X^ω) = ω*](https://arxiv.org/abs/math/9503208). The finite-power hypothesis and the use of an extension matter.

This targeted check makes no claim that every pending problem remains open in the literature. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean PerfectCompacta.lean`. All five printed reports list only `propext`, `Classical.choice` and `Quot.sound`.
