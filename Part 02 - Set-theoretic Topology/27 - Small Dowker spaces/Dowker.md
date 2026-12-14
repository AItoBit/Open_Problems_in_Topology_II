# Small Dowker spaces

Paul J. Szeptycki, Chapter 27, pp. 233–239 (2007). The [Lean development](Dowker.lean) gives an exact set-theoretic translation for **Problem 8 (494)**. It includes a proof of the required equivalence with normality of the product with the real unit interval. The translation alone does not establish existence, independence or an equivalence with a previously named combinatorial principle.

## An ideal and coloring criterion

There is a Hausdorff Dowker space of size ℵ₁ if and only if there are a set I of size ℵ₁, ideals Jₓ of subsets of I indexed by x ∈ I, and a demand function d from I to the natural numbers satisfying all of the following.

1. Each Jₓ contains the empty set, is hereditary under subsets and closed under finite unions. No member contains x. All singletons other than {x} belong to Jₓ.
2. If A belongs to Jₓ, then {y ∈ I ∣ A ∉ Jᵧ} also belongs to Jₓ.
3. Suppose that for each x at least one of A and B belongs to Jₓ. There is a C ⊆ I with C ∈ Jₓ for all x ∈ A and I ∖ C ∈ Jₓ for all x ∈ B.
4. For every x, the set {y ∣ d(y) > d(x)} belongs to Jₓ.
5. For **every** coloring g from I to the naturals, there are x and n < d(x) for which the color class {y ∣ g(y) = n} does not belong to Jₓ.

No topology occurs in these five conditions. The ideals retain all the local information of a topology, so this is a coding result with a coloring obstruction. Whether it simplifies forcing arguments of the sort motivating the question is a further issue. `on_carrier` proves both directions on every carrier in the first type universe, and `problem8` adds the cardinal requirement.

## Proof

**Ideals.** In a normal T₁ space let Jₓ consist of sets whose closure misses x. Idempotence of closure gives condition 2. Condition 3 follows by separating the disjoint closures and taking C to be the complement of the first open neighborhood. Conversely call U open if I ∖ U belongs to Jₓ for every x ∈ U. The ideal axioms make this a topology. Condition 2 makes {y ∣ A ∈ Jᵧ} open. It is disjoint from A, and the ideal axioms imply that it is the largest such open set. Hence the original ideals are recovered exactly. The singleton clause gives T₁. For disjoint closed A and B, use C from condition 3. The complements of the closures of C and I ∖ C are disjoint neighborhoods of A and B. These are `ideals_of_normal` and `realize`.

**Coloring.** In `coloring_iff`, condition 4 makes the sets Wₙ = {x ∣ d(x) ≤ n} an increasing open cover. If closed Kₙ ⊆ Wₙ cover, choose g(x) with x ∈ K_{g(x)}. The closure of color n lies in Kₙ, contradicting condition 5. Conversely, for an increasing open cover with no such shrinking, take d(x) to be its first index covering x. If any coloring escaped condition 5, the closures of its color classes would be a closed shrinking.

**Product.** `product_iff` proves that for a normal space X and any infinite compact second-countable Hausdorff Y, normality of X × Y is equivalent to existence of these closed shrinkings for every increasing open cover. The specialization `interval_iff` takes Y = [0,1].

* Suppose the product is normal. Choose an injective sequence uₙ in Y converging to a. Above X ∖ Wₙ place a copy at height uₙ, omitting any n with uₙ = a. The closure of the union misses the slice at a. Indeed, near a given x the base neighborhood Wₘ containing x eliminates all n ≥ m and a vertical neighborhood eliminates the finitely many remaining heights. Shrink an open neighborhood of the slice so its closure avoids this union. Horizontal sections of that closure at the retained heights are closed, lie in Wₙ and cover X by convergence.
* Conversely let A,B be disjoint closed subsets of the product. Enumerate all finite unions Oᵢ of basic open sets of Y. Let Wᵢ consist of x such that the vertical section of A lies in Oᵢ and the section of B misses its closure. Closed projection makes Wᵢ open. These sets cover X by normality and compactness of Y. Apply the shrinking hypothesis to their cumulative unions. For a closed K contained in the union up to n, the part outside the earlier union is closed and lies in Wₙ. Enlarge this part to an open U with closure inside Wₙ. Use the rectangle U × Oₙ and repeat over K ∖ U with the shorter list. The resulting finite union covers A over K and its closure misses B. This gives a countable separating cover of A, and the symmetric construction works for B. Mathlib's `hasSeparatingCovers_iff_separatedNhds` yields disjoint open neighborhoods.

## Problem ledger

| Problem | Margin | Outcome here |
| --- | --- | --- |
| 1 | 487 | Size ℵ₁ in ZFC is reduced to the criterion above. No instance constructed. |
| 2 | 488 | First countable example in ZFC pending. |
| 3 | 489 | Separable example in ZFC pending. |
| 4 | 490 | Locally compact example in ZFC pending. |
| 5 | 491 | Locally countable example in ZFC pending. |
| 6 | 492 | Submetrizable example in ZFC pending. |
| 7 | 493 | Simultaneous local compactness, local countability, separability and size ℵ₁ in ZFC pending. |
| 8 | 494 | Exact set-theoretic reformulation proved in `problem8`. |
| 9 | 495 | Implication to a Suslin tree under specified additional local hypotheses pending. |
| 10 | 496 | Nonexistence at ω₁ under MA with ¬CH or under PFA pending. |
| 11 | 497 | Consistency of minimum size at least ℵ_{ω+1} pending. |
| 12 | 498 | Size at most the pseudointersection number pending. |
| 13 | 499 | Existence of a locally compact example from CH pending. |
| 14 | 500 | Existence with a σ-disjoint base pending. |
| 15 | 501 | Metrizability of a normal countable union of open metrizable subspaces pending. |
| 16 | 502 | Para-Lindelöf example pending. |
| 17 | 503 | Dowker subspace of the countable power of ω₁ pending. |
| 18 | 504 | Realcompactness of Balogh's screenable example pending. |
| 19 | 505 | Symmetrizable example pending. |
| 20 | 506 | Mařík example in ZFC pending. |
| 21 | 507 | Normal non-Mařík example with all Baire measures extendible to Borel measures in ZFC pending. |

## Selected sources and checks

* C. H. Dowker, *On countably paracompact spaces*, Canadian Journal of Mathematics 3 (1951), cited in Chapter 27, reference 17. The product criterion above is proved in the file.
* [*Multiple gaps and some finitizations of club and CH*, §9](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/multiple-gaps-and-some-finitizations-of-club-and-ch/E5632B996B40B7EC677EE419A11BD343) discusses sufficient combinatorial principles for size ω₁.
* [*Locally compact, ω₁-compact spaces*](https://www.sciencedirect.com/science/article/pii/S0168007223000817) gives an independence result with extra local compactness and ω₁-compactness conditions. This does not decide the unrestricted instance of Problem 10.
* [P. Nyikos, *The normal Reed space problem and a related example*](https://people.math.sc.edu/nyikos/Reed.pdf), §2, relates Problems 14 and 15.

Pending describes the scope of this development. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Dowker.lean`. All five printed reports list only `propext`, `Classical.choice` and `Quot.sound`.
