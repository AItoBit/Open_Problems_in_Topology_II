# Inverse limits and dynamical systems

W. T. Ingram, Chapter 33, pp. 289–301 (2007). The [Lean development](Chapter33.lean) treats the printed range in Problem 4, component structure in Problem 12 and the literal attractor definitions at the end of the chapter. Two wording issues materially change the answers.

## Tent maps and inverse limits

**4 (641).** As printed, the answer is no. The chapter allows height s in [0,1] and absolute slope 2s. For 0 < s < 1/2, every compatible sequence u has supremum M satisfying

$$0 \le M \le 2s M.$$

Indeed each entry is bounded above by 2s times the following entry. Thus only the zero sequence occurs. In `problem4`, the distinct positive heights 1/4 and 1/8 give identical singleton inverse limits. **The classical Ingram conjecture has an affirmative answer** for slopes in [1,2], or heights in [1/2,1], by [Barge, Bruin and Štimac](https://arxiv.org/abs/0912.4645). The Lean counterexample lies wholly outside that theorem's domain.

**12 (649).** For two continuous branches F₀ and F₁, label each transition by a bit indicating the selected branch. The solution space is compact and covered by compact connected pieces indexed by infinite bit sequences. For a fixed sequence b the piece consists of all u with

$$u_n=F_{b_n}(u_{n+1})\quad(n\ge0).$$

To see why each piece is a continuum, impose only the first n equations, retaining all later coordinates. Computing the first n entries backwards gives a continuous retraction from the full product onto that finite-stage solution set. The nested intersection of these nonempty compact connected images remains nonempty and connected. This works even for nonsurjective branches. If F₀ and F₁ never agree, the two closed alternatives at any coordinate separate solutions with differing labels. The labelled pieces are exactly the connected components, so there are continuum many. With coincidences the cover can overlap, as happens already for identical branches. Lean proves `invLim_continuum`, `decomposition`, `piece_component` and `problem12`. The no-coincidence component count also appears in the literature, as discussed [here](https://topology.nipissingu.ca/tp/reprints/v60/tp60006p1.pdf). See also [Topology Proceedings 34 (2009), 17–26](https://topology.nipissingu.ca/tp/reprints/v34/tp34002.pdf) for additional examples and sufficient conditions.

## Attractors and the wording on p. 299

Two choices in the text require care. It calls a set nowhere dense when it contains no nonempty open set. The usual definition requires the **closure** to have empty interior. Also the basin comparison is against every other closed invariant set, which includes the whole space for a proper candidate. Lean uses equality of the image with the invariant set, forward ω-limit sets for the left shift and containment allowing equality.

* **18–20 under the printed wording.** In any nondegenerate separable connected T₁ space, every subset is a countable union of sets with empty interior. Intersect it with the complement of a countable dense set and with each of the singletons in that dense set. The complement has empty interior by density and the singletons by connectedness. Hence even the empty set is residual in this sense. All closed invariant sets satisfy the printed criterion. On a singleton only the whole space qualifies. This is `printed_iff`. The inverse limits in these questions are compact and connected by `invLim_continuum`, and separable as subspaces of countable products of second-countable spaces. For the interval, the intermediate value theorem gives a fixed point and hence a constant compatible sequence. Its singleton is a nonempty proper printed attractor exactly in the nondegenerate case, as checked by `problem18_printed`.
* **With conventional category terminology**, but retaining comparison against every other closed invariant set, no proper attractor can qualify on a nonempty compact metric space. The shift is onto by prepending the image of the first coordinate, so the full space is invariant and its basin is the full space. Comparing with it would make the candidate basin both meagre and residual, contradicting the Baire theorem. This observation is a prose argument.
* **21 under the printed comparison.** The same full-space comparison forces the positive-measure basin of any proper candidate to be null. Thus only the whole space can qualify, exactly when the total measure is positive and all proper closed invariant sets have null basins. `problem21_printed` proves the equivalence for any predicate of nullity, applicable to either state space and any measure for which the basins are measured.

These literal deductions do not provide a dynamical classification under a different minimality or basin comparison convention.

## Conjugacy in Problem 13 (650)

There is a general approximation construction in the classical, nonalgorithmic sense. Endow interval homeomorphisms with the metric given by the sum of the uniform distances of maps and their inverses. This metric is complete, since simultaneous uniform limits remain inverse by continuity of composition on a compact domain. Rational piecewise linear homeomorphisms of both orientations are countable and dense, by approximating the graph with increasing or decreasing rational polygonal lines of sufficiently small mesh in both coordinates. Enumerate them. Keep finite strings of approximants hₙ satisfying

$$\|f\circ h_n-h_n\circ g\|_\infty<2^{-n},\qquad d(h_n,h_{n+1})<2^{-n}.$$

At every step select the first extension admitting an infinite continuation. There is at least one infinite branch by density, continuity of composition and the assumed existence of a conjugacy. The chosen sequence is Cauchy, and its limit is a conjugacy. The infinite-continuation test need not be decidable, so this gives no general numerical algorithm.

Piecewise differentiability need not transfer. Take g the full symmetric tent and f the full skew tent peaking at a in (1/2,1). At depth n match the endpoints of corresponding inverse-branch cylinders in order. The two maps have the same two branch orientations, so the matching respects refinement. The mesh bounds are 2⁻ⁿ and aⁿ respectively. The matched dense endpoint sets extend uniquely to an increasing homeomorphism h. Deleting the first branch gives the conjugacy identity on the endpoints and hence everywhere. Any conjugacy must preserve orientation since 0 is fixed and 1 is not. It must match every such endpoint by the branch order. Now h(2⁻ⁿ) = aⁿ, so its secant slopes from zero tend to infinity. Composing with any pair of corresponding affine inverse branches transports those diverging secants to every inverse image of zero. These points are dense, ruling out differentiability throughout any open interval. Both arguments for Problem 13 are in prose only.

## Problem ledger

| Problem | Margin | Scope |
| --- | --- | --- |
| 1 | 638 | Internal characterization of chainability pending. |
| 2 | 639 | No, by [Hoehn, *A non-chainable plane continuum with span zero*](https://www.impan.pl/shop/en/publication/transaction/download/product/89214). No Lean reconstruction here. |
| 3 | 640 | Planar embedding criterion for tree-like continua pending. |
| 4 | 641 | Printed parameter range refuted in Lean. Classical restricted theorem cited above. |
| 5 | 642 | Universality of each composant for dense critical ω-limit pending. |
| 6 | 643 | Critical-point criterion for universality pending. |
| 7 | 644 | Classification for Cantor critical ω-limit pending. |
| 8 | 645 | Classification of permutation-map continua pending. |
| 9 | 646 | Bonding-map characterization of Kelley's property pending. |
| 10 | 647 | Kelley's property for arbitrary permutation maps pending. |
| 11 | 648 | Negative under the usual nonempty-valued convention by Nall, discussed in [Ingram and Mahavier](https://scholarsmine.mst.edu/math_stat_facwork/1452/). If the limit were a disk, its first projection would be a nondegenerate compact interval. Prepending any allowed value and shifting show that the restriction to this interval has the same limit and is onto. No Lean reconstruction or empty-valued extension here. |
| 12 | 649 | Compact connected cover in general and exact components without coincidences, proved in Lean. |
| 13 | 650 | Classical approximation and counterexample to piecewise differentiability above. No effective general algorithm or Lean proof supplied. |
| 14 | 651 | Universality in the two specified economic models pending. |
| 15 | 652 | Policy ranking needs an objective or preference relation. |
| 16 | 653 | Size of the complex initial-condition set needs dynamics, a complexity event and a measure. |
| 17 | 654 | Random equilibrium probability likewise needs a law and an event. |
| 18 | 655 | Exact literal criterion proved for the interval. |
| 19 | 656 | Printed criterion reduces to closed invariance in the nondegenerate case. |
| 20 | 657 | Same reduction applies to the square. |
| 21 | 658–659 | Exact full-space criterion for both cases with the printed comparison. |

Pending designates the scope of this development. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Chapter33.lean`. All six printed reports list only `propext`, `Classical.choice` and `Quot.sound`.
