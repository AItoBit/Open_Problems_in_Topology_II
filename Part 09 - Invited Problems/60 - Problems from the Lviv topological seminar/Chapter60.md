# Chapter 60 · Problems from the Lviv topological seminar

T. Banakh, B. Bokalo, I. Guran, T. Radul and M. Zarichnyi, *Open Problems in Topology II* (2007), pp. 655–667.

## Questions 1.3 and 1.4 · Both affirmative

[Chapter60.lean](Chapter60.lean) works in the max metric on a product. A layer is a uniformly bounded family of subsets with a common lower bound on separation strictly exceeding the requested radius. A successful finite history of radii admits one layer per radius, together covering the space. Empty layers are allowed.

**1.3.** Use a bijection of the indices with pairs $(i,j)$, so the sequence of radii becomes an array $r_{ij}$. In each row cover $Y$ by finitely many layers and write $s_i$ for the largest radius used, or zero if none. Cover $X$ using finitely many layers at the radii $s_i$. For each used row and each used column in that row form all products of members of their layers. Distinct rectangles differ in at least one coordinate and have the desired separation. They are uniformly bounded per layer and form a cover. The product proof for arbitrary natural scales is `question13`. The theorem `apc_iff` proves that this formulation agrees with the one using a finite initial segment of every strictly increasing sequence of positive real scales and separation at least the requested scale. Each sequence can be dominated by a sequence of the other kind, and unused indices can carry empty layers. The resulting product theorem for real scales is `question13_real`. Compare [Bell and Nagórko, *On stability of asymptotic property C for products and some group extensions*](https://arxiv.org/abs/1607.05181).

For the product theorem in 1.3, see also Satkiewicz, [*Transfinite Asymptotic Dimension*](https://arxiv.org/abs/1310.1258) [[1]](https://consensus.app/papers/satkiewicz-transfinite-asymptotic-dimension/w:e6130b59-7dc0-481f-a257-4316d6855850/?utm_source=chatgpt). The ordinal estimate below is proved separately in Lean.

**1.4.** A bound that works is
$$
\alpha(\xi)=(\xi+1)\cdot\xi+\xi
$$
using ordinal arithmetic. More generally if the factors have bounds $a,b$, the product has bound $(b+1)\cdot a+b$. No sharpness is asserted.

Read a finite sequence of radii from left to right. End each current block as soon as its radii admit a successful cover of $Y$. Pass the maximum of each finished block to $X$. If that list of maxima suffices to cover $X$, the original list covers the product, by forming the same rectangles as above and leaving any unfinished block empty. This implication is `parse_good`.

Let $p,q$ be decreasing ordinal ranks on bad extensions in the two factors, bounded by $a,b$. Score the product history by
$$
(b+1)\cdot p(\text{finished maxima}) + q(\text{unfinished block}).
$$
A new radius that leaves the product history bad must strictly lower the score. If the current block remains bad its $q$ decreases. If the block closes, the new list of maxima must be bad and its $p$ drops. Resetting $q$ then costs at most $b$, strictly less than the weight of the dropped step. This argument including cover assembly is verified in `question14`. Lean checks countability by cardinal arithmetic in `product_bound_lt_omega1`. The theorem `question14_countable` supplies one function on the initial segment below $\omega_1$ that works for all pairs of metric spaces.

### Formal comparison with the finite-set rank

For the usual definition see [Wu, Zhu and Radul](https://arxiv.org/abs/2007.07416). Lean labels the positive radius $n+1$ by $n$. The family `badAfter X ∅` consists of the nonempty finite label sets admitting no cover with uniformly bounded layers at those separations. The derivative $M^n$ consists of the nonempty finite $t$ with $n\notin t$ and $t\cup\{n\}\in M$. The recursive predicate `OrdLE M ξ` holds for the empty family and otherwise requires that every derivative have a bound strictly below $\xi$. Thus `TrasdimLE X ξ` directly expresses the finite-set inequality.

Theorem `ordLE_badAfter_iff` shows that only fresh labels leaving the enlarged set bad require a rank decrease. For arbitrary lists, replace each request by a positive integer exceeding the request and all previous replacements. Any cover at the new radii works at the original ones with a strict separation gap. The least derivative bound at each enlarged list therefore supplies a decreasing score. Conversely, restrict a score to lists of distinct positive integers and use ordinal induction. Lean checks both implications in `trasdimLE_iff_rankBound` and the unequal-bound product theorem in `trasdimLE_prod`.

The two product results allow spaces in arbitrary Lean universes. The five explicit axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.

## Question 5.2 · A counterexample using the Vietoris hyperspace

Let $T=[0,1]$, $Y=Z=T\times\{0,1\}$ with the projections to $T$, and $X=Y\times_T Z$. The characteristic map is an isomorphism. Use the normal open functor $\exp$ of nonempty closed sets. Openness on open surjections follows directly by applying the original map to each member of a basic Vietoris neighborhood. Surjectivity of the characteristic map after applying $\exp$ follows by taking the full inverse image inside the original square of the fiber product of the two compatible closed sets.

In $\exp X$ consider the open set of compacta contained in the clopen locus where the two binary coordinates agree. Its image contains the compatible pair in which both sets equal $\{(0,0),(0,1)\}$. But for $t>0$ the compatible pairs
$$
\big(\{(0,0),(t,1)\},\ \{(0,1),(t,0)\}\big)
$$
converge to that pair and cannot lift inside this open set. At each base coordinate the two labels differ. Thus the induced characteristic map is not open. This is a paper proof.

## Question ledger

An unresolved entry describes the scope of this contribution.

| Local | Margin | Result or gap |
|---|---|---|
| 1.1 | 1395 | Maximum bound for asInd. Known when the finite-asdim equality applies to the spaces involved. General case unresolved here. |
| 1.2 | 1396 | **Yes** by [Wu, Zhu and Radul](https://arxiv.org/abs/2007.07416). |
| 1.3–1.4 | 1397–1398 | Product proofs above. |
| 1.5 | 1399 | Comparison of asymptotic Dind with other dimensions. Unresolved here. |
| 1.6–1.7 | 1400–1401 | Nagata-type and other metric characterizations. General case unresolved here. |
| 2.1 | 1402 | Linear extension to left invariant metrics on free topological groups. No continuous construction here. |
| 2.2 | 1403 | **No** under the usual Lipschitz upper bound by [Repovš and Zarichnyi](https://arxiv.org/abs/1207.2952). The chapter's displayed pointwise condition has the inequality reversed relative to its norm. |
| 2.3 | 1404 | For an $L$-Lipschitz retraction onto $S$, pullback bounds both constants by $L$ in the usual convention. No general comparison here. |
| 3.1(a–d) | 1405–1408 | Cellularity, separability and compactness classes for inverse semigroups. No general transfer proved. |
| 3.2 | 1409 | **No** by [Banakh, Bonnet and Kubiś](https://arxiv.org/abs/1309.2401), even for separately continuous means. |
| 3.3–3.4 | 1410–1411 | Measurability into $C_p$ and separately continuous approximation. Neither equivalent formulation is settled here. |
| 3.5 | 1412 | Countably compact WAC but non-AC space. No construction here. |
| 3.6–3.7 | 1413–1414 | AM and AD groups and passage to the free group. Unresolved here. |
| 3.8–3.9 | 1415–1416 | Monothetic AM groups and countable regular spaces. No classification here. |
| 4.1 | 1417 | Noncommutative coloring invariant, including $F_2$. Unresolved here. |
| 4.2 | 1418 | Arbitrarily large symmetric sets follow in groups with an infinite abelian subgroup by restriction. Other groups not covered. |
| 4.3 | 1419 | The uncountable two-color question beyond the chapter's GCH result remains here. |
| 4.4 | 1420 | General geometry and minimal size of centerpole sets. No full classification here. |
| 4.5 | 1421 | The answer is **12** by [Banakh and Chervak](https://doi.org/10.1007/s10801-010-0271-3). |
| 4.6–4.7 | 1422–1423 | Exact interval coloring constant and limiting value. Neither calculated here. |
| 5.1 | 1424 | Bicommutativity implying openness beyond finite degree. No general argument here. |
| 5.2 | 1425 | Negative hyperspace example above. |
| 5.3–5.5 | 1426–1428 | Universal, couniversal and zero-dimensional quotient functors. No general construction here. |
| 5.6 | 1429 | For a power functor the projection is a product projection after regrouping coordinates, so a homeomorphism lifts by acting on the first factor. General case unresolved here. |
| 5.7 | 1430 | With the printed weight bound $\le\tau$, the identity is multiplicative and $\tau$-normal but fails to be the $\tau$th power already on the two-point space. The version requiring exact weight $\tau$ remains here. |
| 5.8 | 1431 | Spectral theorem for functors. Unresolved here. |
| 5.9–5.11 | 1432–1434 | Preservation of extension properties, homotopy and essential factors. No general preservation theorem here. |
