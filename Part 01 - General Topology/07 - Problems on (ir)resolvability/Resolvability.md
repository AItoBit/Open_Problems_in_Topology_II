# Countable squares and products

Oleg Pavlov, Chapter 7, Questions 23–24, p. 55. [Lean proof](Resolvability.lean) · Namespace `Pavlov`.

**Neither a countable Hausdorff example in Question 23 nor a countable Hausdorff example in Question 24 exists.** In fact, the product of any two countable Hausdorff spaces without isolated points has countably many pairwise disjoint dense subsets. This includes the regular Hausdorff cases. It leaves the weaker T₁ alternative of Question 24 separate.

The result is [Anton Lipin, *Resolvability in products and squares*, Theorem 2.1](https://arxiv.org/abs/2505.18704). The Lean proof uses a triangular indexing argument for the rank construction, so no assertion about closures of arbitrary horizontal or vertical subsets is needed.

## Proof

Give each factor an injective natural-number index. At every finite cutoff $n$ choose pairwise disjoint open neighborhoods of the points of index at most $n$, separately in each factor. This is possible in a Hausdorff space.

At a pair $(x,y)$ with indices $i,j$, if $i\le j$, keep $y$ and allow $x$ to move to any different point of its chosen neighborhood at cutoff $j$. Every new first index exceeds $j$, by disjointness. Use the symmetric rule for $j\le i$. These are the edges of a directed graph. At equality both directions are available.

Each edge strictly increases the maximum index. Each child has at most one parent, because its larger index identifies the coordinate that moved, and disjointness identifies its original value. By well-founded recursion each point gets a natural rank, zero for roots and one more than its parent's rank otherwise.

In any open rectangle containing a given pair, a move stays inside the rectangle by intersecting the appropriate neighborhood with the corresponding open factor and using the absence of isolated points. Every nonempty open set thus realizes a tail of ranks. Color a rank by its first coordinate under the inverse natural-number pairing function. Every color occurs on every tail. The color classes are disjoint dense subsets.

## Coverage by question

“Pending” denotes work missing here, regardless of the current status elsewhere. Crowded means no isolated points, following the intended nontrivial formulation. Allowing isolated points would trivialize some existence questions.

| Question | Margin | Scope |
| --- | --- | --- |
| 1–7 | 150–156 | Pending connected and maximality constructions. For 2, the regular Hausdorff case follows negatively from the external result for 21, since a nonempty open subset of a nontrivial connected completely regular space has at least continuum size by a real-valued separating function. Regular Lindelöf Hausdorff spaces are completely regular. |
| 8–11 | 157–160 | Pending feebly compact and pseudocompact examples, including the connected variants. |
| 12–13 | 161–162 | Pending Baire topology on ω₁ and a combinatorial principle for almost resolvability. |
| 14–18 | 163–167 | Pending group constructions, with nondiscreteness required. |
| 19 | 168–169 | No maximal space of uncountable pseudocharacter constructed here. |
| 20 | 170 | The intended universal quantifier ranges over nondiscrete group topologies. The arbitrary group classification is pending. |
| 21 | 171 | **Published for regular spaces.** [Juhász, Soukup and Szentmiklóssy](https://arxiv.org/abs/1311.1719) prove ω-resolvability when dispersion exceeds extent. Regular Lindelöf spaces with uncountable dispersion satisfy this inequality. No claim for an unrestricted separation convention. |
| 22 | 172–173 | Pending continuum and maximal resolvability for countably compact spaces. |
| 23 | 174–175 | `question23_countable` gives the negative countable answer. The uncountable problem is not covered. |
| 24 | 176–177 | `question24_countable_hausdorff` extracts three colors. The T₁-only and unrestricted sizes remain outside the proof. |
| 25 | 178–179 | Pending singular-cardinal transfer, including the specified aleph. |
| 26–27 | 180–182 | Extraresolvability requires controlling intersections of more than the dispersion cardinal many dense sets. The rank coloring does not supply these families. |

A further size-specific result appears in [Lipin, *Resolvability in products of spaces of small cardinality*](https://arxiv.org/abs/2512.00415). In particular, two regular isodyne factors of size ℵ₁ have an ω-resolvable product. The proof of this extension is external.
