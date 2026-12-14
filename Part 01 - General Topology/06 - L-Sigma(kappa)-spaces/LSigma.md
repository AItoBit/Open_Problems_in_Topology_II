# Finite ranks, countable networks and the Alexandroff duplicate

Oleg Okunev, *LΣ(κ)-spaces*, pp. 47–50 of *Open Problems in Topology II* (2007). The [Lean development](LSigma.lean) proves the conclusions of Problems **4, 5, 11 and 15**. These results have published predecessors. The constructions here give direct proofs in Lean.

## Results by problem

The table distinguishes a proof in this file from a result located in the literature. “Pending” records a gap in this project. It does not assert that a question remains open in the literature.

| Problem | Margin | Result or outstanding obligation |
| --- | --- | --- |
| 1 | 132 | Pending. The product bounds in [1, Thm. 1.1] restrict the double arrow square to ranks 3 and 4. They do not distinguish them. |
| 2 | 133 | Pending. For positive finite rank n the general bounds are 2n−1 through n². The requested equality for linearly ordered spaces needs more. |
| 3 | 134 | **Literature** [1, Thm. 1.9]. At family size ℵ₁ the square has exact rank 3, excluding rank 4. The theorem uses both the upper bound from countable unions and the product lower bound. |
| 4 | 135 | **Lean, yes.** `group_network` produces a countable network on the group. |
| 5 | 136 | **Lean, yes.** `cp_network` produces a countable network on X from a uniformly finite presentation of Cₚ(X). |
| 6 | 137 | **Literature, no.** [3, Example A and Thm. 3.3] provides a separable Rosenthal compactum outside LΣ(≤ω). |
| 7 | 138 | Pending for arbitrary finite height under MA(ω₁). The chapter cites [4] for height 3. |
| 8 | 139 | Pending. The decomposition into n pieces of countable pseudocharacter in [2, Thm. 3] falls short of a continuous bijection on each piece onto a second-countable space. |
| 9 | 140 | Pending. Even the version allowing finitely many pieces needs a condensation argument. |
| 10 | 141 | Pending. The bound on fiber size can vary, and the target permits countably many pieces. |
| 11 | 142 | **Lean, no.** `finite_bound_countable_tightness` rules out uncountable tightness for every fixed finite upper bound. |
| 12 | 143 | Pending. Transfer of LΣ(≤ω) through a homeomorphism of pointwise function spaces is not proved here. |
| 13 | 144 | Pending. Problem 15 handles one specific two-valued inverse. General finite-valued upper semicontinuous images require a separate argument. |
| 14 | 145 | Pending. Composition can preserve compactness without giving the required countable weight bound on the new fibers. |
| 15 | 146 | **Lean, yes.** `alexandroff_duplicate` and `duplicate_separates_closed` give a presentation and preserve complete regularity. `compact_parameter_duplicate` gives the compact-parameter version. |
| 16 | 147 | Pending. Absoluteness of the compact LΣ(<ω) class requires a model comparison. |
| 17 | 148 | Pending. A ZFC example of a compact LΣ(≤ω) space without a dense metrizable subspace is needed for an affirmative answer. |
| 18 | 149 | Pending. The example must additionally have a compact parameter. Such an example would also answer Problem 17. |

## Matching the chapter to Lean

All names below belong to the namespace `LSigma`. A parameter m belongs to the source M of the multifunction. This resolves the domain slip in the definition on page 47. Empty fibers are allowed.

| Chapter condition | Formal representation |
| --- | --- |
| Upper semicontinuity | `USC p` means that the parameters whose whole fiber lies in U form an open set for every open U. |
| Rank at most n for finite n | `SecondCountableTopology M`, `USC p`, coverage of X, and `FiniteBound p n`. Finiteness is checked before using the natural-valued cardinal. |
| Exact finite rank n in Problem 11 | An exact rank supplies the uniform upper bound. The proof works with only that bound. |
| Rank at most ω | `Presentation` checks coverage, upper semicontinuity, compactness and second countability of each fiber as a subspace. `AtMostOmega` quantifies over second-countable T₃ parameters, metrizable by Urysohn's theorem. `KAtMostOmega` also requires a compact parameter. |
| Separation | The group uses T₃ and the tightness theorem only regularity. For the duplicate the presentation proof uses Hausdorffness. The T₁ instance and `duplicate_separates_closed` also preserve the chapter's Tychonoff convention. `SeparatesClosed` is the real-valued point versus closed set formulation. |
| Pointwise topology | `Cp X` is the subtype of continuous real functions in the product of copies of ℝ. |
| Network and tightness | `CountableNetwork` permits arbitrary subsets. `CountableTightness` asks for a countable subset retaining a specified point of the closure. |

## Proofs

### Problems 4 and 5

The closures of the images of countably many basic parameter sets form a network around whole fibers. For a point x, let S(x) be the intersection of all fibers containing it. Choose x maximizing the size of S(x), which is at most n. If x belongs to S(y), then S(x) is contained in S(y), forcing equality. Consequently, every y outside S(x) lies in a fiber missing x. A closed network member around that fiber excludes x. Taking complements and excluding the finitely many other points of S(x) gives countably many open sets whose intersection is {x}.

In a group, the continuous map taking (a,b) to ab⁻¹x takes the value x exactly on the diagonal. For each of these countably many open sets, cover the group by interiors of closed sets whose squares map inside the open set. A countable subcover exists by `finite_fiber_lindelof`. The resulting closed sets separate each ordered pair. Finite intersections can therefore isolate a given point from all other points of its fiber. Intersecting with the original network around whole fibers gives an ordinary countable network.

For Cₚ(X) use the test (f,g) ↦ f−g+h. Each element F of the resulting network yields the subset of X where every member of F avoids 1. Given x in an open U, separate x from the complement of U by a function taking values 0 at x and 1 outside U. Take a network member around that function on which evaluation at x avoids 1. Its associated subset contains x and lies in U.

### Problem 11

The induction in `thin_closure` allows the closure point to lie outside the image. Restrict parameters to fibers meeting A. Choose one point of A from each fiber over a countable dense subset of these parameters, obtaining B. If x misses the closure of B, take a closed neighborhood P of x disjoint from it. Every restricted fiber meets the closure of B, since otherwise upper semicontinuity would give a nonempty open set of parameters missing the dense subset. Intersecting fibers with P thus reduces the uniform bound by at least one, preserves upper semicontinuity, and covers A ∩ P. Apply induction there. This uses a countable dense subset directly in place of the transfinite sequence in [2].

### Problem 15

Choose an injection j of X into two copies of Cantor space by coding a selected parameter and then the point inside its fiber. At (m,t) include the lower copy of the full fiber and the upper point over x exactly when x belongs to that fiber and j(x) = t. Each new fiber is compact and embeds into the old fiber times a two-point discrete space. Compactness gives a finite family of basic neighborhoods controlling the lower copy. Only finitely many upper twins can be missing, so excluding their codes yields the required open parameter neighborhood. The map j needs no continuity. Cantor space is compact, so this construction also works for compact parameter spaces.

## Sources

1. F. Casarrubias Segura, O. Okunev and C. G. Paniagua Ramírez, [Some results on LΣ(κ)-spaces](https://dml.cz/handle/10338.dmlcz/119754), *Comment. Math. Univ. Carolin.* 49 (2008), 667–675, Theorems 1.1, 1.9, 3.1 and 3.2.
2. O. Okunev and A. Hernández Rendón, [On LΣ(n)-spaces. Gδ-points and tightness](https://doi.org/10.1016/j.topol.2009.06.020), *Topology Appl.* 157 (2010), 1491–1494, Corollary 7 and Theorem 9.
3. A. Avilés and M. Krupski, [Some examples concerning LΣ(≤ω) and metrizably fibered compacta](https://arxiv.org/abs/2307.05271), Example A and §3.
4. W. Kubiś, O. Okunev and P. J. Szeptycki, [On some classes of Lindelöf Σ-spaces](https://doi.org/10.1016/j.topol.2005.09.009), *Topology Appl.* 153 (2006), 2574–2590.

## Verification

Lean 4.24.0 with Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean LSigma.lean` in the configured environment. All six final axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. No new axiom or omitted proof is used.
