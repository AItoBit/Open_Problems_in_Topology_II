# Chapter 29 · The Scarborough–Stone problem

Jerry E. Vaughan, *Open Problems in Topology II*, pp. 249–256, margins 517–519.

**Problem 1.1 has a negative answer for Hausdorff spaces.** The theorem `hausdorff_counterexample` in [Scarborough.lean](Scarborough.lean) constructs a family of sequentially compact Hausdorff spaces whose product fails countable compactness. This also answers the literal wording of Chapter 10, Problem 13. The hypotheses change in Problems 1.2 and 6.1.

The Hausdorff result is due to [P. J. Nyikos and J. E. Vaughan, *The Scarborough–Stone problem for Hausdorff spaces*, Topology and its Applications 44 (1992), 309–316](https://www.sciencedirect.com/science/article/pii/0166864192901037). See also [Vaughan, *A comparison of two constructions in topology*, §§1–3](https://topology.nipissingu.ca/tp/reprints/v15/tp15014.pdf). The formalization uses a weak base of sequences and a maximal family on an inductive type of trees. It proves the example directly. The cited theorems are not axioms in the file.

## How the counterexample works

A free ultrafilter $r$ on the naturals contains every tail. Call $X$ **$r$-compact** if each sequence in it has a limit along $r$. Countable compactness means that each sequence has a limit along *some* free ultrafilter. This is equivalent to the countable open cover definition by `cc_iff_cluster` and `cc_iff_free`. In one direction the closures of the tails have a common point, giving a cluster point. In the other direction, avoiding the first $n$ sets at step $n$ of a cover with no finite subcover would leave no cluster point.

Fix a free $r$. We construct a sequentially compact Hausdorff space in which a distinguished sequence has no $r$-limit.

1. **Potential limits.** Use points of two forms, leaves $l_n$ and nodes $v_f$ named by sequences of earlier trees. Put $K(l_n)=\varnothing$ and $K(v_f)=\operatorname{ran} f$. Declare $U$ open exactly when $K(x)\setminus U$ is finite for every $x\in U$. We work in a subset $M$ containing all leaves, closed under taking rows $K(x)$, such that distinct rows meet in finite sets. Require in addition that each point of $M$ have an open neighborhood whose trace on the leaves is outside $r$. These conditions hold for the leaves alone and pass to unions of chains. Choose a maximal such $M$ by Zorn’s lemma.
2. **Disjoint open neighborhoods.** Suppose disjoint countable seed sets $A,B\subseteq M$ together meet every row in only finitely many points. Close their union under rows by countably many iterations. Enumerate that countable hull. Initially color $A$ red and $B$ blue. At each step assign the current point a color if it lacks one, and give every uncolored member of its row the same color. A point still lacking a given color has only finitely many children of that color. This invariant holds initially and persists because distinct rows intersect finitely. The two final colors are disjoint open sets. In particular the subspace $M$ is Hausdorff, by taking two singletons. The proof appears in `color_one`, `split_open` and `hausdorff`.
3. **Every infinite set meets a row infinitely.** Otherwise take two disjoint injective sequences in that set, and apply Step 2 to their ranges. At most one resulting open set can have leaf trace in $r$. Choose the sequence $f$ on the other side. Its node $v_f$ must be new because its own row meets the original set infinitely. Adjoin that node to $M$. Its row lies in the chosen open set, so adjoining the node to that open set gives it an allowed neighborhood without changing the trace. All other conditions persist, contradicting maximality. This is `hits_row`.
4. **Sequential compactness.** A sequence taking a value infinitely often has a constant subsequence. Otherwise it eventually avoids each finite set. Its range meets some row infinitely by Step 3. Extract a subsequence in the row. It converges to the corresponding node by the definition of openness.
5. **The product.** Use one factor $M_r$ for each free ultrafilter. The sequence whose $n$th term is the tuple of $n$th leaves cannot converge along any free $r$, because its $r$th coordinate fails to do so. Thus the product is not countably compact.

## Remaining variants

| Margin | Question | Scope of the proof |
|---|---|---|
| 517 · 1.1 | Arbitrary products of sequentially compact Hausdorff spaces | **No.** Full Lean counterexample as above. |
| 518 · 1.2 | A ZFC counterexample with Tychonoff factors | `tychonoff_criterion` reduces productivity to a single free ultrafilter working in every sequentially compact Tychonoff space. The separation argument above only supplies Hausdorffness. No ZFC Tychonoff example or relative consistency of productivity is established here. |
| 519 · 6.1 | Arbitrary products of sequentially compact Hausdorff topological groups | `group_criterion` gives the same reduction for that class. No group realization of the example or universal ultrafilter for groups is established here. |

For a class of spaces, the quantifiers in `productive_iff` are essential. If no ultrafilter works uniformly, choose one offending factor for each free ultrafilter and repeat Step 5. Conversely, if one ultrafilter works for the whole class, choose its limits coordinatewise. The Lean equivalence tests index types in the lowest universe, which already include the free ultrafilters. The sufficient direction `cc_product` allows arbitrary index universes. For a single space `powers_iff` shows that testing the power indexed by all its sequences suffices. For later work on the separable version see [Corral, Dow and Szeptycki, *Sequentially compact separable spaces*](https://arxiv.org/abs/2507.14973).

The file prints the dependencies of its principal theorems. They use only propositional extensionality, classical choice and quotient soundness.
