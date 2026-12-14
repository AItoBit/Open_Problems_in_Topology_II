# A countable tree test for the compact-avoiding game

Marion Scheepers, Chapter 8, pp. 61–89. [Lean proof](Games.lean) · Namespace `Scheepers`.

## Problem 9, margin 191

A **compact transversal** for a family of nonempty compact sets is a compact subset of the ambient space meeting every member of that family. The following two conditions together characterize the spaces in Problem 9.

1. If every countable subfamily of a family of nonempty compact sets has a compact transversal, the entire family has one.
2. Consider any **countable** rooted tree of finite sequences of nonempty compact sets. At each node suppose the set of possible next labels has no compact transversal. Then there is a branch whose set of labels has no compact transversal.

The criterion uses only compact subsets and countable trees. It still involves a branch condition. It gives no classification by standard separation or covering properties. The Lean theorem `problem9` proves both directions, for arbitrary topological spaces. In the noncompact locally compact Hausdorff case requested in the chapter one can test against nonempty compact sets alone. The empty compact test just requires a nonempty family, which already follows by testing a singleton.

**Necessity.** If ONE has no winning strategy, playing a fixed compact-avoiding family forever yields a countable compact-avoiding subfamily. This is the contrapositive of condition 1. In a tree as in condition 2 let ONE offer the available next labels at each node, with the root offer as a default off the tree. A counterplay stays in the tree and yields the branch.

**Sufficiency.** Given a strategy of ONE, use condition 1 to thin its offer at each finite history to a countable compact-avoiding offer. The reachable histories form a countable tree by induction on the level. Condition 2 gives the counterplay. This construction allows repetitions. The payoff depends on the range of the responses. It uses no determinacy assumption.

**Example.** If the compact subsets have a countable cofinal family $K_n$ under inclusion, choose the next response disjoint from $K_n$ in inning $n$. This answers every strategy, as proved in `hemicompact_noWin`. The abstract `noWin_iff` and `noWin_sone` apply to any fixed predicate on families.

## Other obligations

Pending means unproved in this development. It is not a literature-status assertion.

| Item | Margin | Evidence or remaining task |
| --- | --- | --- |
| Problems 1–3 | 183–185 | The no-win to selection implication in 2 is verified by `noWin_sone`. The converse, undetermined example and cardinal equality are pending. |
| Problems 4–6 | 186–188 | Pending point games at a limit, local compactness example and finite-power separation. |
| Problem 7 | 189 | [Guzmán](https://arxiv.org/abs/1810.08763) constructs a positive-Ramsey MAD family in ZFC. This is a literature answer only. |
| Problem 8 | 190 | The payoff requires local finiteness. The compact-transversal test for 9 does not give the requested example. |
| Problem 9 | 191 | Exact countable tree criterion above. |
| Problems 10–12 | 192–194 | Pending open-family selection separations, the reverse game implication, and the Souslin-line model. |
| Problems 13–15 | 195–197 | Pending cardinal identification, Lusin-set model and variable-cover-size game. |
| Conjecture 1, Problems 16–18 | 198–202 | Pending box powers, paracompactness and the function-space Banach–Mazur games. |
| Conjectures 2–4, Problem 19 | 203–206 | Pending ordinal spectra and consistency assertions. |
| Conjecture 5, Problems 20–21 | 207–209 | Page 82 repeats the same tactic length on both sides. The intended comparison is a winning $(k+1)$-tactic and no winning $k$-tactic. [Brian, Dow, Milovich and Yengulalp](https://arxiv.org/abs/1912.03327) give a consistency result against the intended conjecture. No model construction is formalized here. |
| Conjectures 6–8 | 210–212 | Pending three-tactic, countable-finite and coding-strategy questions. |
| Problems 22–24 | 213–215 | Pending Lusin-set partition relations and the converse of the polarized partition statement. |
