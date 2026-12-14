# Questions on weakly infinite-dimensional spaces

Vitalii V. Fedorchuk, chapter 58 of *Open Problems in Topology II*, pp. 637–645. The numbering below matches the supplied chapter including its margin numbers 1342–1376.

## Q9 (1350) has an affirmative answer

Suppose that every $G_\delta$ subspace of $X$ is weak $m$-C. Here $m$ may be a fixed integer at least two or $\infty$, which allows each row to have any finite size. Let $A\subseteq X$ be arbitrary. Take a sequence of systems of relatively closed sets $F_{ni}$ in $A$, disjoint for fixed $n$. Regard the sets as subsets of $X$ and put

$$
C_{ni}=\overline{F_{ni}}^{\,X},\qquad
B=\bigcap_n\bigcap_{i\ne j}\bigl(X\setminus(C_{ni}\cap C_{nj})\bigr).
$$

The equality $C_{ni}\cap A=F_{ni}$ gives $A\subseteq B$. There are only countably many prohibited intersections, so $B$ is a $G_\delta$. Each row of $C_{ni}\cap B$ is a disjoint closed system on $B$, of the same size as before. Choose disjoint open neighbourhoods in each row whose union across all rows covers $B$. Tracing them on $A$ solves the selection problem for the original systems. Normality of $A$ also follows. Repeat a disjoint closed pair at each level and take the two disjoint open neighbourhoods in the first level. Any ambient $T_1$ assumption passes to subspaces independently.

The argument proves the statement without assuming hereditary normality. Compare Fedorchuk, [*Weakly infinite-dimensional spaces*](https://www.mathnet.ru/eng/rm6212), Russian Math. Surveys **62** (2007), Proposition 1.32, which includes hereditary normality among its hypotheses.

In [Chapter58.lean](Chapter58.lean), `closed_system_lift` works even for countable rows. The assertion for finite systems follows from `weak_selection_of_gdelta` and `normal_of_selection`, combined in `q9`, `q9_finite` and `q9_infty`. The selection problem uses sequences of nonempty finite systems with open neighbourhoods. Empty sets are allowed as entries. Repeated empty entries can be dropped, retaining one if the entire row is empty, then restored with empty neighbourhoods. A singleton row permits choosing the whole space there. For the alternative convention allowing arbitrary neighbourhoods, the same trace argument works since preimages under inclusions preserve neighbourhoods.

The companion result `open_rows_lift` extends each relative open set to an ambient open set, taking $B$ to be the intersection of the unions of the extended rows. This works even for uncountable covers. In `open_selection_of_gdelta`, a disjoint refinement is indexed by the original cover because one can group all refining sets assigned to one member by taking their union. This extension need not preserve local finiteness. For Q8, `q8_closed_retract` instead pulls the covers back along a retraction and restricts the refinements to its image. This preserves local finiteness.

## Consequences of two published theorems

**Weak classes and ranks.** Fedorchuk and Osipov, [*Certain classes of weakly infinite-dimensional spaces and topological games*](https://doi.org/10.1016/j.topol.2007.11.007), Topology Appl. **156** (2008), 61–69, identify all the weak $m$-C classes, including $m=\infty$, with weak infinite dimensionality. Their weak transfinite ranks coincide with Borst's rank $\dim_2$. This gives Q6 and Q26 affirmatively and Q27 negatively.

On a compact Hausdorff space, a discrete family of closed sets is locally finite and hence finite. The formal lemmas `finite_row_of_compact` and `q4_compact_expansion` convert weak $\infty$-C to the required expansions of discrete systems. Compact Hausdorff spaces are collectionwise normal. Thus weak C and weak $\infty$-C coincide there.

**Dependence on the example in the chapter.** The following consequences use the chapter's assertion on pp. 637–638 and 642 about Borst's $E_{\omega_0}$, cited there as a 2005 preprint [5]. Its construction is not verified here. On that input the example is compact metrizable, weakly infinite-dimensional and fails C. Thus it is weak C and weak $\infty$-C, yet fails $\infty$-C, giving a negative answer to Q4 and the $\infty$ case of Q5. The identity map on it is closed, with singleton fibres, refuting the first assertion of Q15 for $m=\infty$. Its weak $\infty$ rank is $\omega_0$, strictly smaller than its undefined ordinary $\infty$ rank, giving Q28. These deductions do not settle which finite bound, if any, separates ordinary $m$-C from weak $m$-C.

**Products and squares.** Michael Levin's [*A dimensional property of Cartesian product*](https://www.impan.pl/shop/en/publication/transaction/download/product/88936), Fund. Math. **220** (2013), Theorem 1.1 with $n=1$, gives a closed one-dimensional subset in the product of three hereditarily infinite-dimensional compact metric spaces. Here hereditary infinite dimensionality means that the compactum is infinite-dimensional and each nonempty closed subset has dimension zero or infinity.

This gives **negative answers to all four parts of Q18 for each listed property and to all four parts of Q20**. The square cases require one extra step.

1. For Q18 choose a compact metric strongly hereditarily non-$P$ space $X$ by the chapter's Theorem 3, starting with the strongly infinite-dimensional Hilbert cube. Each listed $P$ contains every finite-dimensional metrizable space. Thus $X$ is hereditarily infinite-dimensional and is also strongly hereditarily non-1-dimensional, so this choice works for Q20 too.
2. Fix either the closed-subset or the all-subsets test. If $X^2$ fails that test, $X$ itself witnesses failure of preservation by squaring. Otherwise $X^2$ qualifies as an input. Indeed it contains a closed copy of $X$, and the listed properties pass to closed subspaces of compact metric spaces. For the weak finite systems this is `WeakC.closed`. For open covers extend each relative open set by adding the complement of the closed subspace before applying selection.
3. By Levin, $X^3$ contains a closed one-dimensional compactum $T$. Fix a point of $X$ as a fourth coordinate. Then $(X^2)^2$ contains a closed copy of $T$, violating either test. This gives a square counterexample with input $X^2$. A square is also a product of two eligible inputs.

The formal statements `cube_into_square_square` and `square_counterexample` check the embedding and both choices of the avoidance test. They take the closed obstruction in the cube as a hypothesis. The chapter's existence theorem, Levin's dimension theorem and the dimension-theoretic interpretation are external to Lean. The argument does not assert that every eligible square fails.

For **Q21** the same theorem excludes a metrizable witness. A positive-dimensional finite-dimensional compact metric space contains a one-dimensional compact subset by the classical intermediate dimension theorem. Consequently any infinite-dimensional metrizable witness with no one-dimensional subset would already be hereditarily infinite-dimensional, and its cube would fail. Q21 itself allows nonmetrizable compact spaces.

## Question ledger

“Unresolved here” records the scope of this contribution. It makes no claim of an exhaustive literature search or of priority. The labels “Borst input” refer to the specific dependency above.

| Q | Margin | Result or remaining issue |
|---|---|---|
| 1 | 1342 | Existence of an $\infty$-C space failing lf-C unresolved here. The chapter excludes compact examples. |
| 2–3 | 1343–44 | The adjacent finite equalities and $\omega$-C versus C are unresolved here. With the Borst input they cannot both hold universally. |
| 4 | 1345 | Negative with the Borst input. The compact discrete-family reduction is formalized. |
| 5 | 1346 | Yes for two by `q5_binary`. Use the complements of the opposite members of each cover as the disjoint pair. Every chosen expansion must refine the cover. Negative for $\infty$ with the Borst input. Other fixed finite bounds unresolved here. |
| 6 | 1347 | Yes by Fedorchuk–Osipov. |
| 7 | 1348 | Equivalent to the universal finite equalities of Q2, since weak $\omega$-C equals ordinary 2-C and the ordinary classes are nested. |
| 8 | 1349 | Yes for closed retracts in Lean. The chapter also gives a countably paracompact collectionwise normal case. The general case is unresolved here. |
| 9 | 1350 | Yes, fully proved in Lean. |
| 10–11 | 1351–52 | Weak paracompactness and collectionwise normality variants unresolved here. Both conclusions hold in the paracompact finite-dimensional case by the chapter. |
| 12 | 1353–54 | Both follow under strong paracompactness from Theorem 1 and the inclusions on p. 638. Ordinary paracompactness unresolved here. |
| 13 | 1355 | Yes for separable metrizable spaces by equality of the classical dimensions. The nonseparable case remains outside this proof. |
| 14 | 1356 | The completely paracompact metrizable case follows from Smirnov as recorded on p. 639. The nonmetrizable case is unresolved here. |
| 15 | 1357–58 | First claim fails at $\infty$ with the Borst input. The other cases are unresolved here. Both claims hold if the base has C by Theorem 2. |
| 16–17 | 1359–60 | For compact metric spaces parts (2) and (3) reduce to the same weak infinite dimensionality question in each row. Neither the general product nor light-map implications are settled here. |
| 18 | 1361 | All four negative for each listed $P$ by the triple-product argument above. |
| 19 | 1362 | Passage from closed subspaces to arbitrary ones is unresolved here. |
| 20 | 1363 | All four negative by the same square argument. |
| 21 | 1364 | No metrizable example. The full compact question is unresolved here. |
| 22 | 1365 | Yes if the given one-dimensional subspace is $\sigma$-compact. Otherwise not decided here. If every compact piece had dimension zero, the countable closed sum theorem would give dimension zero for their union. |
| 23 | 1366 | Finite-dimensional case by (3.1). General adjacent rank equalities unresolved here. |
| 24 | 1367 | A negative Q3 yields the desired witness by Theorem 4. Existence unresolved here. |
| 25 | 1368 | Equivalent to existence of a hereditarily infinite-dimensional metrizable C-compactum, as explained below. |
| 26–27 | 1369–70 | Yes and no, respectively, by equality of all weak ranks. |
| 28 | 1371 | Yes at $\infty$ with the Borst input. |
| 29 | 1372 | (2) reduces to (1) at $m=2$. For nonempty finite-dimensional compact metric spaces both follow from the interval product formula. General ordinal versions unresolved here. |
| 30–31 | 1373–74 | Q30 implies Q31 by monotonicity. The general inequalities are unresolved here. |
| 32–33 | 1375–76 | Q33 implies Q32 by the chain of inductive ranks. Q33 also implies Q30 by Theorem 9. General equalities unresolved here. |

For the **Q25 equivalence**, an infinite-dimensional metrizable C-compactum has an ordinal $\dim_\infty$ at least $\omega$ by (3.1) and Theorem 4. Any positive finite-dimensional subcompactum would have strictly smaller positive rank, excluding it from a Q25 example. Conversely, given a hereditarily infinite-dimensional metrizable C-compactum, take among its positive-dimensional compact subsets one of least $\dim_\infty$. These ranks are defined since C passes to closed subspaces. This least-rank subset is infinite-dimensional by heredity and satisfies the required minimality. The reduction does not supply the initial example.

## Formal verification

Run `lean Chapter58.lean` in the configured Mathlib environment. The module compiled with Lean 4.24.0. All 18 named theorem checks reported only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. No literature result has been introduced as a Lean axiom.
