# Inverse compactness and compact subsets of remainders

J. Kulesza, R. Levy and M. Matveev, *Some problems from George Mason University*, pp. 727–730. The result below restricts possible counterexamples to Question 7 (1579). The full implication from inverse compactness to compactness remains undecided here.

**Theorem.** Suppose $X$ is inversely compact and every open cover of $X$ has a subcover of cardinal at most $\mathfrak c$. In **every Hausdorff compactification** of $X$, every compact subset of the remainder is finite.

The definition used in [Chapter67.lean](Chapter67.lean) is the independent closed family definition in the chapter and [Matveev, *Inverse compactness*](https://www.sciencedirect.com/science/article/pii/016686419400057A). Independence means that every finite prescription to belong to some family members and avoid finitely many distinct others is realized.

## The obstruction

Let $(U_i)_{i\in I}$ be an open cover indexed by a set admitting an injection $i\mapsto c_i$ into $2^{\mathbb N}$. Suppose countably many pairwise disjoint open regions each meet the complement of every finite union of cover members. Then $X$ fails inverse compactness.

Index distinct regions by tests $t=(s,P)$ where $s\subset\mathbb N$ is finite and $P\subseteq 2^s$. There are countably many tests. A test accepts $i$ if $c_i|_s\in P$. For disjoint finite index sets $A,B$ choose one distinguishing bit for every pair in $A\times B$, collect these bits into $s$, and take $P$ to consist of the restrictions of the codes for $A$. This test accepts all of $A$ and rejects all of $B$.

Writing $R_t$ for the regions, put

$$
F_i=\overline{\bigcup_{t\text{ accepts }i}R_t}\ \cap\ (X\setminus U_i).
$$

For the selected test, choose a point in $R_t$ outside the cover members indexed by $A$. It belongs to every $F_i$ for $i\in A$. Since $R_t$ is open and disjoint from every region contributing to the union for $j\in B$, the point avoids every $F_j$ for $j\in B$. This proves independence. Yet the total intersection is empty since the $U_i$ cover. In Lean, `finite_test` proves the combinatorial step and `obstruction` proves the topological assertion.

## Passing to a compactification

Let $Y$ be a Hausdorff compactification, and $K\subseteq Y\setminus X$ compact. By regularity choose for each point of $X$ an open neighborhood in $Y$ whose closure misses $K$. Their traces cover $X$. Choose a subcover of size at most $\mathfrak c$ and let $U_i$ denote the corresponding ambient opens. This selection is the only use of the covering bound.

If $K$ were infinite, it would have an accumulation point $p\in K$. Starting with the entire space as an open neighborhood of $p$, choose a different point of $K$ therein and separate the two by disjoint open neighborhoods inside the current neighborhood. Keep the neighborhood of the other point as a region and continue inside the neighborhood of $p$. This gives countably many pairwise disjoint open regions meeting $K$. Removing any finite union of the closures of the selected $U_i$ from a region leaves a nonempty open set. By density it meets $X$, so the traces of these regions satisfy the obstruction just proved.

The Lean theorem `TopologyII.Chapter67.boundary` checks this last argument in greater generality, starting with a continuous dense-range map to a Hausdorff space, a binary-coded family of ambient opens covering its image, and a compact set avoiding their closures. The passage from the covering bound to these inputs is the preceding short argument outside Lean. Both audited Lean results use only `propext`, `Classical.choice`, and `Quot.sound`.

In particular, for a locally compact Tychonoff $X$ satisfying the hypotheses, its Stone–Čech remainder must be finite, since $X$ is open in its compactification. Finite remainders still require separate analysis. The argument also leaves larger covering degrees untreated.

## Other questions

| Questions | Status in this contribution |
|---|---|
| 1–2 (1573–1574) | Neither the unconditional dimension gap nor an obstruction to dimension-preserving completion is established here. |
| 3–4 (1575–1576) | The requested patterns of dimensions of finite powers remain untreated. |
| 5 (1577) | The compact subsets of a remainder studied above do not determine the connectedness of its weak P-points. Both cases remain untreated. |
| 6 (1578) | Every cover by basic cylinders involving at most continuum many coordinates in total has a countable subcover, by projecting to their combined coordinates. A counterexample therefore needs a basic cover with no subcover of cardinal at most continuum. The closedness assumption would need to rule out such covers for a positive answer. |
| 8 (1580) | Yes to metrizability and no for the double arrow, by [Gruenhage, *Monotonically compact T₂-spaces are metrizable*](https://webhome.auburn.edu/~gruengf/preprints/mcmetric2.pdf). The repository's Chapter 1 file `DoubleArrow.lean` checks the double arrow case independently. The general theorem is external. |
| 9 (1581) | In a locally bounded topological vector space, take a bounded open neighborhood $V$ of zero. Translates of positive scalar multiples of $V$ form a base by boundedness, and affine homeomorphisms carry any one onto any other. This includes non-locally-convex quasi-normed spaces. The general case is untreated. |
