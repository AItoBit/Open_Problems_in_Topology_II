# Chapter 63 · Problems from the Galway Topology Colloquium

Good, Marsh, McCluskey and McMaster, *Open Problems in Topology II* (2007), pp. 679–690. The numbers in parentheses are the margin numbers. [Chapter63.lean](Chapter63.lean) proves the separable universal criterion, the monotone shrinking characterization and its locally finite refinement, a Dowker transfer theorem and criteria for continuous maps and group actions. Results credited to other authors are external inputs. “Pending” records a gap in these notes.

## 1.3 (1463) · An intrinsic criterion for a separable parameter

A space $X$ has a continuous real function universal parametrized by a separable Tychonoff space **if and only if** there is a sequence $(h_i)$ in $C(X,\mathbb R)$ with the following simultaneous approximation property.

For each $f\in C(X,\mathbb R)$ one can choose neighborhoods $U(x,V)$ of $x$ for every $x\in X$ and every neighborhood $V$ of $f(x)$ so that for **any finite list** $(x_j,V_j)$ some single $i$ satisfies

$$h_i[U(x_j,V_j)]\subseteq V_j\qquad\text{for all }j.$$

The neighborhoods are chosen before the finite list. Reversing those quantifiers would lose the required local uniformity. This test uses only functions and neighborhoods on $X$. It does not quantify over parameter spaces.

**Proof.** The sets of successful indices have the finite intersection property, hence are contained in an ultrafilter $u$ on the index set. Conversely such a $u$ guarantees the finite list property. This is the formulation in `Criterion` and `Approaches`, with the same $u$ for every point of $X$.

Given a universal $F$ and dense sequence $d_i$ in its parameter space, set $h_i(x)=F(x,d_i)$. A parameter $y$ for $f$ exists. The inverse images under $d$ of neighborhoods of $y$ generate a proper filter by density. Extend it to $u$. Joint continuity at $(x,y)$ supplies the local control required in `Approaches`.

Conversely, inside the Stone space of ultrafilters take the subspace $Y$ of those $u$ approaching some continuous $f_u$ in this sense. This is Tychonoff. Each principal ultrafilter belongs to $Y$ by continuity of its function, so $Y$ has a dense sequence. The limit $f_u$ is unique since the values converge pointwise in $\mathbb R$. Define $F(x,u)=f_u(x)$. Given a neighborhood $V$ of this value choose a closed neighborhood $K\subseteq V$. There is a neighborhood $U$ of $x$ with $A=\{i:h_i[U]\subseteq K\}\in u$. For every $v\in Y$ containing $A$, pointwise convergence and closedness give $f_v[U]\subseteq K$. Those $v$ form a neighborhood of $u$, proving joint continuity. Every continuous $f$ occurs by the test. This also handles empty $X$, as any universal must realize the zero function.

Lean verifies the ultrafilter equivalence for any index type in `indexed_iff` and the precise separable case in `problem13`. The finite-list restatement above uses the ultrafilter lemma in prose.

## 2.6–2.7 (1478–1479) · Embedding tests

**Borel representatives cannot suffice in general.** Only $\mathfrak c$ Borel sets are available, since a Borel code can be given by a countable labelled tree. The realizable antichain of size $2^{\mathfrak c}$ recalled on p. 683 already precludes this. The same count excludes any family of fewer than $2^{\mathfrak c}$ representatives.

**Five is optimal across all infinite cardinalities.** For any proposed list of at most four infinite spaces take an infinite initial ordinal $\kappa$ larger in cardinality than every entry. Put five topologies in turn on $\kappa$ — indiscrete, discrete, cofinite, all downsets, all upsets. Comparability requires a list entry to embed into the test space by cardinality. The five classes of possible infinite subspaces are disjoint up to homeomorphism. The first fails $T_0$, the next two are $T_1$ and distinguished by discreteness. The last two are $T_0$ and fail $T_1$, with specialization orders a well-order and a reverse well-order in some order. Restrictions to subsets preserve the order description. No infinite linear order can be both, since an infinite well-order has an increasing sequence with no largest term in its range. Thus five entries are necessary. The theorem of Ginsburg and Sands, *Minimal infinite topological spaces* (1979), cited as [13] in the chapter, provides the matching five. The proof of the lower bound is in prose. For fixed $\kappa=\aleph_0$ the same five give an upper bound. The larger-test argument is unavailable at fixed cardinality.

## 3.3 (1482) · A monotone covering formulation

For every open $U$ and $n\in\mathbb N$, assign an open $S(n,U)$ whose closure is in $U$, monotonically in $U$. Require $S(n,U_n)$ to cover whenever $U_n$ is an increasing open cover. This is equivalent to MCP as defined on p. 685, including the closures in its empty-intersection condition. Given the MCP operator $W$ put

$$S(n,U)=X\setminus\overline{W(n,X\setminus U)}.$$

The complement of $W$ is a closed subset of $U$ containing $S$. The MCP condition for the complementary decreasing sequence gives the cover. Conversely define $W$ by the same formula with $S$ in place of $W$. Then $\overline{W(n,D)}$ misses $S(n,X\setminus D)$. Both constructions preserve monotonicity. Lean proves this in `problem33`.

For a countable open cover $(O_i)_{i\in I}$, choose an injection $e:I\to\mathbb N$. Define

$$U_n=\bigcup_{e(i)\le n}O_i,\qquad V_i=O_i\setminus\bigcup_{k<e(i)}\overline{S(k,U_k)}.$$

Each $V_i$ is open. At the first stage $n$ with $x\in U_n$, a covering set $O_i$ with $e(i)\le n$ retains $x$ because every earlier closure lies in $U_k$ for some $k<n$. Some neighborhood $S(k,U_k)$ of $x$ misses all $V_i$ with $e(i)>k$. Only finitely many indices remain. Lean proves the refinement for any countable index type in `CoverShrink.refine_open`. Monotonicity is required of $S$, and the refinement preserves the original indexing.

## 3.8 and 3.11 (1487, 1490) · Dowker squares

**Yes to both in ZFC.** Take Rudin’s ZFC Dowker space $X$. Its square is normal by the result in [*Normality in products with a countable factor*](https://www.sciencedirect.com/science/article/pii/S0166864110000805). If $X^2\times[0,1]$ were normal, its closed diagonal copy of $X\times[0,1]$ would be normal, a contradiction. Thus $X^2$ is Dowker. Lean proves the last transfer in `dowker_square` by the retraction $((x,y),t)\mapsto(x,t)$. Rudin’s construction and the square normality theorem are external.

## 4.1 and 4.3 · Assigning a separable metrizable topology

Question 4.1 has no margin number. Question 4.3 is numbered 1497.

The chapter invites a choice of “nice”. Choose separable metrizable, equivalently second countable metrizable. For **any** self-map, or **any countable** group acting on $X$, such a topology exists precisely when $|X|\le\mathfrak c$.

Necessity follows by coding points by their memberships in a countable base. For sufficiency, take an injection $a:X\to\mathbb R$ and a countable family $g_i$ containing the identity and closed under composition. Pull the topology back from $x\mapsto(a(g_i x))_i$ into the countable power of the line. The identity coordinate implies injectivity. Composition with each $g_j$ reindexes the coordinates, hence is continuous. For one map take all nonnegative iterates. Lean proves the second countable statements in `countable_action` and `single_map`. Theorems `problem41` and `problem43_countable` use separable metrizability directly, with an explicit group action in the latter.

For **arbitrary** groups, `problem43` proves that such a topology exists exactly when the following coordinate condition holds. Seek countably many functions $a_n:X\to\mathbb R$ separating points such that for every $g,x,n$ and positive rational $r$ there are $m$ and positive rational $s$ for which

$$\bigl(\forall i\le m,\ |a_i(y)-a_i(x)|<s\bigr)\implies |a_n(gy)-a_n(gx)|<r$$

for all $y$. This suffices by pulling back the countable product topology. Each finite set of inequalities on the left defines a neighborhood of $x$, so each coordinate of the action is continuous. Conversely take distances to a dense sequence $(d_i)$ in a compatible metric. These coordinates separate points. Continuity gives a ball of radius $\delta>0$ at $x$ on which the desired output bound holds. Choose $d_m$ at distance less than $\delta/2$ from $x$, then choose a positive rational $s<\delta/2-d(x,d_m)$. The single input inequality for coordinate $m$ forces $d(y,d_m)<\delta/2$, hence $d(y,x)<\delta$. The proof covers empty $X$ separately.

**Example in prose.** The cardinal bound alone fails for arbitrary groups. The full permutation group of an uncountable set cannot act continuously in such a topology. If one point is isolated all are. Otherwise distinct points have a nontrivial converging sequence at the first and a sequence of distinct points outside a neighborhood of it near the second. Choose disjoint neighborhoods first and swap corresponding sequence terms, fixing the first point. Continuity fails.

## Other questions and remaining scope

| Question | Outcome in these notes |
|---|---|
| 1.1 (1461) | General universals with property $P$ pending. The continuous function case with prescribed dense index set is proved above. |
| 1.2 (1462) | The construction gives no bound relative to $C_k(X)$ for general $k$-spaces. |
| 1.4 (1464) | Compact parameters for open $F_\sigma$ universals pending. |
| 1.5 (1465) | Metrizability from compact times second countable zero-set parameters pending. |
| 1.6–1.7 (1466–1467) | Lindelöf-$\Sigma$ zero-set characterization and continuous function metrizability implication pending. |
| 1.8 (1468) | Yes as printed. The paragraph immediately before it cites the consistent hereditarily separable example in Gartside and Lo, *Open universal sets*, Topology Appl. 129 (2003), 89–101. Hereditary Lindelöfness would be a different question. |
| 1.9–1.10 (1469–1470) | Consistency for hereditary ccc and the ZFC hereditary Lindelöf degree comparison pending. |
| 1.11–1.12 (1471–1472) | Both consistency questions on Borel parameters and compact decompositions pending. |
| 2.1 (1473) | Realizing every $\mathfrak c^+$-sized order in the line pending. |
| 2.2–2.5 (1474–1477) | For discrete $X$, subspaces compare just by cardinality, so an antichain of two already fails. The general ambient-space classification, including Polish spaces, remains pending here. |
| 2.6–2.7 (1478–1479) | Borel case and unrestricted five-space minimum above. Exact fixed-cardinal minima pending. |
| 3.1–3.2 (1480–1481) | Single measurable cardinal and nMCP implications pending. |
| 3.4–3.6 (1483–1485) | Both Moore space metrizability questions and the monotone $\delta$-normal separation example pending. |
| 3.7, 3.9, 3.10 (1486, 1488, 1489) | Additional manifold, group and monotone normality requirements for Dowker squares pending. |
| 3.12–3.14 (1491–1493) | Sharp bases with collectionwise normality, Moore spaces and Dowker spaces pending. |
| 4.2 (1494–1496) | Compact metric, line and Euclidean requirements pending. The preceding pullback need not have those properties. |

To check the formal part run `lake env lean Chapter63.lean` in the matching Mathlib project. Axiom reports use only standard Lean foundations.
