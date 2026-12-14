# Chapter 66 · Moscow questions on topological algebra

K. L. Kozlov, E. A. Reznichenko and O. V. Sipacheva, *Open Problems in Topology II* (2007), pp. 711–726. The ledger at the end distinguishes proofs, literature results and remaining gaps. Only the results explicitly associated with [Chapter66.lean](Chapter66.lean) are formalized.

## Questions 2.2, 2.6 and 2.7 · Affirmative

As usual in discussing retracts of groups, assume the space being retracted onto is nonempty. If empty spaces are allowed, the empty set embeds in a group and the empty odd-word map is continuous. The empty set cannot be a retract of a group, so 2.7 would then have a degenerate exception.

**2.2.** An M-homomorphism onto $X$ from an M-closed part of a group transfers the identity
$$
m(m(a,b,c),d,e)=m(a,b,m(c,d,e)).
$$
Indeed, lift the five entries to that part, apply group associativity and map back. A retraction is surjective, so this applies to $r^m$. Fix $o\in X$ and set $xy=m(x,o,y)$ and $x^{-1}=m(o,x,o)$. The displayed identity gives associativity, and the Mal'tsev identities give the unit and cancellation. Specifically $m(m(o,x,o),o,x)=m(o,x,m(o,o,x))=o$. The same identities give $xy^{-1}z=m(x,y,z)$. Both operations are continuous for continuous $m$. Thus one can use the identity embedding on the original space. Lean checks the transfer in `heapAssoc_of_quotient` and the topological group construction in `question22`. No continuity of the retraction is assumed.

**2.6.** Write $F=F(X)$ and form the topological group
$$
W=(F\times F)\rtimes C_2
$$
where the nonidentity element switches the two coordinates. The map $x\mapsto(x,x^{-1},1)$ is continuous and each image is an involution. Here $1$ in the last coordinate denotes the nontrivial bit. Extend by the defining property of $F$ to a continuous homomorphism $\Phi:F\to W$. For any word $w=x_1^{\epsilon_1}\cdots x_n^{\epsilon_n}$ with signs $\pm1$, multiplication gives
$$
\Phi(w)=
\big(x_1x_2^{-1}x_3\cdots x_n^{(-1)^{n+1}},
x_1^{-1}x_2x_3^{-1}\cdots x_n^{(-1)^n},n\bmod 2\big).
$$
The first projection is continuous on all of $F$. Restricted to odd words, this is exactly $s_\infty$, including independence from cancellations. It fixes every alternating odd word. No inductive-limit topology on $F$ is required.

Lean constructs the Hausdorff topological group `Twist`, verifies its product and inverse laws and continuity, and computes the homomorphism by induction on arbitrary signed lists in `compute`. The clause `Extension` is the continuous extension property of the specified generating map into Hausdorff topological groups of the same universe as $F$. The result `question26` takes this property and continuous inclusion as hypotheses. It produces the map into the subtype of alternating odd words with its subspace topology. The argument does not construct the Markov free group itself.

**2.7.** The third coordinate of $\Phi$ gives a clopen partition. Extend the odd-word retraction by a constant member of $M(X)$ on even words. This realizes $M(X)$ as a retract of $F(X)$, proving (iii). Composition with an M-retraction gives (i). For (ii), any nonempty M-closed subset already has a topological group structure by the construction for 2.2 applied to its identity map. The corresponding theorems are `question27iii`, `question27i` and `question27ii`. The first two use algebraic generation by finite signed words. All five principal axiom checks report only `propext`, `Classical.choice` and `Quot.sound`.

This also gives the equality **M-retral = retral** in 2.3. For the reverse implication, extend an embedding in a group admitting a retraction by freeness, compose with the given retraction and restrict to $M(X)$.

## Questions 1.18–1.19 · Graev completions

These paper proofs use the pointed Graev convention. The base point $o$ represents the identity. If the identity is adjoined to the generating set, apply the construction to that enlarged metric alphabet. The metric is two-sided invariant. The description below works for both the free group and its free Abelian analogue.

### Computing the norm at a finite stage

Use finite lists of signed nonbase letters. Choose disjoint pairs of positions of opposite sign. For the free group require the arcs to be noncrossing, so indices $i<j<k<l$ cannot give pairs $(i,k),(j,l)$. For the Abelian group allow arbitrary pairings. Unpaired positions are permitted. Minimize
$$
\sum_{(i,j)\ \mathrm{paired}} d(x_i,x_j)
+\sum_{i\ \mathrm{unpaired}} d(x_i,o).
$$
Call the answer $N(w)$ and use zero for the empty list.

Inserting adjacent inverse letters costs nothing extra, by pairing them. Deleting adjacent inverse letters cannot raise the minimum either. If paired to one another, remove the pair. If both were unmatched, discard both. If just one was matched, unmatch its former partner and apply the triangle inequality through the deleted letter. If both had other partners, splice their two arcs into one pair of opposite signs, again using the triangle inequality. The splice preserves noncrossing because the deleted endpoints are consecutive, so one can follow the old arcs and join them in an arbitrarily small neighborhood of the intervening segment. The unrestricted minimum is also invariant under permutation. Thus both functions descend to the stated groups.

Concatenation proves subadditivity, inversion preserves costs, and matching outer conjugating letters proves conjugacy invariance by applying the inequality in both directions. Zero cost forces complete matching by inverse letters, which reduces to the identity by removing innermost pairs in the noncrossing case and by commutation in the other case. Two letters $xy^{-1}$ give exactly $d(x,y)$ by the triangle inequality. Finally every invariant group norm inducing $d$ is at most every matching cost. In the noncrossing case split off the first letter if unpaired. If it is paired, split off the initial block $x^\epsilon u y^{-\epsilon}$. The norm of that block is bounded by the norm of $u$ plus $d(x,y)$, and all its inner pairs stay inside. Induct on length. In the Abelian case simply collect pairs. This proves maximality and hence the Graev formula.

### 1.19 · A model by summable products

Use as atoms the words $hxy^{-1}h^{-1}$ of cost $d(x,y)$, allowing $x$ or $y$ to be $o$. In the Abelian case omit $h$. The finite proof above explicitly factors every word into atoms at its minimum cost. For negative-first pairs use that $x^{-1}y$ is conjugate to $yx^{-1}$. In particular the factorization needs no minimization over infinitely many conjugators.

Represent a point by a stream of finite blocks $a_n$ with summable costs. Each block is a finite list of atoms with its cost the sum of their costs. Set $A_0=1$, $A_n=A_{n-1}a_n$. Use
$$
D(a,b)=\lim_n N(A_n^{-1}B_n)
$$
and identify streams at distance zero. The error at stage $n$ is at most the sum of both remaining cost tails by invariance. Multiplication has blocks $B_{n-1}^{-1}a_nB_{n-1}b_n$ and inversion has blocks $A_{n-1}a_n^{-1}A_{n-1}^{-1}$. Conjugate atoms individually and reverse their order on inversion. These recipes preserve summability and give exactly the expected products and inverses at each finite stage. Invariance makes the operations well defined on the quotient.

Finite words embed by padding with identities and are dense by the tail estimate. For completeness, from a Cauchy sequence of streams choose a subsequence with successive distances at most $2^{-k}$ and approximate its $k$th member by a finite prefix $P_k$ within $2^{-k}$. Start with $P_1$ and use minimum-cost blocks for $P_k^{-1}P_{k+1}$. Their costs are summable by the triangle inequality. The resulting stream is the limit of the original sequence. This supplies a complete group with concrete representatives, arithmetic and a finite-stage distance formula.

### 1.18 · Which spectra occur?

For either version there are two cases.

1. If distinct letters have a common positive lower bound on distance, the group is already complete since every nonidentity norm has that lower bound. Its spectrum is precisely the finite matching minima above. In particular an exact parametrization of the discrete case uses any index set with a marked element and a symmetric nonnegative array with zero diagonal, a common positive lower bound off the diagonal and the triangle inequalities. Take the union of the finite-list minima, including zero. Every such array realizes its prescribed spectrum by the construction above. This parametrization uses only arrays and finite minimizations, with no completion step. It does not assert an intrinsic arithmetic classification of those subsets of the real line.
2. In every other case the spectrum of the completion is **all of $[0,\infty)$**.

To prove the second assertion use the isometric copy of the **completed alphabet** inside the completed group, obtained by extending the inclusion. We claim that in this alphabet there are pairs $u_n,v_n$ with $0<d_n=d(u_n,v_n)\to0$ and a single real 1-Lipschitz function $f$ satisfying $f(u_n)-f(v_n)=d_n$ for every $n$. Start with distinct pairs at positive distances tending to zero. If the first endpoints have a Cauchy subsequence with limit $p$, the corresponding other endpoints also converge to $p$. Pick one endpoint distinct from $p$ in each such pair as $u_n$, put $v_n=p$ and take $f=d(\cdot,p)$. Otherwise, some subsequence of first endpoints is $\epsilon$-separated, since a totally bounded sequence has a Cauchy subsequence. Discard distances $\ge \epsilon/4$. Assign the first endpoints their pair distances and the second endpoints zero. Across different pairs the separation exceeds $\epsilon/2$, so the assignment is 1-Lipschitz. Extend by the infimum of value plus distance over the assigned points.

Subtract $f(o)$ and extend from the original generators to a homomorphism to $(\mathbb R,+)$. It is 1-Lipschitz by the finite matching formula, so extends to the group completion and agrees with the normalized $f$ on the completed alphabet. Given $t\ge0$, greedily subtract as many copies of $d_n$ as possible from the current remainder at stage $n$. The remainder is then less than $d_n$, so $t=\sum k_n d_n$ for nonnegative integers $k_n$. The products of $(u_nv_n^{-1})^{k_n}$ converge in the completion since the sum of costs is finite. Their limit has norm at most $t$, and its real image is $t$, proving equality. This argument uses only invariance, the original isometric inclusion and the Lipschitz extension property.

## Questions 4.1 and 4.2 · Consequences of a published theorem

For separable metrizable $Y$, [*Stratifiability of $C_k(X)$ for a class of separable metrizable $X$*, Topology Appl. 155 (2008), 2060–2062](https://doi.org/10.1016/j.topol.2007.04.030) states the equivalence of stratifiability of $C_k(Y)$ and Polishness of $Y$. Thus **4.2 is affirmative** in all the specified cases, by closure of Polish spaces under countable products.

For **4.1**, $K\setminus X$ is Polish exactly when $X$ is $F_\sigma$ in $K$. An uncountable $\lambda$-set cannot be $F_\sigma$ there. Otherwise it would contain a Cantor set, in which a countable dense subset would have to be a dense $G_\delta$, contradicting the Baire theorem. Every countable $X$ works.

An uncountable $\lambda$-set exists in ZFC. In $\omega^\omega$ recursively choose $f_\alpha$ for $\alpha<\omega_1$ eventually strictly dominating all predecessors, possible by diagonalization at each countable stage. Relative to this family the tail from $\alpha$ onward is defined by $f\ge^* f_\alpha$, an $F_\sigma$ condition. Every countable subset lies in a countable initial segment, which is relatively $G_\delta$, and one can delete its remaining countably many points while staying $G_\delta$. Embed $\omega^\omega$ as the irrationals in the unit interval. This disproves the general $\lambda$-set assertion. The universal claim for $|X|<\mathfrak b$ holds precisely if $\mathfrak b=\aleph_1$, by the same example when $\mathfrak b>\aleph_1$.

## Questions 5.1–5.3 · Tests on a single compact space

These are paper criteria in terms of closed invariant equivalence relations. They may require large spaces or families of pairs.

Fix $B=\beta_G X$. For $P\subset B^2$ let $[P]$ be the intersection of all closed $G$-invariant equivalence relations containing $P$. Call a relation safe if it contains no pair $(x,b)$ with $x\in X$ and $b\ne x$. Every compact $G$-extension is a quotient of $B$ by such a safe closed invariant equivalence relation, in reverse order of inclusion. Here are the details.

* For a quotient $q:B\to L$ onto a compactification, if $q(b)=q(x)$, choose a net from $X$ converging to $b$. Its image converges to $q(x)$, hence the net converges in $X$ to $x$ and $b=x$.
* Conversely a closed equivalence relation gives a compact Hausdorff quotient. Singleton fibers over $X$ make the restriction an embedding, since for an open neighborhood $U$ of $x$ in $B$ the complement of $q(B\setminus U)$ is a neighborhood of $q(x)$ contained in $q(U)$. Invariance descends the action continuously because the product of the quotient map with the identity on $G$ is quotient. Indeed a closed surjection with compact fibers remains closed after taking such a product, by a finite tube argument.

**5.1.** Put $D=\{p\in B^2:[\{p\}]\text{ is safe}\}$. The semilattice is a lattice in the chapter's complete sense exactly when $[D]$ is safe. Every safe closed invariant equivalence relation is contained in $D$, and every pair in $D$ already belongs to such a relation. Hence $[D]$ is precisely the least possible common superrelation. If safe it gives the least compactification, and arbitrary nonempty families have infima by the same construction. Suprema correspond to intersections.

A minimal element exists exactly when some $P\subset D$ has $[P]$ safe but $[P\cup\{p\}]$ unsafe for every $p\in D\setminus[P]$. A strictly larger safe relation necessarily adds such a pair, and conversely each successful addition produces a strict enlargement. The tests distinguish the existence of a maximal safe collection of identifications from safety of *all* individually possible identifications together.

**5.2.** A sufficient condition when $X,Y$ have the same maximal compact $G$-extension $B$ is that they yield the same set $D$, or sets carried to each other by an equivariant homeomorphism of $B$. Indeed the allowed relations are exactly the closed invariant equivalence relations contained in $D$. This does not classify arbitrary abstract isomorphisms or handle every common ambient compactification.

**5.3.** For a given compactification $K$ take the single group
$$
H=\{h\in\operatorname{Homeo}(K):hX=X\}
$$
with the compact-open topology. Each of the three properties is attainable under some action exactly when it holds for $H$. Indeed any action witnessing the property on $K$ induces a continuous homomorphism $G\to H$, by compactness of $K$ and joint continuity. Each compact $H$-extension therefore gives a compact $G$-extension with the same underlying compactification. Comparisons are unchanged since a comparison map fixing $X$ is automatically equivariant by density. Each extremality property passes to this smaller family containing $K$.

In particular, minimality is equivalent to failure of safety on $K$ for the closed $H$-invariant equivalence generated by each single off-diagonal pair. For leastness, take $B=\beta_H X$ and require $[D]$ contained in the kernel of $B\to K$. For maximality require that kernel to be the diagonal. These tests avoid a search over actions.

## Question ledger

“Unresolved here” records the limits of this contribution. It does not assert that a question remains open in the literature.

| Local | Margin | Result or gap |
|---|---|---|
| 1.3 | 1532 | **Yes** in ZFC. See Poór and Rinot, [*A Shelah group in ZFC*, Lemma 5.21(3)](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/shelah-group-in-zfc/0E6D4386E4C6D64B6B4EF2E1529F5A22). |
| 1.4 | 1533 | Markov's equality for countable groups is recalled in the chapter. Full classification unresolved here. |
| 1.5–1.8 | 1534–1537 | Complete group dimension gap, embedding and dimension-preservation problems unresolved here. A full real norm spectrum alone does not determine dimension. |
| 1.9–1.10 | 1538–1539 | Countable-network groups and homogeneous spaces with a dimension gap unresolved here. |
| 1.11–1.13 | 1540–1542 | Excess product dimension for groups and metric factors, and prescribed power dimensions unresolved here. |
| 1.14–1.16 | 1543–1545 | Product inequalities for pseudocompact spaces and dimension bounds for bundles with compact fiber unresolved here. |
| 1.17 | 1546 | A compatible ultrametric may be rounded up to dyadic powers to get rational distances. General small inductive dimension zero case unresolved here. |
| 1.18–1.19 | 1547–1548 | Spectrum dichotomy, finite array parametrization and summable-product model above. Paper proofs. |
| 1.20–1.23 | 1549–1552 | Free group normality, quotient maps, inductive limits and free subgroups unresolved here. |
| 1.24 | 1553 | **Independent** relative to consistency. Hrušák and Ramos-García, [*Malykhin's problem*](https://www.sciencedirect.com/science/article/pii/S0001870814001753) give a model with no such group. The chapter records existence under Martin's axiom. |
| 2.2 | 1554 | Yes, Lean proof above. |
| 2.3 | 1555 | M-retral and retral coincide. Remaining separations unresolved here. |
| 2.4 | 1556 | Propagation from a single finite quotient stage unresolved here. |
| 2.6–2.7 | 1557–1558 | Yes, Lean proofs above with the stated nonemptiness convention. |
| 2.8–2.10 | 1559–1561 | Canonical retractions on non-Archimedean spaces and specified countable or metrizable classes unresolved here. |
| 2.12 | 1562 | Separately continuous Mal'tsev structures and existence of jointly continuous ones unresolved here. |
| 2.13 | 1563 | The switching construction still works for free precompact groups, since a finite extension of a product of two precompact groups is precompact. Continuity of the other retraction and general precompact retrality unresolved here. |
| 2.14 | 1564 | Classification of Abelian or Boolean group retracts unresolved here. |
| 3.1–3.3 | 1565–1567 | Weight, metrizability and Eberlein questions for convex compacta and affine functions unresolved here. |
| 4.1–4.2 | 1568–1569 | Exact answers above using the published Polishness criterion. |
| 5.1 | 1570 | Closed invariant relation tests above. |
| 5.2 | 1571 | Sufficient condition above. Full classification unresolved here. |
| 5.3 | 1572 | Reduction to the full stabilizer action above. |
