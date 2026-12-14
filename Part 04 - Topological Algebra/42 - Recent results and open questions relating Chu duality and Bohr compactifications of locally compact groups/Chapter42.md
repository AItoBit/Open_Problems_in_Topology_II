# Chapter 42 · Chu duality and Bohr compactifications

J. Galindo, S. Hernández and T.-S. Wu, *Open Problems in Topology II* (2007), pp. 407–422.

## Question 12 (976) · A criterion for arbitrary products

Let $G=\prod_{i\in I}F_i$ with finite discrete factors and put $N=\bigoplus_{i\in I}F_i$, the subgroup of elements supported on finitely many coordinates. Then $b(G_d)\cong G$ as topological groups **if and only if** $G/N$ is minimally almost periodic, meaning that all its homomorphisms into compact Hausdorff groups are trivial.

This is a quotient criterion. It does not give a procedure for reading the answer from a list of finite groups. Compare [Hart and Kunen, *Bohr Compactifications of Non-Abelian Groups*, §4, Lemma 4.5](https://www.uwosh.edu/faculty_staff/hartj/gpbohr.pdf) for countable products and [Yang, §8](https://archive.ymsc.tsinghua.edu.cn/pacm_download/637/12266-ultraprod.pdf#page=26) for work on the quotient condition.

### The Lean theorem

[Chapter42.lean](Chapter42.lean) proves `reduced_iff_continuous` separately for **each** compact Hausdorff group $K$. In fact, for arbitrary discrete factors, these conditions are equivalent.

1. Every homomorphism $G\to K$ trivial on $N$ is trivial on $G$.
2. Every abstract homomorphism $G\to K$ is continuous in the product topology.

For finite factors, $G$ is compact. Quantifying (2) over $K$ gives precisely the universal property of the identity $G_d\to G$ as a Bohr compactification. The formal proof also treats an arbitrary isomorphism below.

To prove the equivalence, (2) implies (1) by density of $N$. Conversely, let $f:G\to K$ be an abstract homomorphism and $P_B$ the coordinate projection followed by filling with identities outside $B$. Suppose a net $B_j$ eventually omits each index. Along each finer ultrafilter, $fP_{B_j}$ converges pointwise by compactness. Its limit is a homomorphism, trivial on $N$ and hence trivial on $G$. Consequently $f(P_{B_j}x)\to 1$ for every $x$. Applying this to complements of growing finite sets proves $f(P_S x)\to f(x)$ as finite $S$ increase.

For a closed neighborhood $V$ of $1$, some finite $S$ must satisfy $f(P_Bx)\in V$ for every finite $B$ disjoint from $S$ and every $x$. Otherwise choose pairwise disjoint bad blocks recursively and combine their witnesses into a single element, contradicting the previous convergence. Now $f(x)\in V$ whenever $x$ is trivial on $S$, by the finite approximations and closedness. This proves continuity.

### Why an arbitrary isomorphism suffices

The point of [`question12`](Chapter42.lean#L397) is that the isomorphism need have no prescribed action on the dense image. Write $b:G_d\to B$ for the Bohr map, choose an isomorphism $e:B\to G$ of topological groups and put $j=e\circ b$. We must recover continuity for the original product topology on the source.

Fix a finite discrete group $H$. Call a coordinate *active* if some homomorphism $p_i:F_i\to H$ has a value $p_i(y_i)\ne 1$. Let $J$ be the set of active coordinates. Every abstract $f:G\to H$ has the form $g\circ j$ for a continuous $g:G\to H$, by extending $f$ to $B$ and composing with $e^{-1}$.

1. **Count the continuous maps.** The restrictions of a continuous homomorphism to the individual factors determine it by density of $N$. Only finitely many restrictions are nontrivial. Otherwise, elements supported on individual offending factors would converge to the identity along the cofinite filter while their images avoid the identity. If $J$ is infinite, a finite subset of $J$ and a natural number specifying a finite table therefore encode each continuous homomorphism. The number of codes is at most $|J|$. See [`continuous_codes`](Chapter42.lean#L286).
2. **Encode subsets in abstract maps.** For infinite $J$, fix a bijection $d$ from pairs of finite subsets of $J$ to $J$. Choose an ultrafilter on the finite subsets containing every tail under inclusion. Given $A\subseteq J$, take the ultralimit of $x\mapsto p_i(x_i)$ at the indices $i=d(S,S\cap A)$ as $S$ varies. This is a homomorphism by continuity of multiplication. To read the bit at $k\in J$, use an element whose $i$th coordinate is $y_i$ if $k$ lies in the second component of $d^{-1}(i)$ and is the identity otherwise. Set inactive coordinates to the identity. Eventually $k\in S$, so the ultralimit differs from the identity exactly when $k\in A$. See [`abstract_codes`](Chapter42.lean#L314).
3. **Apply Cantor’s theorem.** Choosing a continuous lift $g$ for each $f$ would inject the power set of $J$ into $J$ if $J$ were infinite. Hence $J$ is finite. There are now only finitely many continuous maps, and the lift gives an injection of all abstract homomorphisms into that finite set. Every abstract homomorphism into $H$ is therefore continuous. This is [`finite_target`](Chapter42.lean#L362).

Apply the conclusion to all projections of $j$. Continuity of $j$ implies continuity of $b=e^{-1}\circ j$. The extension property then proves continuity of every homomorphism into a compact Hausdorff group, giving the quotient criterion.

Conversely, the criterion makes $b$ continuous on the compact product. Extend the identity $G_d\to G$ to a continuous homomorphism $r:B\to G$. Then $rb$ is the identity, and $br$ is the identity by density and Hausdorffness. This supplies the required isomorphism.

### Exact formal scope

The definition `IsBohr` uses dense range and existence of continuous extensions from the discrete source. These conditions imply uniqueness by Hausdorffness. The Lean theorem quantifies over groups in `Type`. `QuotientTest` represents maps out of $G/N$ by maps on $G$ killing every finite-support element. [`exists_bohr_map_iff`](Chapter42.lean#L437) gives the equivalent formulation with no prior choice of $B$ or $b$.

The proof also gives a way to rule out families of factors. For each fixed finite $H$, only finitely many factors can have a nontrivial homomorphism to $H$ ([`finite_active`](Chapter42.lean#L449)). Thus infinitely many factors sharing a nontrivial finite quotient are an obstruction even when the remaining factors are arbitrary. The separate theorem `repeated_quotient` directly constructs a discontinuous homomorphism when every factor of an infinite family surjects onto the same nontrivial finite group.

## Question ledger

For Questions 13–17, Sidon means interpolation on the Eberlein compactification, also called weak Sidon in the nonabelian setting. The results in the following table outside Question 12 are not formalized here.

| Local | Margin | Result or gap |
|---|---|---|
| 1 | 963–964 | Homeomorphisms of the Bohr spaces of the integers, their square and the rationals. Neither comparison is settled here. |
| 2 | 965 | General Chu reflexivity criterion. Only the finitely generated discrete case below is used. |
| 3 | 966 | Density of evaluation in the Chu bidual. No general deduction here. |
| 4 | 967 | Equality of the two Bohr compactifications. The implication from 3 is recorded in the chapter. |
| 5 | 968 | **No** for the discrete free group of rank two by [Thom (2013), §4](https://doi.org/10.4153/CMB-2011-155-3). |
| 6 | 969 | For finitely generated discrete groups, Chu reflexivity is equivalent to being virtually abelian by Thom. No unrestricted classification here. |
| 7 | 970 | The same theorem covers finitely generated discrete amenable groups. General locally compact case not handled. |
| 8 | 971 | [Thom, Theorem 1.1](https://doi.org/10.4153/CMB-2011-155-3) gives exactly the virtually abelian groups in the finitely generated case. |
| 9 | 972–973 | For finitely generated groups, (a) follows from Thom. General (a) and the representation decomposition in (b) are not proved here. |
| 10 | 974 | **Yes** by [Thom, Proposition 3.1](https://doi.org/10.4153/CMB-2011-155-3). |
| 11 | 975 | A MAP group with such a nontrivial convergent sequence cannot respect compactness if discrete. Its range together with its limit is infinite Bohr compact. No full classification here. |
| 12 | 976 | Necessary and sufficient reduced-product condition verified in Lean, including arbitrary isomorphisms. |
| 13 | 977 | Nontrivial Eberlein-Cauchy sequences and weak Sidon subsets. No general answer here. The two questions have opposite polarity. |
| 14 | 978 | Infinite subsets of the rank-two free group. The Bohr result in 10 does not resolve Eberlein interpolation. |
| 15 | 979 | Amenable groups. The chapter covers solvable groups. No general deduction here. |
| 16 | 980 | Infinite discrete groups. Any infinite-order element yields the cyclic-subgroup case as in the chapter. The torsion case is not settled here. |
| 17 | 981 | Nonmetrizable Rosenthal Eberlein compactification. No example or exclusion here. |
| 18 | 982 | Bohr-dense Sidon subsets of the integers. No construction here. |
| 19 | paired with 18 | Clustering at an integer. The chapter reports equivalence with 18. |
| 20 | 983 | Finite unions of $I_0$ sets for Sidon subsets of the integers. No general proof here. |
| 21 | 984 | [Graham, Hare and Ramsey](https://acta.hu/download.phtml?id=3047) give finite unions of $I_0(U)$ sets for each fixed nonempty open $U$. The suggested stronger Kronecker version is not established here. |
| 22 | 985–986 | **Yes** for nonempty open $U$ in connected compact abelian groups, including the circle, by [Graham, Hare and Ramsey](https://acta.hu/download.phtml?id=3047). If arbitrary subsets are allowed literally, **no** even on the circle. The characters $1,z$ interpolate arbitrary two values by masses at $1,-1$, whereas support restricted to $\{1\}$ forces the two values equal. |
