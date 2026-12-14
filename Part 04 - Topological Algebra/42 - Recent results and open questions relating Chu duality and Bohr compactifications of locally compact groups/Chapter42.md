# Chapter 42 · Chu duality and Bohr compactifications

J. Galindo, S. Hernández and T.-S. Wu, *Open Problems in Topology II* (2007), pp. 407–422.

## Question 12 · A criterion for arbitrary products

Let $G=\prod_{i\in I}F_i$ with finite discrete factors and put $N=\bigoplus_{i\in I}F_i$, the subgroup of elements supported on finitely many coordinates. Then $b(G_d)\cong G$ as topological groups **if and only if** $G/N$ is minimally almost periodic, meaning that all its homomorphisms into compact Hausdorff groups are trivial.

This is a quotient criterion. It does not give a procedure for reading the answer from a list of finite groups. Compare [Hart and Kunen, *Bohr Compactifications of Non-Abelian Groups*, §4, Lemma 4.5](https://topology.nipissingu.ca/tp/reprints/v26/tp26211.pdf#page=19) for countable products and [Yang, §8](https://archive.ymsc.tsinghua.edu.cn/pacm_download/637/12266-ultraprod.pdf#page=26) for work on the quotient condition.

### The Lean theorem

[Chapter42.lean](Chapter42.lean) proves `reduced_iff_continuous` separately for **each** compact Hausdorff group $K$. In fact, for arbitrary discrete factors, these conditions are equivalent.

1. Every homomorphism $G\to K$ trivial on $N$ is trivial on $G$.
2. Every abstract homomorphism $G\to K$ is continuous in the product topology.

For finite factors, $G$ is compact. Quantifying (2) over $K$ gives precisely the universal property of the identity $G_d\to G$ as a Bohr compactification. The universal-property translation and the further argument about isomorphisms below are paper arguments.

To prove the equivalence, (2) implies (1) by density of $N$. Conversely, let $f:G\to K$ be an abstract homomorphism and $P_B$ the coordinate projection followed by filling with identities outside $B$. Suppose a net $B_j$ eventually omits each index. Along each finer ultrafilter, $fP_{B_j}$ converges pointwise by compactness. Its limit is a homomorphism, trivial on $N$ and hence trivial on $G$. Consequently $f(P_{B_j}x)\to 1$ for every $x$. Applying this to complements of growing finite sets proves $f(P_S x)\to f(x)$ as finite $S$ increase.

For a closed neighborhood $V$ of $1$, some finite $S$ must satisfy $f(P_Bx)\in V$ for every finite $B$ disjoint from $S$ and every $x$. Otherwise choose pairwise disjoint bad blocks recursively and combine their witnesses into a single element, contradicting the previous convergence. Now $f(x)\in V$ whenever $x$ is trivial on $S$, by the finite approximations and closedness. This proves continuity.

The second checked result, `repeated_quotient`, constructs a discontinuous homomorphism when infinitely many factors share a nontrivial finite quotient. Restrict to those factors, take an ultrafilter limit of the coordinate epimorphisms and pull back to the full product. The limit kills finite support but takes a lift of a nonidentity constant to that constant. Both Lean proofs use only `propext`, `Classical.choice` and `Quot.sound`.

### Isomorphism without specifying the compactification map

Suppose only that $b(G_d)$ is topologically group-isomorphic to $G$. Then for every finite target $H$ the number of abstract homomorphisms $G\to H$ equals the number of continuous ones, by the Bohr universal property.

No fixed finite simple group $S$ can be a quotient of infinitely many factors. Indeed the preceding equality also holds for **surjections**, since dense image in a finite discrete group is surjective. Let $J$ be the set of factors surjecting onto $S$ and suppose $|J|=\kappa$ is infinite. A continuous surjection depends on finitely many coordinates. The image of each coordinate is normal in $S$, so every contributing coordinate belongs to $J$. There are at most $\kappa$ such maps. Yet each ultrafilter on $J$ gives an abstract surjection by taking the limit along fixed coordinate epimorphisms. Different ultrafilters are separated by lifting two-valued functions taking values $1$ and some $s\ne 1$. There are at least $2^\kappa$ ultrafilters. For instance identify $J$ with the finite partial binary assignments on $\kappa$ and for each total assignment extend the filter of its finite requirements. This contradicts Cantor's theorem.

For each finite $H$, only finitely many factors can therefore have nontrivial maps to $H$. Otherwise a common nontrivial image subgroup would recur infinitely often and a simple quotient of that subgroup would contradict the preceding paragraph. Hence the set of continuous homomorphisms $G\to H$ is finite and, by equality of cardinalities, contains every abstract one. Compose the Bohr map with the alleged isomorphism to $G$. Every coordinate is then continuous for the original topology. This composite has compact dense image and is injective because the original finite projections separate points. It is a homeomorphism. Thus the original identity map also realizes the Bohr compactification, as required.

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
| 12 | 976 | Necessary and sufficient reduced-product condition above. |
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
