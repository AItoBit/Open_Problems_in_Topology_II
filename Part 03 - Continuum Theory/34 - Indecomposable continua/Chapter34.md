# Indecomposable continua

Wayne Lewis, chapter 34 of *Open Problems in Topology II* (2007), pp. 303–314, questions 660–700. In this note HI means hereditarily indecomposable. The Lean module proves results for general spaces so that no black-box axioms about the pseudo-arc are needed. The literature results below have separate citations. A question marked “remaining” is outside these proofs, without a claim about all subsequent literature.

## What the formal results establish

**The scope of Q24 matters.** Literally the answer is no. For any space $P$, take the product of copies of the discrete two-element permutation group indexed by all functions $P\to P$. This is a compact Hausdorff topological group with a clopen basis. Distinct elements can be separated on a single coordinate, and compactness of the complement of an open neighbourhood reduces the needed clopen tests to finitely many. Every subset of the index set specifies a distinct group element, by swapping exactly those coordinates. A faithful action would inject this power set into the index set, violating Cantor’s theorem. Lean checks the topology in `large_compact_group` and the obstruction in `no_faithful_action`. This counterexample uses an unrestricted product. The intended question for compact **metrizable** groups, including the finite case motivating Lewis, survives this argument.

**The map questions.** Let $R$ mean that every connected set of continuous selfmaps of $P$ is a singleton or consists of constant maps. The function space has the compact-open topology. Let $R_c$ require this only for compact connected families. A negative answer to Q22 gives $R$, hence $R_c$. The distinction is important in Q21.

* Under $R_c$, every continuous $g:X\times P\to P$ with compact connected $X$ depends on only one coordinate. Curry $g$ to a map from $X$ into the function space and apply $R_c$ to its image. For $R$, the converse characterization follows by evaluating a family on the product of that family and $P$ (`rigidity_iff`).
* If both factors have the fixed point property, apply this splitting to the second coordinate of a selfmap $(F,g)$ of their product. When $g$ depends on $p$, first find a fixed $p$ and then a fixed point of $x\mapsto F(x,p)$. When $g$ depends on $x$, take a fixed point of $x\mapsto F(x,g(x))$. Thus a counterexample in Q14 would refute $R_c$ for the pseudo-arc.
* A pseudo-contraction cannot split when $P$ is nondegenerate. A diagonal retraction corresponds to $g$ with $g(x,x)=x$ and splitting forces either projection. Under $R$ the homeomorphisms are totally disconnected, since no homeomorphism of a nondegenerate space is constant. These are conditional statements about Q19–22.

**A restriction on Q36.** In an HI continuum, intersecting subcontinua are nested, since their union is a continuum. Conversely a decomposition in a Hausdorff continuum gives intersecting subcontinua and contradicts nesting. A proper subcontinuum $K$ has empty interior. Otherwise a component through a point outside $K$ in the closed complement of its interior misses $K$ by nesting. In that compact complement the component is the intersection of its clopen neighbourhoods. Compactness yields a clopen neighbourhood disjoint from $K$. It is open in the original space as well, since it misses $K$, and gives a separation.

If the composant of $x$ is the whole space, join $x$ to each member of a countable set by a proper subcontinuum. By the Baire theorem their union misses some point $z$. A proper subcontinuum joining $x$ to $z$ contains every one of the earlier subcontinua by nesting. Thus **each countable set lies inside a single proper subcontinuum**, and no countable set is dense. The last two Lean results take `BaireSpace` explicitly. Compact Hausdorff spaces satisfy it.

## Ledger

| Q | Result and boundary |
|---|---|
| 1 | [Hoehn and Oversteegen, Theorem 1](https://par.nsf.gov/servlets/purl/10148972) prove the arc and pseudo-arc classification in the plane. The general ambient case remains here. |
| 2 | HI plus chainability suffices by Bing. Replacing chainability by weak chainability remains. |
| 3 | Yes by [Hoehn and Oversteegen, *Acta Mathematica* 216 (2016)](https://doi.org/10.1007/s11511-016-0138-0). Of the three nondegenerate homogeneous plane types only the pseudo-arc is nonseparating. |
| 4–5 | The chapter’s HI theorem for homogeneous tree-like continua reduces Q4 to positive answers to Q2 and Q5. No general proof here. |
| 6–7 | Lewis records monotone and open cases for Q6, and a special atriodic case for Q7. General preservation and chainability remain. |
| 8–10 | The plane case is covered by the classification above. No general dimension, cell-like, or circle-like conclusion here. |
| 11 | Yes by the 2016 classification. The circle, pseudo-arc and circle of pseudo-arcs are circle-like. |
| 12–13 | Continuous homogeneity versus ordinary homogeneity remains. For Q13 the chapter reduces candidates to chainable indecomposable continua. Hereditary indecomposability would suffice by Bing. |
| 14–15 | `product_fixed_point` rules out a bad partner with $R_c$ and the fixed point property. It does not show existence of bad partners. |
| 16 | `retraction_fixed_set` and Cornette’s result cited on p. 307 cover subcontinua. Arbitrary closed sets remain. |
| 17–18 | Lewis cites factorwise rigidity for powers of the pseudo-arc. For Q18 one factor follows from hereditary equivalence, and a subcontinuum with injective nonconstant coordinate projection is homeomorphic to its projected pseudo-arc. The general product cases remain. |
| 19 | `no_pseudo_contraction` excludes spaces with $R_c$. Sobolewski’s chainable case is recorded by [Illanes, p. 630](https://www.emis.de/journals/CMUC/pdf/cmuc1204/illane.pdf). Arbitrary indecomposable spaces remain. |
| 20 | `diagonal_retraction` proves the projection alternatives under $R_c$. Independently, an injective slice suffices by Illanes’s Theorem 3, since all parallel slices are pseudo-homotopic. |
| 21–23 | `homeomorphisms_disconnected` reduces Q21 to a negative answer to Q22. Illanes’s Theorem 3 rules out nontrivial compact connected families containing an injection. No unrestricted disconnectedness or dimension computation follows here. |
| 24 | Negative for unrestricted compact groups as proved above. No decision here for the intended metrizable version. |
| 25 | `q25_odd_period` proves that when $h^{2n+1}=1$, $h^{n+1}$ is a homeomorphic square root. `root_commutes` supplies a necessary condition in every period. Even periods remain. |
| 26–27 | [Hoehn and Maldonado-Garcia, arXiv:2506.11979](https://arxiv.org/abs/2506.11979), introduction, answer the planar arc version of Q26 affirmatively, with Ingram’s case for $n=2$. This gives atriodic examples. The pseudo-arc variant for general $n$ and Q27 for arbitrary graphs are separate. |
| 28–29 | On p. 311 Rogers excludes finitely generated first Čech cohomology in Q28. Krasinkiewicz’s exclusion of products with an interval also excludes a product having an arc in either factor in Q29. The full characterization and remaining products are untreated. |
| 30–33 | No essential sphere map at the borderline dimension or general solenoid surjection is constructed. An actual retraction in Q32 implies a shape retraction and hence domination in Q31, by functoriality. The existence step remains. |
| 34–35 | Lewis records cyclic group realizations and separate rigidity and dimension examples on p. 312. The requested simultaneous conditions and group classification remain here. |
| 36 | `countable_bounded` and `q36_nonseparable` give the preceding obstruction. The nonseparable existence question remains. |
| 37–38 | `composant_equivalence` verifies the partition by proper subcontinua without hereditary indecomposability. Counting the classes in the stated cases remains. |
| 39–41 | Smith’s inverse limit is the benchmark from pp. 313–314. No new nonmetric example or count of homeomorphism types is obtained here. |

## Verification

`Chapter34.lean` checks with Mathlib. The 23 named theorems use only standard Lean foundations. No assertion here relies on treating connected families as automatically compact.
