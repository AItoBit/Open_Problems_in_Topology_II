# Chapter 65 · Topology in North Bay

A. Karasev, M. Tuncali and V. Valov, pp. 697–710. The chapter has 28 labeled problems. The margin sequence 1505–1531 omits Problem 4.2 on p. 704. Problem 3.2 is read with the hypotheses of 3.1, as indicated by the surrounding text. The cross-reference to 2.1 would leave the map undefined.

## Answers established in the literature

**2.2 (1506). Yes.** Dydak and Levin, [*Maps to the projective plane*](https://doi.org/10.2140/agt.2009.9.549), Algebraic & Geometric Topology 9 (2009), prove the extension criterion for finite-dimensional metrizable spaces. Apply it to the given finite-dimensional compactum with mod-two cohomological dimension at most one. This yields the absolute extensor property for the real projective plane. The cited theorem is external to this Lean file.

**3.1–3.4 (1512–1515). Yes.** See V. Gutev and V. Valov, [*Open maps having the Bula property*](https://faculty.nipissingu.ca/veskov/files/2024/05/64.pdf.pdf), Fundamenta Mathematicae 205 (2009), 91–104, also [arXiv:0801.1904](https://arxiv.org/abs/0801.1904). Here are the precise applications.

- For 3.1 use Theorem 5.1 with the whole domain as the open section. Metrizable bases are paracompact. Each compact fiber is complete for the metric inherited from the domain, and perfection rules out isolated points. The ambient metric need not be complete. Projecting the resulting map onto the interval proves 3.2.
- For 3.3 take the two inverse images of the endpoints under the interval coordinate. They are closed, disjoint, and both project onto the whole base. Theorem 1.1 also applies directly since the fibers are infinite and closed in a normal space.
- For 3.4 apply Corollary 4.3. Every nonempty perfect compact metric value is infinite and complete. The compact upper semicontinuous member of the resulting Michael pair is contained in the original multifunction and omits at least one point at every argument.
- For **3.5 (1516)** Corollary 4.4 gives the forward implication via two Michael pairs whose compact upper semicontinuous members are disjoint pointwise. The reverse implication is unresolved here.

## What Lean proves independently

[Chapter65.lean](Chapter65.lean) works in the namespace `TopologyII.Chapter65`. The hypotheses distinguish the part of the proof needing selection theory from the compactness argument.

1. `factor_iff` proves the equivalence of 3.1 and 3.2 for continuous maps. A point above every ordered pair is precisely the required witness on each fiber. `Fiberwise.bula` proves 3.3 from 3.2.
2. `fiberwise_of_split` applies to **any** surjection with compact fibers and a normal domain, given a splitting operation on open sections. An open section meets every fiber. Its two children must be open sections with disjoint closures contained in the parent. Proposition 5.2 of the cited paper supplies this step for the original hypotheses. In the paper's proof the disjoint compact upper semicontinuous selections give closed sections in the domain inside the parent. Normality allows the neighborhoods to be shrunk with their closures still inside disjoint open sets. This application of the paper is external.
3. Starting from the whole domain, pair each section at depth $n$ with its dyadic interval of length $2^{-n}$. A target value follows a branch, taking the left child at a shared endpoint. At every depth only finitely many pairs occur. Intersect over depths the finite unions of the products of closed sections and their closed intervals. This gives a closed relation. A point in two sections at a fixed depth must belong to the same branch up to that depth, so any two assigned values differ by at most $2^{-n}$ for all $n$. Thus the relation is single-valued. Compactness of each fiber realizes every target value by nested intersection.
4. Projection along the compact interval takes closed sets to closed sets. This proves closedness of the partial domain and continuity of the partial function by testing preimages of closed subsets of the interval. Interval-valued Tietze extension finishes the proof.
5. `factor_clopen` proves **3.1, 3.2 and 3.3 for Lindelöf bases with a clopen basis** from the topological assumptions alone. Choose two distinct points of a fiber in the parent and neighborhoods with disjoint closures inside it. Openness of the map makes this choice valid over a neighborhood of the base point. The lemma `patch` takes a countable clopen subcover and chooses the first index at each point. That index is locally constant since only finitely many earlier clopen sets must be avoided. Pull back these choices to obtain global open sections with the required closure control. No hypothesis on the dimension of the fibers is needed.
6. `point_selections` and `strict_upper_selection` prove **3.4 and the forward selection statement of 3.5 for the same Lindelöf clopen-base class**. The hypothesis on compact values weakens to containing at least two points. For a lower semicontinuous multifunction, first fix an open set meeting every value. Recursively patch smaller open balls of diameter tending to zero whose closures fit inside the preceding choices. At every stage the ball is locally constant as a function of the base point. Compactness of each value supplies a point in all its nested intersections, and the diameter bounds give continuity. Apply this argument to the Cartesian square of each value with the diagonal removed from the initial open set. Projection gives two everywhere distinct continuous point selections. Their singleton sets are disjoint compact upper semicontinuous selections.

## Remaining questions

The entries below record restrictions and gaps in this contribution. They make no claim of an exhaustive literature survey.

| Problem | Margin | Scope |
|---|---|---|
| 2.1 | 1505 | The chapter gives the simply connected equivalences in finite dimension. Passing to arbitrary compact C-spaces remains untreated. |
| 2.3 | 1507 | Integral cohomological dimension zero gives the usual zero-dimensional compacta, with the Cantor set universal. No all-dimensional construction here. |
| 2.4 | 1508 | The chapter gives the finitely dominated case. A characterization for countable locally finite complexes is missing. |
| 2.5 | 1509 | Necessity of quasi-finiteness from universality alone remains undecided here. |
| 2.6 | 1510 | No quasi-finite example outside extension types of bouquets of finite complexes is established here. |
| 2.7 | 1511 | The chapter distinguishes the finite-complex case and integral Eilenberg–Mac Lane obstructions. Neither the Polish nor compact test class is classified here. |
| 4.1 | 1517 | The required parametrized embedding for arbitrary Polish absolute retracts remains untreated. |
| 4.2 | — | If $k=0$, a light map between compacta may have higher-dimensional range. The identity on the range works whenever its dimension is at most $\dim X-k$. If $k=\dim X$, the constant map works. No proof in general. |
| 4.3 | 1518 | The least dimension for arbitrary Polish targets with the parametrized disjoint disks property remains undetermined here. |
| 4.4 | 1519 | The proposed bound uses $m$ although only $n$ occurs in the embedding condition. No equality is asserted with a silently changed parameter. |
| 4.5 | 1520 | The implication from a manifold product with the line to the indicated disjointness property remains untreated. |
| 5.1 | 1521 | All metric locally connected continua satisfy the three conditions. No characterization for arbitrary compact Hausdorff continua here. |
| 5.2 | 1522 | The consistency of metrizability for perfectly normal locally connected continua is not resolved here. |
| 5.3 | 1523 | The consistency question on two-to-one maps remains untreated. Exact multiplicity and multiplicity at most two differ even on the singleton. |
| 5.4 | 1524 | The extra hypothesis excluding all nondegenerate separable subcontinua in the cited result is stronger than excluding metric subcontinua. Its removal is unresolved here. |
| 5.5 | 1525 | Under the Suslin hypothesis, metrizability gives hereditary separability by second countability. See Banakh et al., [*The Suslinian number and other cardinal invariants of continua*](https://arxiv.org/abs/0903.0813). No unconditional answer here. |
| 5.6 | 1526 | Under that same hypothesis use metrizability and the arcwise connectedness of locally connected metric continua. The unrestricted ordered-arc case remains. |
| 5.7 | 1527 | For zero-dimensional compacta a clopen basis gives empty boundaries. The general upper bound in terms of the Suslinian number remains untreated. |
| 5.8 | 1528 | No implication from scattered to metrizable boundaries is proved here. |
| 5.9 | 1529 | Under perfect normality every open set is a countable union of closed sets, so the existing basis works. Removing perfect normality remains. |
| 5.10 | 1530 | A metric compact source has metrizable Hausdorff images. The arbitrary rim-countable source case remains. |
| 5.11 | 1531 | For a nondegenerate metric continuum the three dimensions agree and the supremum includes the whole space. The chapter also gives the arc-image case. No general formula here. |

The file prints the dependencies of its principal results. The accepted proofs use only propositional extensionality, classical choice and quotient soundness.
