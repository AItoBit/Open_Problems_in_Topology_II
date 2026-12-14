# Function space topologies

D. N. Georgiou, S. D. Iliadis and F. Mynard, *Open Problems in Topology II* (2007), pp. 15–22. The numbers in the second column are the book’s margin numbers.

[Lean source](FunctionSpaces.lean) · Namespace `TopologyII.FunctionSpaces`

## Results by problem

| Problem | Margin | Result and limit |
| --- | --- | --- |
| 1 | 53 | **Lean proof.** A finite test using just open sets and inclusions determines the greatest splitting topology. |
| 2 | 54–55 | The compact neighborhood condition below reduces both questions to compact-open results. General regularity and Tychonoffness remain unchecked. |
| 3 | 56 | **Lean criterion.** In `equivalent_iff`, take one class to be the singleton in question. |
| 4 | 57 | **Lean criterion.** In the same theorem take the other class to be all test spaces in the chosen universe. |
| 5 | 58 | **Lean reduction.** Test membership of an explicit intersection of final topologies. No structural list of qualifying classes is claimed. |
| 6 | 59 | **Lean criterion.** Add a non-refinement test using the families with discontinuous evaluation. |
| 7 | 60–61 | Dolecki and Mynard, Theorem 2.9 in the manuscript linked below, states the completely regular case. Neither general separation assertion is verified here. |
| 8 | 62–63 | **Lean classification.** Exactly the targets containing a Sierpiński subspace detect consonance. The converse uses an explicit dissonant space. |
| 9 | 64–67 | A retract argument below refutes the locally finite, Alexandroff and Sierpiński-containing versions. The finite case and the full classification are unverified. |
| 10 | 68 | No universal target constructed or ruled out. |
| 11 | 69 | No ZFC construction or impossibility proof supplied. Consistency examples would not suffice. |
| 12 | 70 | **Lean proof.** A basis of compact neighborhoods suffices for all three properties, even for arbitrary targets. |
| 13 | 71–73 | No non-locally-compact example or stronger example established. |
| 14 | 74 | **Lean classification for all sources.** A target works uniformly exactly when it contains a Sierpiński subspace. |
| 15 | 75 | No completely regular counterexample or impossibility proof supplied. |
| 16 | 76–78 | **Lean results.** Part 1 follows from the target condition in 8. For parts 2 and 3, compact neighborhoods suffice independently of the premise. No general classification is asserted. |
| 17 | 79–81 | No characterization by maps from regular locally compact spaces established. |

These entries describe the evidence in this directory. They do not assert that every unverified problem remains open in the literature.

## A finite criterion for Problem 1

Write $[V,U]=\{g\in C(Y,Z):g(V)\subseteq U\}$. A set $W$ is open in the greatest splitting topology precisely when the following condition holds at each $f\in W$.

Take **any** family $R$ of pairs of open sets $(V,U)$ with $f(V)\subseteq U$. Require that for every $y$ and every open neighborhood $U$ of $f(y)$, some $(V,U)\in R$ satisfies $y\in V$. Then finitely many of the boxes $[V,U]$ with $(V,U)\in R$ have intersection contained in $W$.

For necessity, give the carrier of continuous functions a test topology. Isolate every point except $f$ and use finite intersections of these boxes as a neighborhood base at $f$. Evaluation is continuous by the defining coverage condition at $f$ and by continuity of each section at the other points. Splitting applied to the identity family gives the finite intersection.

For sufficiency, take a jointly continuous family $h$ and a point $x$ with $h(x)\in W$. Use all the pairs whose boxes have inverse image under $h$ containing a neighborhood of $x$. Open rectangles witness coverage. Finitely many such neighborhoods suffice to place $x$ in the interior of the inverse image of $W$.

The formal proof checks the equivalence with transposition of continuous product maps. Necessity uses only the universe of the carrier $C(Y,Z)$. Sufficiency holds in every test universe.

## Relative tests for Problems 3–6

Each family $h:X\to C(Y,Z)$ defines its final topology, whose open sets are those with open inverse image. For a test class $A$, form two collections of these final topologies according to whether evaluation of the family on $X\times Y$ is continuous (good) or discontinuous (bad). Let $P_A$ be the intersection of the good topologies.

Two classes are equivalent precisely when their intersections agree and each bad topology for either class is refined by a bad topology for the other. Indeed, splitting means containment in the intersection. Admissibility fails exactly when a bad topology refines the candidate. Taking the candidate to be the bad topology itself proves necessity of the mutual refinement test. These criteria still quantify over families on the test spaces.

The greatest splitting topology for $A$ is $P_A$. Problem 5 thus reduces to checking membership of this explicit space in $A$. For Problem 6 require in addition that no bad topology refines $P_A$. Mathlib reverses inclusion of open sets in the order on topologies, so intersection is written `sSup`.

## Which targets detect consonance?

Theorems `problem8_iff` and `problem14_uniform_iff` show that the following are equivalent. The source spaces need not satisfy any separation axiom.

1. $Z$ contains a copy of the Sierpiński space.
2. Every $Z$-consonant space is consonant.
3. Every $Z$-harmonic space is consonant.

**Forward construction.** Suppose $a,b\in Z$ have an open set $D$ containing $a$ and missing $b$, and every open set containing $b$ contains $a$. To express any open $U\subseteq W$, send points of $U$ to $a$ and all others to $b$. This map is continuous and pulls $D$ back to $U$. Postcomposition is continuous for the compact-open topology. Every Isbell subbasic set for target $W$ therefore comes from one for target $Z$. This proves `consonance_transfer`, with no local finiteness assumption.

**A dissonant source.** The proof of `column_dissonant` works on $I\times I$ for every infinite set $I$, for example $I=\mathbb N$. Declare a nonempty set open when it is cofinite in all but finitely many columns $\{i\}\times I$. This defines a topology since finite intersections preserve cofiniteness within each column outside the union of the finite exceptional sets.

Let $H$ consist of the open sets meeting every column. If a union of open sets belongs to $H$, one nonempty member meets all but finitely many columns. Choose one more member for each missed column. This proves Scott openness.

Every compact $K$ misses some column. Otherwise choose $(i,f(i))\in K$ for every $i$. For each $i$, take the complement of the graph of $f$ and add back column $i$. These open sets cover the space, but only the $i$th set covers $(i,f(i))$, precluding a finite subcover of $K$.

The Isbell test for $H$ and the open singleton of the Sierpiński space contains the constant true map. If it were compact-open, a finite union of compact tests would give a compact $K$ such that every open superset of $K$ belongs to $H$. Removing a column missed by $K$ gives an open superset contradicting this conclusion.

**Converse for Problems 8 and 14.** Adjoin a point $p$ to the dissonant space $Y$ just constructed. The nonempty opens are precisely $V\cup\{p\}$ for open $V\subseteq Y$. For a target without a Sierpiński pair, each open target set has either empty or full inverse image under every continuous map from the enlarged space. Otherwise the image of $p$ and the image of a point outside the inverse image would witness a Sierpiński pair.

Thus the inverse image of an open set $U$ under evaluation is $[\{p\},U]\times (Y\cup\{p\})$. Evaluation is continuous for the compact-open topology. By the splitting property this gives equality of all three topologies (`harmonic_of_generic`).

The enlarged space remains dissonant. Extend Sierpiński-valued maps by sending $p$ to the open point. This operation is compact-open continuous because $Y$ is closed, and intersection with $Y$ preserves compactness. Every Scott-open family on $Y$ lifts by inverse image along the inclusion. Consequently equality of the two topologies for Sierpiński maps on the enlarged space would imply the same equality on $Y$.

This proves both uniform classifications in Lean. In particular every locally finite target containing a Sierpiński subspace detects consonance. The Alexandroff condition alone fails even for a one-point target (`problem8_subsingleton`). The result for Problem 14 classifies targets that work for every source. Individual pairs can also satisfy the implication for other reasons.

## Additional consequences

For Problem 9 take the topological sum of the discrete natural numbers and the Sierpiński space. This target is locally finite, is Alexandroff, and contains both summands as retracts. Concordance for a target passes to a retract. Indeed, postcomposition by any continuous map is continuous for the Isbell topology by inverse images of subbasic sets, and for the greatest splitting topology by postcomposing jointly continuous families. Pull any greatest-splitting open back along the retraction, apply the assumed equality, then pull back along the section. Chapter 3, p. 19, item 2, cites Escardó, Lawson and Simpson for failure of natural-number concordance of the countable power of the natural numbers. The sum therefore gives a negative example for those three target classes. This paragraph is a paper argument using an external result, outside the Lean development.

For Problem 12 the hypothesis is that inside every open neighborhood of any point there is a compact subset containing a neighborhood of that point. This gives continuous evaluation for the compact-open topology. The checked inclusions from compact-open through Isbell to greatest splitting then become equalities. This hypothesis implies all three requested properties for real targets.

## Verification and further reference

The source compiles with Lean 4.24.0 and Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In an environment with these dependencies, run `lake env lean FunctionSpaces.lean` from this folder. The 26 public theorem checks report only `propext`, `Classical.choice`, and `Quot.sound`. No new axiom is declared.

S. Dolecki and F. Mynard, [When is the Isbell topology a group topology?](https://dolecki.perso.math.cnrs.fr/Isbellgroup0522.pdf), Proposition 2.4 and Theorem 2.9. The former treats completely regular sources with real targets, a different quantifier restriction from Problem 8 above.
