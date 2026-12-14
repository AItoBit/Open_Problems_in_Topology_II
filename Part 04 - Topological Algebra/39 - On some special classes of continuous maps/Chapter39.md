# On some special classes of continuous maps

Maria Manuel Clementino and Dirk Hofmann, Chapter 39, pp. 367–376 (2007). The [Lean development](Chapter39.lean) gives an intrinsic partition characterization for Problem 4. A separate proof about Problem 2 and a logical issue in Question 8 appear below. No general solution of the other descent problems is claimed.

## Problem 4 (837) — a domain criterion

Given a partition of X, write a ∼ b when a and b are in the same part. The saturation of an open set U is the union of all parts meeting U. The following three conditions use only the topology and subsets of X.

* **Open saturations.** The saturation of every open set is open.
* **Local cuts.** For every x and every subset A of X there is a neighborhood V of x such that no part meets both V ∩ A and V ∖ A.
* **Local transversals.** Every point has a neighborhood meeting each part in at most one point.

**Criterion.** For all continuous maps out of X, the discrete fibrations are exactly the local homeomorphisms if and only if every partition with open saturations and local cuts has local transversals. The cut neighborhood may depend on A. The transversal must work for all A at once. The test removes both the target space and all ultrafilter quantifiers. It need not reduce to a list of familiar classes of spaces.

### Proof

Use the chapter's definition of a discrete fibration. For each x and each ultrafilter v converging to f(x) there is a unique ultrafilter u converging to x whose pushforward is v. The target space need not be Hausdorff.

1. For a filter F on X and an ultrafilter v finer than its pushforward, the sets in F together with inverse images of members of v have the finite intersection property. Extend to an ultrafilter. Its pushforward refines v and hence equals v. This is `lift_map`.
2. Existence of lifts is equivalent to openness. An open map sends every neighborhood of x to a neighborhood of f(x), so the preceding lemma applies to the neighborhood filter. Conversely, if lifts exist, every ultrafilter converging to f(x) contains the image of each neighborhood of x. Thus the image is itself a neighborhood.
3. For the partition into fibers, consider the two filters obtained by pushing forward the neighborhood filter at x restricted to A and its complement. If these filters were compatible, a common ultrafilter refinement would lift on each side by step 1. Its convergence follows from continuity of f. The two lifts disagree on A, contradicting uniqueness. Incompatibility supplies disjoint image sets and hence a local cut. Conversely, given a cut V for A and two lifts, if the first contains A, their common pushforward contains f(V ∩ A). Pulling back and intersecting with V forces A into the second lift. Symmetry gives equality. This proves `fibration_iff`.
4. A continuous open map is a local homeomorphism precisely when it is injective on some neighborhood of each point. That is exactly the transversal condition on its fibers. Local injectivity also implies the local cuts. These are `local_iff` and `local_fibration`.
5. A continuous open map has open fiber saturations by taking inverse images of its open images. Conversely every partition with open saturations gives an open continuous projection to the quotient by that partition. Apply steps 3 and 4 to this projection to obtain necessity. Applying them to the fiber partition of each discrete fibration gives sufficiency. The precise equivalence is `problem4`.

## Problem 2 (835) — a topology test by descent data

Here is a separate, nonformal criterion using auxiliary topologies. It is not a local test on X and Y. It explains what remains after eliminating the monadicity language, with no ultrafilter quantifiers.

Require f to be a universal quotient map. For every set map p from a set Z to Y, form the set W of pairs (x,z) with f(x) = p(z). Test every topology T on W for which the first projection is continuous and the replacement map

$$ (x',(x,z))\longmapsto (x',z) $$

is continuous on its domain f(x′) = f(x) inside X × (W,T). Give Z the quotient topology from the second projection. Require T to equal the topology induced on W by X × Z.

To verify this criterion, composition with f is left adjoint to pullback. The resulting monad on spaces E over X sends the structural map r to X ×_Y E over X. Its algebras are continuous maps (x,e) ↦ x·e over X satisfying r(e)·e = e and x′·(x·e) = x′·e whenever defined. On E take the relation whose class through e consists of all x·e. The unit and multiplication laws make this a partition, each class meeting each available fiber exactly once. With Z the set of classes, E is thus bijective to W by e ↦ (r(e),[e]). The algebra is exactly the replacement map in this description. Transport the topology to W. The quotient topology on Z makes p continuous since its composite with W → Z is f after the first projection.

The comparison functor sends genuine spaces over Y to these algebras with the induced pullback topology. For universal quotient f it is fully faithful. Any algebra map has the form (x,z) ↦ (x,k(z)) because it commutes with replacement. Continuity of k follows by the quotient property of W → Z, and conversely continuous k gives a continuous algebra map. The topology test now gives essential surjectivity. Conversely, monadicity gives full faithfulness, hence descent and therefore universal quotient by the equivalence recalled on p. 367. Every algebra then comes from a genuine pullback, where the base topology is recovered as the quotient by W → Z. The bijection of class sets induced by an algebra isomorphism is a homeomorphism for those quotient topologies. This proves the claimed equality of topologies. This argument is a direct reformulation by auxiliary topologies and offers no intrinsic characterization using only the two given lattices of opens.

## Question ledger

| Item | Margin | Scope |
| --- | --- | --- |
| 1 | 834 | Factorization of triquotient maps into the three stated classes pending. |
| 2 | 835 | Topology test with auxiliary sets and topologies in prose above. No Lean proof of monadicity. |
| 3 | 836 | Characterization by a map of lattices analogous to the triquotient operation pending. |
| 4 | 837 | Intrinsic partition criterion proved in Lean. |
| 5 | 838 | Higher finite and countable convergence-surjectivity classes pending. |
| 6 | 839 | Targets for which ω-surjectivity implies all ordinal levels pending. |
| 7 | 840 | Sufficiency of U-3-surjectivity pending. |
| 8 | 841 | Under the stated negative answer to Question 7, **no**. A U-3-surjective map outside the effective descent class witnesses failure of containment, even before checking pullback stability or minimality. |
| 9 | 842 | Simultaneous discrete fibrations for f and Conv(f) pending. The Conv construction uses an ultrarelational space, so the Lean criterion for topological domains does not directly apply to it. |
| 10 | 843 | General effective étale descent pending. |
| 11 | 844 | Effective descent in pretopological spaces pending. |
| 12 | 845 | Exponentiable approach spaces characterized in the cited paper. No Lean reconstruction or general map classification here. |
| 13 | 846 | Effective descent in approach spaces pending. |
| 14 | 847 | Effective descent in uniform spaces pending. |

## Selected sources and checks

* [Clementino, Hofmann and Janelidze, *Local homeomorphisms via ultrafilter convergence*](https://sweet.ua.pt/dirk/artigos/2005/etalefinal.pdf) gives the pullback-stability characterization and a counterexample for unrestricted domains.
* [Reiterman and Tholen, *Effective descent maps of topological spaces*](https://www.sciencedirect.com/science/article/pii/0166864194900337) treats topological descent via convergence.
* [Hofmann and Seal, *Exponentiable approach spaces*](https://arxiv.org/abs/1304.6862) gives the ultrafilter characterization of the objects in Question 12.

Pending refers to this development. Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` checked `lean Chapter39.lean`. All four reports list only `propext`, `Classical.choice` and `Quot.sound`.
