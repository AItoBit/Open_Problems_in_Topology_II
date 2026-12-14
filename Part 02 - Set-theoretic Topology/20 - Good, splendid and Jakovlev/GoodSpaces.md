# Good, splendid and Jakovlev

I. Juhász and W. A. R. Weiss, *Open Problems in Topology II* (2007), pp. 185–188.

[Lean source](GoodSpaces.lean) · Namespace `TopologyII.GoodSpaces`

## Problem 4 · margin number 419

The verified implication is **every splendid space carries a cofinal Kurepa family**. The family consists of all compact open subsets of its underlying set. This is the known forward direction on p. 186, also stated in [Clontz and Dow, Lemma 13](https://webpages.charlotte.edu/adow/InfiniteGames.pdf). The reverse direction for an arbitrary cofinal Kurepa family remains unproved here.

A good space is countably compact, locally countable and T₃. A splendid space is good with countable closures of countable sets. A cofinal Kurepa family in this chapter consists of countable sets, contains a superset of every countable set, and has at most countably many distinct traces on each countable set.

### Proof of the forward direction

1. A countable closed subspace of a countably compact space is compact. Given an ambient open cover, choose a member for each point and add the complement of the subspace to the chosen opens. This gives a countable open cover of the whole space. Conversely, in a locally countable space every compact subset is countable by a finite neighborhood cover. These facts identify the two definitions of splendidness in the chapter.
2. Regularity gives a closed countable neighborhood inside any prescribed neighborhood. It is compact Hausdorff, and its clopen sets form a basis by the small-cardinality theorem for completely regular spaces. Choose a clopen neighborhood inside the interior of this compact subspace. Its image in the ambient space is compact and open.
3. A finite union of these neighborhoods covers any given compact set. In a splendid space apply this to the closure of a countable set. This proves cofinality.
4. A countable compact Hausdorff space has only countably many clopen subsets. For each distinct ordered pair choose a clopen set containing the first point and omitting the second. For each point of a clopen set, compactness of the complement gives a finite intersection of these separators lying inside the clopen set. Compactness of the set itself gives a finite union of those intersections. There are only countably many such expressions.
5. For a countable set D, the closure of D is countable compact Hausdorff. The traces of all ambient compact open sets on the closure are clopen there. Restricting them to D therefore gives at most countably many possibilities.

### What can be done in the other direction?

For a **fixed good topology**, `Good.splendid_iff_family` proves that splendidness is equivalent to the Kurepa condition for its own compact open family. The hard step in the original converse is to obtain a suitable topology from an arbitrary family.

The purely combinatorial theorem `CofinalKurepa.meetClosure` proves that one can close any cofinal Kurepa family under nonempty finite intersections while preserving cofinality, countable members and countable traces. Every new trace is determined by finitely many old traces. This removes one of the conditions discussed on p. 186. It gives no well-foundedness under inclusion, which is an additional hypothesis in the sufficient construction cited there.

## Other problems

| Problem | Margin | Scope |
| --- | --- | --- |
| 1 | 415–416 | `Good.compact_open` and `Good.first_countable` establish structural restrictions. Existence at the continuum and unbounded sizes is not established. |
| 2 | 417 | No construction at the specified cofinality is verified. |
| 3 | 418 | `Good.separable_witness` extracts a closed separable, first countable, uncountable noncompact subspace from a nonsplendid good space. The existence of such a space is not proved. |
| 4 | 419 | Forward direction, fixed-topology criterion and finite-intersection reduction above. |
| 5 | 420–423 | The existence, cardinal spectrum and successor implications for Jakovlev spaces are not settled in the file. |

## Verification

Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. All 15 public theorem checks report only `propext`, `Classical.choice` and `Quot.sound`. No new axiom is declared. The countable-cover definition quantifies over countable index types in the universe of the carrier.
