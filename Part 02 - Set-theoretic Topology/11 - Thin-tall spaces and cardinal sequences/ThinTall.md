# Bounds for thin-tall spaces and cardinal sequences

Joan Bagaria, *Thin-tall spaces and cardinal sequences*, Chapter 11, pp. 115–124 (2007). The [Lean development](ThinTall.lean) proves the cardinal restrictions of Lemmas 1.1 and 1.2 and a conditional nonexistence result at height ω₃. All six numbered questions still require work in this project.

## Problem ledger

| Problem | Margin | What is established | What remains |
| --- | --- | --- | --- |
| 4.2 | 324 | `tail_bound`, `successor_bound`, `limit_bound` give necessary conditions. Already the all-countable sequence of length ω₂ is ruled out by CH but relatively consistent by Baumgartner and Shelah. | A classification accounting for the ambient model. A forcing construction in one model does not characterize all realizable sequences in an arbitrary model. |
| 4.3 | 325 | `height_bound` requires ℵ₂ ≤ 2^ℵ₁, automatic by Cantor's theorem. The chapter cites constructions in L and forcing extensions. | A ZFC construction with every level bounded by ℵ₁ or a relative consistency result against it. Controlling the first level alone is weaker. |
| 4.4 | 326 | For positive heights α below ω₃, the elementary bound on the number of ranks is automatic since the cardinality of α is at most ℵ₂. The chapter cites the height ω₂ result of Juhász, Shelah, Soukup and Szentmiklóssy. | The uniform ZFC existence question with ℵ₁ isolated points. The empty height has no first level, so the intended question concerns positive heights. |
| 4.5 | 327 | At height ω₃, requiring ℵ₂ isolated points meets the elementary lower bound 2^ℵ₂ ≥ ℵ₃. | Actual ZFC existence or an obstruction going beyond this bound. |
| 5.2 | 328 | `omega_three_obstruction` at κ = ℵ₀ excludes this space whenever the continuum is at most ℵ₂. | Consistency at height exactly ω₃ and width ω in a model with sufficiently large continuum. |
| 5.3 | 329 | `omega_three_obstruction` at κ = ℵ₁ excludes this space when 2^ℵ₁ ≤ ℵ₂. | Consistency at height exactly ω₃ and width ω₁ outside that range. |

The condition in the last two rows is necessary. It supplies neither a forcing construction nor a contradiction in ZFC.

## Formal correspondence and proofs

* `Ranks r` uses a surjection from X onto a well-ordered index type I. A tail consists of points of rank at least a. A level consists of those of rank exactly a. The defining law requires isolation in the relative topology of that tail exactly at rank a. The bottom tail is the whole space. `successor_tail` and `limit_tail` verify deletion of isolated points and intersection at limits. This encodes the derivative sequence through a supplied rank presentation. The file does not construct an ordinal-valued rank from a general predicate of scatteredness.
* `level_meets` takes the least rank in an open set intersected with a tail. Any point of this rank is isolated in the tail locally, so the rank must equal the bottom of the tail. This yields `tail_eq_closure_level`.
* `tail_bound` encodes each point of the tail by a subset of its bottom level. Use the trace of a closed neighborhood isolating the point among points of at least its rank. The closure of that trace contains the point. If two codes agree, compare the ranks and apply the isolating property at the lower rank. Consequently the tail has cardinality at most two to the size of its bottom level.
* `successor_bound` uses compact neighborhoods isolating points of the successor level among all points of at least that rank. Each neighborhood has infinitely many predecessor-level points. Two different neighborhoods have only finitely many of them in common by compactness, so injective sequences chosen there distinguish their owners. This gives κ at the successor ≤ κ at the predecessor raised to ℵ₀.
* `limit_bound` chooses a point at each specified cofinal rank below the limit. The intersection of distinct isolating compact neighborhoods is rank-bounded strictly below the limit. Two identical choices would contradict cofinality. This gives the product bound and works for any strictly cofinal family. The isolators are taken at the limit level itself, resolving the index slip in the printed proof of Lemma 1.2(2).

## Literature and verification

[Martínez and Soukup, *A consistency theorem for cardinal sequences of length less than ω₃*](https://arxiv.org/abs/2512.01418), §1, reviews Soukup's consistency result at length ω₂. Their theorem treats two possible infinite cardinal values with an ω₂-closure requirement on the countable levels. The strict length bound excludes the endpoint in Problems 5.2–5.3. Their sequence convention omits a possible final finite level. See also [Baumgartner and Shelah, *Remarks on superatomic Boolean algebras*](https://shelah.logic.at/files/95891/254.pdf) and the original chapter, §§4–5. This is a targeted status review. Pending rows make no claim of worldwide open status.

Lean 4.24.0, Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. In the configured environment `lean ThinTall.lean` passed. The eight printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
