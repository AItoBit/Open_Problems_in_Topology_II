import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compactness in Chapter 10

Problems 1, 6, 13 and 16 of Hrušák and Moore. Problem numbers here are local
to the introductory chapter. These are restricted cases of the questions.
-/

open Filter Topology Set

namespace TopologyII.SetTheoretic

variable {X : Type*} [TopologicalSpace X]

/-- An injective convergent sequence. This excludes eventually constant
sequences, as required in the Efimov and Rudin problems. -/
def HasNontrivialSequence (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ x : X, ∃ u : ℕ → X, Function.Injective u ∧ Tendsto u atTop (𝓝 x)

/-- Problems 1 and 6, sequentially compact case. -/
theorem nontrivial_sequence_of_seqCompact [Infinite X] [SeqCompactSpace X] :
    HasNontrivialSequence X := by
  let f := Infinite.natEmbedding X
  obtain ⟨x, φ, hφ, h⟩ := SeqCompactSpace.tendsto_subseq f
  exact ⟨x, f ∘ φ, f.injective.comp hφ.injective, h⟩

/-- Problems 1 and 6, first-countable case. Homogeneity is unnecessary. -/
theorem nontrivial_sequence_of_firstCountable [Infinite X] [CompactSpace X]
    [FirstCountableTopology X] : HasNontrivialSequence X :=
  nontrivial_sequence_of_seqCompact

/-- Every countable open cover has a finite initial segment covering the space.
Repetitions and empty members are allowed. -/
def CountablyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ n : ℕ, ∀ x, ∃ i ≤ n, x ∈ U i

theorem countablyCompact_of_seqCompact [SeqCompactSpace X] : CountablyCompact X := by
  intro U hopen hcover
  by_contra hb
  push_neg at hb
  choose x hx using hb
  obtain ⟨a, φ, hφ, h⟩ := SeqCompactSpace.tendsto_subseq x
  obtain ⟨i, hi⟩ := hcover a
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h.eventually ((hopen i).eventually_mem hi))
  exact hx (φ (max n i)) i ((le_max_right n i).trans (hφ.id_le _)) (hn _ (le_max_left n i))

/-- Problem 13, countably many factors. Extract on each enumerated coordinate.
The diagonal eventually lies beyond any prescribed cutoff in any earlier row. -/
theorem seqCompact_countable_product {ι : Type*} [Countable ι]
    (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] [∀ i, SeqCompactSpace (Y i)] :
    SeqCompactSpace (∀ i, Y i) := by
  constructor
  intro u _
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact ⟨u 0, mem_univ _, id, strictMono_id,
      tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  have hex : ∀ (i : ι) (s : ℕ → ℕ), ∃ a : Y i, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => u (s (φ n)) i) atTop (𝓝 a) :=
    fun i s => SeqCompactSpace.tendsto_subseq (fun n => u (s n) i)
  choose a φ monoφ limitφ using hex
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun n r => r ∘ φ (e n) r)
  have step (n k : ℕ) : row (n+1) k = row n (φ (e n) (row n) k) := rfl
  have mr (n : ℕ) : StrictMono (row n) := by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (monoφ _ _)
  have later (m n : ℕ) (h : m ≤ n) : ∀ k, ∃ l ≥ k, row n k = row m l := by
    induction n, h using Nat.le_induction with
    | base => exact fun k => ⟨k, le_rfl, rfl⟩
    | succ n _ ih =>
      intro k
      obtain ⟨l, hl, hr⟩ := ih (φ (e n) (row n) k)
      exact ⟨l, ((monoφ _ _).id_le k).trans hl, hr⟩
  let d : ℕ → ℕ := fun n => row n n
  have hd : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    exact mr n ((Nat.lt_succ_self n).trans_le ((monoφ (e n) (row n)).id_le _))
  have hc : ∀ i, ∃ b : Y i, Tendsto (fun n => u (d n) i) atTop (𝓝 b) := by
    intro i
    obtain ⟨m, rfl⟩ := he i
    refine ⟨a (e m) (row m), tendsto_nhds.mpr fun V ho hb => ?_⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((limitφ (e m) (row m)).eventually (ho.eventually_mem hb))
    refine eventually_atTop.mpr ⟨max (m+1) k, fun n hn => ?_⟩
    obtain ⟨l, hl, heq⟩ := later (m+1) n ((le_max_left _ _).trans hn) n
    change u (row n n) (e m) ∈ V
    rw [heq, step]
    exact hk l (le_trans ((le_max_right _ _).trans hn) hl)
  choose b hb using hc
  exact ⟨b, mem_univ _, d, hd, tendsto_pi_nhds.mpr hb⟩

theorem countablyCompact_countable_product {ι : Type*} [Countable ι]
    (Y : ι → Type*) [∀ i, TopologicalSpace (Y i)] [∀ i, SeqCompactSpace (Y i)] :
    CountablyCompact (∀ i, Y i) := by
  letI := seqCompact_countable_product Y
  exact countablyCompact_of_seqCompact

/-- Problem 16. A proposed noncompact example must fail Lindelöfness. -/
theorem compact_of_lindelof_countablyCompact [LindelofSpace X]
    (hc : CountablyCompact X) : CompactSpace X := by
  classical
  constructor
  refine isCompact_iff_finite_subcover.mpr ?_
  intro ι U ho hu
  obtain ⟨S, hs, hcov⟩ := isLindelof_univ.elim_countable_subcover U ho hu
  haveI : Countable S := hs.to_subtype
  rcases isEmpty_or_nonempty S with hempty | hne
  · refine ⟨∅, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hcov hx)
    exact isEmptyElim (⟨i, hi⟩ : S)
  obtain ⟨f, hf⟩ := exists_surjective_nat S
  have hcov' : ∀ x, ∃ i, x ∈ U (f i).val := by
    intro x
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hcov (mem_univ x))
    obtain ⟨j, hj⟩ := hf ⟨i, hi⟩
    exact ⟨j, by rw [hj]; exact hx⟩
  obtain ⟨n, hn⟩ := hc (fun i => U (f i).val) (fun _ => ho _) hcov'
  refine ⟨(Finset.range (n+1)).image (fun i => (f i).val), ?_⟩
  intro x _
  obtain ⟨i, hi, hx⟩ := hn x
  exact mem_iUnion₂.mpr ⟨_, Finset.mem_image.mpr
    ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩, hx⟩

#print axioms nontrivial_sequence_of_seqCompact
#print axioms nontrivial_sequence_of_firstCountable
#print axioms seqCompact_countable_product
#print axioms countablyCompact_countable_product
#print axioms compact_of_lindelof_countablyCompact

end TopologyII.SetTheoretic
