import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Compact

/-!
# Chapter 12 — sequential order

We use small ordinals for stages, including ω₁, and permit the underlying
topological space to live in any universe. We use Dow's convention that
a discrete space has order zero.
-/

open Set Filter Topology TopologicalSpace Order Ordinal

namespace DowSequential

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Add sequence limits at successors, take unions at nonzero limits. -/
noncomputable def stage (A : Set X) (a : Ordinal.{0}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ => Set X) a A (fun _ S => seqClosure S)
    (fun b _ f => {x | ∃ d, ∃ h : d < b, x ∈ f d h})

@[simp] theorem stage_zero (A : Set X) : stage A 0 = A := by
  simp [stage]

theorem stage_succ (A : Set X) (a : Ordinal.{0}) :
    stage A (succ a) = seqClosure (stage A a) := by
  simp [stage]

theorem stage_one (A : Set X) : stage A 1 = seqClosure A := by
  simpa only [Ordinal.succ_zero, stage_zero] using stage_succ A 0

theorem mem_stage_limit {a : Ordinal.{0}} (ha : IsSuccLimit a) {A : Set X} {x : X} :
    x ∈ stage A a ↔ ∃ d < a, x ∈ stage A d := by
  unfold stage
  rw [Ordinal.limitRecOn_limit _ _ _ _ ha]
  simp only [mem_setOf_eq, exists_prop]

theorem stage_mono (A : Set X) : Monotone (stage A) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    have : a = 0 := le_antisymm hab (Ordinal.zero_le _)
    subst a
    exact Subset.rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | h
    · exact Subset.rfl
    · rw [stage_succ]
      exact (ih (lt_succ_iff.mp h)).trans subset_seqClosure
  | limit b hb _ =>
    rcases eq_or_lt_of_le hab with rfl | h
    · exact Subset.rfl
    · exact fun _ hx => (mem_stage_limit hb).mpr ⟨a, h, hx⟩

theorem subset_stage (A : Set X) (a : Ordinal.{0}) : A ⊆ stage A a := by
  simpa only [stage_zero] using stage_mono A (Ordinal.zero_le a)

theorem stage_mono_set {A B : Set X} (h : A ⊆ B) (a : Ordinal.{0}) :
    stage A a ⊆ stage B a := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [stage_zero] using h
  | succ a ih =>
    rw [stage_succ, stage_succ]
    rintro x ⟨s, hs, ht⟩
    exact ⟨s, fun n => ih (hs n), ht⟩
  | limit a ha ih =>
    intro x hx
    obtain ⟨d, hd, hx⟩ := (mem_stage_limit ha).mp hx
    exact (mem_stage_limit ha).mpr ⟨d, hd, ih d hd hx⟩

theorem stage_minimal {A B : Set X} (h : A ⊆ B) (hc : IsSeqClosed B)
    (a : Ordinal.{0}) : stage A a ⊆ B := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [stage_zero] using h
  | succ a ih =>
    rw [stage_succ]
    rintro x ⟨s, hs, ht⟩
    exact hc (fun n => ih (hs n)) ht
  | limit a ha ih =>
    intro x hx
    obtain ⟨d, hd, hx⟩ := (mem_stage_limit ha).mp hx
    exact ih d hd hx

theorem stage_subset_closure (A : Set X) (a : Ordinal.{0}) : stage A a ⊆ closure A :=
  stage_minimal subset_closure isClosed_closure.isSeqClosed a

/-- Countable cofinality cannot reach the first uncountable ordinal. -/
theorem stage_omegaOne_seqClosed (A : Set X) : IsSeqClosed (stage A ω₁) := by
  have hlim : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
  intro s x hs ht
  choose d hd hs' using fun n => (mem_stage_limit hlim).mp (hs n)
  have hu : iSup d < ω₁ := by
    rw [← Cardinal.ord_aleph]
    apply Ordinal.iSup_sequence_lt_omega1
    intro n
    rw [Cardinal.ord_aleph]
    exact hd n
  apply (mem_stage_limit hlim).mpr
  refine ⟨succ (iSup d), hlim.succ_lt hu, ?_⟩
  rw [stage_succ]
  exact ⟨s, fun n => stage_mono A (Ordinal.le_iSup d n) (hs' n), ht⟩

theorem all_stages_subset_omegaOne (A : Set X) (a : Ordinal.{0}) :
    stage A a ⊆ stage A ω₁ :=
  stage_minimal (subset_stage _ _) (stage_omegaOne_seqClosed A) a

theorem stage_omegaOne_eq_closure [SequentialSpace X] (A : Set X) :
    stage A ω₁ = closure A :=
  (stage_subset_closure _ _).antisymm
    (closure_minimal (subset_stage _ _) (stage_omegaOne_seqClosed A).isClosed)

/-- Every membership has a countable witness at the *same* ordinal stage. -/
theorem countable_witness {A : Set X} {x : X} {a : Ordinal.{0}} (hx : x ∈ stage A a) :
    ∃ B ⊆ A, B.Countable ∧ x ∈ stage B a := by
  induction a using Ordinal.limitRecOn generalizing x with
  | zero =>
    rw [stage_zero] at hx
    exact ⟨{x}, singleton_subset_iff.mpr hx, countable_singleton _, by simp⟩
  | succ a ih =>
    rw [stage_succ] at hx
    obtain ⟨s, hs, ht⟩ := hx
    choose B hB hc hmem using fun n => ih (hs n)
    refine ⟨⋃ n, B n, iUnion_subset hB, countable_iUnion hc, ?_⟩
    rw [stage_succ]
    exact ⟨s, fun n => stage_mono_set (subset_iUnion B n) a (hmem n), ht⟩
  | limit a ha ih =>
    obtain ⟨d, hd, hx⟩ := (mem_stage_limit ha).mp hx
    obtain ⟨B, hB, hc, hmem⟩ := ih d hd hx
    exact ⟨B, hB, hc, stage_mono B hd.le hmem⟩

noncomputable def setOrder (A : Set X) : Ordinal.{0} :=
  sInf {a | IsSeqClosed (stage A a)}

noncomputable def spaceOrder (X : Type u) [TopologicalSpace X] : Ordinal.{0} :=
  sSup (range (setOrder (X := X)))

theorem setOrder_spec (A : Set X) : IsSeqClosed (stage A (setOrder A)) :=
  csInf_mem (s := {a | IsSeqClosed (stage A a)}) ⟨ω₁, stage_omegaOne_seqClosed A⟩

theorem setOrder_le_iff (A : Set X) (a : Ordinal.{0}) :
    setOrder A ≤ a ↔ IsSeqClosed (stage A a) := by
  constructor
  · intro h
    have e : stage A a = stage A (setOrder A) :=
      (stage_minimal (subset_stage _ _) (setOrder_spec A) a).antisymm (stage_mono A h)
    rw [e]
    exact setOrder_spec A
  · exact fun h => csInf_le (OrderBot.bddBelow _) (show a ∈ {b | IsSeqClosed (stage A b)} from h)

theorem setOrder_le_omegaOne (A : Set X) : setOrder A ≤ ω₁ :=
  (setOrder_le_iff _ _).mpr (stage_omegaOne_seqClosed A)

theorem spaceOrder_le_iff (X : Type u) [TopologicalSpace X] (a : Ordinal.{0}) :
    spaceOrder X ≤ a ↔ ∀ A : Set X, IsSeqClosed (stage A a) := by
  constructor
  · intro h A
    refine (setOrder_le_iff _ _).mp (le_trans ?_ h)
    apply le_csSup _ (mem_range_self A)
    exact ⟨ω₁, by rintro _ ⟨B, rfl⟩; exact setOrder_le_omegaOne B⟩
  · intro h
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨B, rfl⟩
    exact (setOrder_le_iff _ _).mpr (h B)

theorem spaceOrder_le_omegaOne (X : Type u) [TopologicalSpace X] : spaceOrder X ≤ ω₁ :=
  (spaceOrder_le_iff X _).mpr stage_omegaOne_seqClosed

theorem spaceOrder_le_iff_closure (X : Type u) [TopologicalSpace X] [SequentialSpace X]
    (a : Ordinal.{0}) :
    spaceOrder X ≤ a ↔ ∀ A : Set X, stage A a = closure A := by
  rw [spaceOrder_le_iff]
  constructor
  · intro h A
    exact (stage_subset_closure _ _).antisymm
      (closure_minimal (subset_stage _ _) (h A).isClosed)
  · intro h A
    rw [h A]
    exact isClosed_closure.isSeqClosed

/-- A sharp witness criterion valid even for non-sequential X. A strict increase
from a to its successor can be witnessed by a countable original set. -/
theorem gt_iff_countable_jump (X : Type u) [TopologicalSpace X] (a : Ordinal.{0}) :
    a < spaceOrder X ↔
      ∃ B : Set X, B.Countable ∧ ∃ x, x ∈ stage B (succ a) ∧ x ∉ stage B a := by
  rw [← not_le, spaceOrder_le_iff]
  constructor
  · intro h
    obtain ⟨A, hA⟩ := not_forall.mp h
    have hex : ∃ x, x ∈ stage A (succ a) ∧ x ∉ stage A a := by
      by_contra hn
      apply hA
      intro s x hs ht
      by_contra hx
      exact hn ⟨x, by rw [stage_succ]; exact ⟨s, hs, ht⟩, hx⟩
    obtain ⟨x, hx, hn⟩ := hex
    obtain ⟨B, hB, hc, hmem⟩ := countable_witness hx
    exact ⟨B, hc, x, hmem, fun h => hn (stage_mono_set hB a h)⟩
  · rintro ⟨B, -, x, hx, hn⟩ h
    rw [stage_succ, (h B).seqClosure_eq] at hx
    exact hn hx

theorem spaceOrder_zero_iff (X : Type u) [TopologicalSpace X] [SequentialSpace X] :
    spaceOrder X = 0 ↔ DiscreteTopology X := by
  have e : spaceOrder X = 0 ↔ spaceOrder X ≤ 0 := ⟨le_of_eq, fun h => le_antisymm h (Ordinal.zero_le _)⟩
  rw [e, spaceOrder_le_iff_closure]
  constructor
  · intro h
    apply discreteTopology_iff_forall_isOpen.mpr
    intro S
    apply isClosed_compl_iff.mp
    exact closure_eq_iff_isClosed.mp (by simpa only [stage_zero] using (h Sᶜ).symm)
  · intro ht A
    rw [stage_zero]
    exact (isClosed_discrete A).closure_eq.symm

theorem spaceOrder_le_one_iff (X : Type u) [TopologicalSpace X] [SequentialSpace X] :
    spaceOrder X ≤ 1 ↔ FrechetUrysohnSpace X := by
  rw [spaceOrder_le_iff_closure]
  constructor
  · intro h
    exact ⟨fun A => by rw [← stage_one, h A]⟩
  · intro h A
    rw [stage_one, seqClosure_eq_closure]

theorem order_one_of_infinite_compact (X : Type u) [TopologicalSpace X] [Infinite X]
    [CompactSpace X] [FirstCountableTopology X] : spaceOrder X = 1 := by
  refine le_antisymm ((spaceOrder_le_one_iff X).mpr inferInstance) ?_
  rw [← Ordinal.succ_zero, succ_le_iff]
  apply lt_of_le_of_ne (Ordinal.zero_le _)
  intro h
  haveI := (spaceOrder_zero_iff X).mp h.symm
  haveI : Finite X := finite_of_compact_of_discrete
  exact not_finite X

/-- Question 1, with Hausdorff compactness. -/
def Q1 : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : SequentialSpace Y), 2 < spaceOrder Y

theorem q1_countable_reduction :
    Q1.{u} ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : CompactSpace Y) (_ : SequentialSpace Y) (A : Set Y), A.Countable ∧
        ∃ x, x ∈ stage A (succ 2) ∧ x ∉ stage A 2 := by
  unfold Q1
  simp only [gt_iff_countable_jump]

/-- Question 6 membership, with regularity and Hausdorff separation. -/
def Realized (a : Ordinal.{0}) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : RegularSpace Y)
    (_ : SeqCompactSpace Y) (_ : SequentialSpace Y), spaceOrder Y = a

theorem q6_zero : Realized.{0} 0 :=
  ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (spaceOrder_zero_iff _).mpr inferInstance⟩

theorem q6_one : Realized.{0} 1 :=
  ⟨ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    order_one_of_infinite_compact _⟩

theorem q6_upper {a : Ordinal.{0}} (h : Realized.{u} a) : a ≤ ω₁ := by
  obtain ⟨Y, _, _, _, _, _, rfl⟩ := h
  exact spaceOrder_le_omegaOne Y

/-! ## Question 5, including the finite-layer requirement, at orders 0 and 1 -/

def IsolatedIn (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ ∃ U : Set X, IsOpen U ∧ U ∩ S = {x}

def Scattered (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, S.Nonempty → ∃ x, IsolatedIn S x

def remaining (X : Type u) [TopologicalSpace X] : ℕ → Set X
  | 0 => univ
  | n+1 => {x | x ∈ remaining X n ∧ ¬ IsolatedIn (remaining X n) x}

def level (X : Type u) [TopologicalSpace X] (n : ℕ) : Set X :=
  {x | IsolatedIn (remaining X n) x}

def AlignedWitness (a : Ordinal.{0}) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : SequentialSpace Y), spaceOrder Y = a ∧ Scattered Y ∧
        ∀ n : ℕ, (n : Ordinal.{0}) < a →
          stage (level Y 0) (succ (n : Ordinal.{0})) \ stage (level Y 0) n = level Y (n+1)

theorem isolated_in_of_open {S : Set X} {x : X} (hx : x ∈ S) (ho : IsOpen ({x} : Set X)) :
    IsolatedIn S x :=
  ⟨hx, {x}, ho, inter_eq_left.mpr (singleton_subset_iff.mpr hx)⟩

theorem q5_zero : AlignedWitness.{0} 0 := by
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    (spaceOrder_zero_iff _).mpr inferInstance, ?_, ?_⟩
  · intro S h
    obtain ⟨x, hx⟩ := h
    exact ⟨x, isolated_in_of_open hx (isOpen_discrete _)⟩
  · intro n hn
    exact False.elim (not_lt.mpr (Ordinal.zero_le _) hn)

section ConvergingSequence

/-- The order topology on the natural numbers with a last element. -/
local notation "K" => WithTop ℕ

local instance : TopologicalSpace K := Preorder.topology _
local instance : OrderTopology K := ⟨rfl⟩
local instance : Infinite K :=
  Infinite.of_injective (fun n : ℕ => (n : K)) (fun _ _ h => WithTop.coe_eq_coe.mp h)

local instance : SecondCountableTopology K := by
  haveI : Countable K := inferInstanceAs (Countable (Option ℕ))
  refine ⟨{s : Set K | ∃ a : K, s = Ioi a ∨ s = Iio a}, ?_, rfl⟩
  apply ((countable_range (Ioi : K → Set K)).union (countable_range Iio)).mono
  rintro S ⟨a, rfl | rfl⟩
  · exact Or.inl (mem_range_self _)
  · exact Or.inr (mem_range_self _)

theorem finite_point_open (n : ℕ) : IsOpen ({(n : K)} : Set K) := by
  cases n with
  | zero =>
    have e : ({((0 : ℕ) : K)} : Set K) = Iio ((1 : ℕ) : K) := by
      ext z
      induction z using WithTop.recTopCoe with
      | top => simp
      | coe k => simp
    rw [e]
    exact isOpen_Iio
  | succ n =>
    have e : ({((n+1 : ℕ) : K)} : Set K) = Ioo (n : K) ((n+2 : ℕ) : K) := by
      ext z
      induction z using WithTop.recTopCoe with
      | top =>
        constructor
        · intro h
          exact False.elim (WithTop.coe_ne_top (a := n+1) (mem_singleton_iff.mp h).symm)
        · exact fun h => False.elim ((not_lt.mpr le_top) h.2)
      | coe k =>
        change WithTop.some k = WithTop.some (n+1) ↔
          WithTop.some n < WithTop.some k ∧ WithTop.some k < WithTop.some (n+2)
        rw [WithTop.coe_eq_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe]
        omega
    rw [e]
    exact isOpen_Ioo

theorem non_top_open {x : K} (h : x ≠ ⊤) : IsOpen ({x} : Set K) := by
  induction x using WithTop.recTopCoe with
  | top => exact False.elim (h rfl)
  | coe n => exact finite_point_open n

theorem not_top_open : ¬ IsOpen ({⊤} : Set K) := by
  intro h
  haveI : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.mpr (by
    intro x
    by_cases hx : x = ⊤
    · exact hx.symm ▸ h
    · exact non_top_open hx)
  haveI : Finite K := finite_of_compact_of_discrete
  exact not_finite K

theorem level_zero : level K 0 = ({⊤} : Set K)ᶜ := by
  ext x
  constructor
  · rintro ⟨_, U, ho, he⟩ (hx : x = ⊤)
    rw [remaining, inter_univ, hx] at he
    exact not_top_open (he ▸ ho)
  · exact fun h => isolated_in_of_open (mem_univ _) (non_top_open h)

theorem level_one : level K 1 = ({⊤} : Set K) := by
  have hr : remaining K 1 = ({⊤} : Set K) := by
    change (remaining K 0 ∩ (level K 0)ᶜ) = _
    rw [remaining, level_zero, compl_compl, univ_inter]
  ext x
  change IsolatedIn (remaining K 1) x ↔ x ∈ _
  rw [hr]
  exact ⟨fun h => h.1, fun h => ⟨h, univ, isOpen_univ, by rw [univ_inter, mem_singleton_iff.mp h]⟩⟩

theorem q5_one : AlignedWitness.{0} 1 := by
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    order_one_of_infinite_compact _, ?_, ?_⟩
  · intro S hS
    by_cases h : ∃ x ∈ S, x ≠ ⊤
    · obtain ⟨x, hx, h⟩ := h
      exact ⟨x, isolated_in_of_open hx (non_top_open h)⟩
    · obtain ⟨x, hx⟩ := hS
      refine ⟨x, hx, univ, isOpen_univ, ?_⟩
      rw [univ_inter]
      have h' : ∀ z ∈ S, z = (⊤ : K) := fun z hz => by_contra fun he => h ⟨z, hz, he⟩
      exact Subset.antisymm (fun z hz => (h' z hz).trans (h' x hx).symm)
        (singleton_subset_iff.mpr hx)
  · intro n hn
    have hz : n = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hn)
    subst n
    rw [Nat.cast_zero, Ordinal.succ_zero, stage_one, seqClosure_eq_closure, stage_zero,
      level_zero, level_one, closure_compl]
    have hi : interior ({⊤} : Set K) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact not_top_open ((interior_eq_iff_isOpen).mp
        (interior_subset.antisymm (singleton_subset_iff.mpr ((mem_singleton_iff.mp
          (interior_subset hx)) ▸ hx))))
    simp [hi]

end ConvergingSequence

/-- Compact sequential T₁ spaces are sequentially compact, without any
first-countability hypothesis. This transfers witnesses from Q1 to Q6. -/
theorem seqCompact_of_compact_sequential (X : Type u) [TopologicalSpace X]
    [T1Space X] [CompactSpace X] [SequentialSpace X] : SeqCompactSpace X := by
  constructor
  intro s _
  by_contra hn
  have hc : ∀ k : ℕ, IsClosed (s '' Ici k) := by
    intro k
    apply IsSeqClosed.isClosed
    intro t p ht hp
    by_contra hpn
    choose f hf he using ht
    have hu : Tendsto f atTop atTop := by
      apply tendsto_atTop.mpr
      intro N
      have havoid : p ∈ (s '' Icc k N)ᶜ := by
        rintro ⟨j, hj, hjp⟩
        exact hpn ⟨j, hj.1, hjp⟩
      have hnb := (((finite_Icc k N).image s).isClosed.isOpen_compl).mem_nhds havoid
      filter_upwards [hp hnb] with i hi
      exact le_of_not_gt fun h => hi ⟨f i, ⟨hf i, h.le⟩, he i⟩
    obtain ⟨φ, hφ, hfφ⟩ := strictMono_subseq_of_tendsto_atTop hu
    apply hn
    refine ⟨p, mem_univ _, f ∘ φ, hfφ, ?_⟩
    exact (hp.comp hφ.tendsto_atTop).congr' (Eventually.of_forall (fun n => (he (φ n)).symm))
  obtain ⟨p, h⟩ := exists_clusterPt_of_compactSpace (map s atTop)
  have he : ∀ N : ℕ, ∃ n > N, s n = p := by
    intro N
    have hm : s '' Ici (N+1) ∈ map s atTop :=
      mem_map.mpr ((eventually_ge_atTop (N+1)).mono fun i hi => ⟨i, hi, rfl⟩)
    have hp := (clusterPt_iff_forall_mem_closure.mp h) _ hm
    rw [(hc _).closure_eq] at hp
    obtain ⟨i, hi, hi'⟩ := hp
    exact ⟨i, hi, hi'⟩
  obtain ⟨φ, hφ, heφ⟩ := Nat.exists_strictMono_subsequence he
  exact hn ⟨p, mem_univ _, φ, hφ, tendsto_const_nhds.congr'
    (Eventually.of_forall (fun n => (heφ n).symm))⟩

theorem q1_implies_q6_above_two (h : Q1.{u}) :
    ∃ a : Ordinal.{0}, 2 < a ∧ Realized.{u} a := by
  obtain ⟨Y, _, _, _, _, hY⟩ := h
  exact ⟨spaceOrder Y, hY, Y, inferInstance, inferInstance, inferInstance,
    seqCompact_of_compact_sequential Y, inferInstance, rfl⟩

theorem sequential_closed_subspace [SequentialSpace X] {C : Set X} (hc : IsClosed C) :
    SequentialSpace C := by
  constructor
  intro B hB
  have h : IsSeqClosed (Subtype.val '' B : Set X) := by
    intro s x hs ht
    choose t htB he using hs
    have hx : x ∈ C := hc.isSeqClosed (fun n => (he n) ▸ (t n).property) ht
    have ht' : Tendsto t atTop (𝓝 (⟨x, hx⟩ : C)) :=
      tendsto_subtype_rng.mpr (ht.congr' (Eventually.of_forall fun i => (he i).symm))
    exact ⟨_, hB htB ht', rfl⟩
  have h' := h.isClosed.preimage (continuous_subtype_val (p := fun x => x ∈ C))
  rwa [preimage_image_eq _ Subtype.val_injective] at h'

theorem stage_map {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)
    {A : Set X} {B : Set Y} (h : MapsTo f A B) (a : Ordinal.{0}) :
    MapsTo f (stage A a) (stage B a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [stage_zero] using h
  | succ a ih =>
    rw [stage_succ, stage_succ]
    rintro x ⟨s, hs, ht⟩
    exact ⟨f ∘ s, fun n => ih (hs n), (hf.tendsto x).comp ht⟩
  | limit a ha ih =>
    intro x hx
    obtain ⟨d, hd, hx⟩ := (mem_stage_limit ha).mp hx
    exact (mem_stage_limit ha).mpr ⟨d, hd, ih d hd hx⟩

/-- For each proposed bound, it suffices to test countable dense subsets
of compact Hausdorff sequential spaces. No forcing axiom is used. -/
theorem compact_reduction (a : Ordinal.{0}) :
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : SequentialSpace Y), a < spaceOrder Y) ↔
    (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : SequentialSpace Y) (D : Set Y), D.Countable ∧ Dense D ∧ stage D a ≠ Set.univ) := by
  constructor
  · rintro ⟨Y, _, _, _, _, hY⟩
    obtain ⟨A, hA, x, hx, hn⟩ := (gt_iff_countable_jump Y a).mp hY
    let C : Set Y := closure A
    let D : Set C := Subtype.val ⁻¹' A
    have hc : IsClosed C := isClosed_closure
    refine ⟨C, inferInstance, inferInstance, isCompact_iff_compactSpace.mp hc.isCompact,
      sequential_closed_subspace hc, D, hA.preimage Subtype.val_injective, ?_, ?_⟩
    · have he : Subtype.val '' D = A := image_preimage_eq_of_subset
        (fun y hy => ⟨⟨y, subset_closure hy⟩, rfl⟩)
      intro z
      rw [closure_subtype, he]
      exact z.property
    · intro he
      let z : C := ⟨x, stage_subset_closure _ _ hx⟩
      have hz : z ∈ stage D a := he.symm ▸ mem_univ z
      exact hn (stage_map continuous_subtype_val (show MapsTo Subtype.val D A from
        fun _ h => h) a hz)
  · rintro ⟨Y, t, hs, hc, hq, D, -, hd, hn⟩
    refine ⟨Y, t, hs, hc, hq, lt_of_not_ge ?_⟩
    intro h
    exact hn (((spaceOrder_le_iff_closure Y a).mp h D).trans hd.closure_eq)

theorem q1_dense_reduction :
    Q1.{u} ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y)
      (_ : CompactSpace Y) (_ : SequentialSpace Y) (D : Set Y),
        D.Countable ∧ Dense D ∧ stage D 2 ≠ Set.univ :=
  compact_reduction 2

end DowSequential
