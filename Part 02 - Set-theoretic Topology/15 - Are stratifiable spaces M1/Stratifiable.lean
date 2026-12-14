import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith

/-!
# Closure-preserving families and the compact-open topology

Partial results for Gruenhage, Chapter 15, Problems 1, 5 and 6.
-/
noncomputable section
namespace TopologyII.Stratifiable
open Set TopologicalSpace Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Every union of closures from the family is closed. -/
def CP (B : Set (Set X)) : Prop :=
  ∀ C ⊆ closure '' B, IsClosed (⋃₀ C)

/-- Agreement with the closure identity on page 143. -/
theorem cp_iff (B : Set (Set X)) :
    CP B ↔ ∀ C ⊆ B, closure (⋃₀ C) = ⋃₀ (closure '' C) := by
  constructor
  · intro h C hC
    apply Subset.antisymm
    · refine closure_minimal ?_ (h _ (image_mono hC))
      rintro x ⟨S, hS, hx⟩
      exact ⟨closure S, mem_image_of_mem closure hS, subset_closure hx⟩
    · rintro x ⟨_, ⟨S, hS, rfl⟩, hx⟩
      exact closure_mono (subset_sUnion_of_mem hS) hx
  · intro h C hC
    let D := {S ∈ B | closure S ∈ C}
    have hd : closure '' D = C := by
      apply Subset.antisymm
      · rintro _ ⟨S, hS, rfl⟩
        exact hS.2
      · intro S hS
        obtain ⟨T, hT, rfl⟩ := hC hS
        exact ⟨T, ⟨hT,hS⟩,rfl⟩
    rw [← hd, ← h D (fun _ hx => hx.1)]
    exact isClosed_closure

def BaseAtEveryPoint (B : ℕ → Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ n, ∃ V ∈ B n, x ∈ V ∧ V ⊆ U

def QuasiBase (B : ℕ → Set (Set X)) : Prop :=
  ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ n, ∃ V ∈ B n, x ∈ interior V ∧ V ⊆ U

def MOne (X : Type*) [TopologicalSpace X] : Prop :=
  T3Space X ∧ ∃ B : ℕ → Set (Set X),
    (∀ n, CP (B n)) ∧ (∀ n, ∀ V ∈ B n, IsOpen V) ∧ BaseAtEveryPoint B

def MTwo (X : Type*) [TopologicalSpace X] : Prop :=
  T3Space X ∧ ∃ B : ℕ → Set (Set X),
    (∀ n, CP (B n)) ∧ (∀ n, ∀ V ∈ B n, IsClosed V) ∧ QuasiBase B

def MThree (X : Type*) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∃ G : Set X → ℕ → Set X,
    (∀ H, IsClosed H → ∀ n, IsOpen (G H n)) ∧
    (∀ H, IsClosed H → Antitone (G H)) ∧
    (∀ H, IsClosed H → (⋂ n, G H n) = H ∧ (⋂ n, closure (G H n)) = H) ∧
    (∀ H K, IsClosed H → IsClosed K → H ⊆ K → ∀ n, G H n ⊆ G K n)

/-- An exact form of the regular-closed quasi-base criterion. -/
theorem mOne_iff_regular_closed : MOne X ↔
    T3Space X ∧ ∃ B : ℕ → Set (Set X),
      (∀ n, CP (B n)) ∧ (∀ n, ∀ V ∈ B n, closure (interior V) = V) ∧ QuasiBase B := by
  constructor
  · rintro ⟨hX, B, cp, op, base⟩
    letI := hX
    refine ⟨hX, fun n => closure '' B n, ?_, ?_, ?_⟩
    · intro n C hc
      apply cp n C
      intro S hS
      obtain ⟨_, ⟨V,hV,rfl⟩,rfl⟩ := hc hS
      rw [closure_closure]
      exact mem_image_of_mem closure hV
    · rintro n _ ⟨V,hV,rfl⟩
      exact Subset.antisymm (closure_minimal interior_subset isClosed_closure)
        (closure_mono (interior_maximal subset_closure (op n V hV)))
    · intro U hU x hx
      obtain ⟨K,hxK,hK,hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
      obtain ⟨n,V,hV,hxV,hVK⟩ :=
        base _ isOpen_interior x (mem_interior_iff_mem_nhds.mpr hxK)
      exact ⟨n, closure V, mem_image_of_mem closure hV,
        interior_maximal subset_closure (op n V hV) hxV,
        (closure_minimal (hVK.trans interior_subset) hK).trans hKU⟩
  · rintro ⟨hX,B,cp,reg,qb⟩
    refine ⟨hX, fun n => interior '' B n, ?_, ?_, ?_⟩
    · intro n C hc
      apply cp n C
      intro S hS
      obtain ⟨_, ⟨V,hV,rfl⟩,rfl⟩ := hc hS
      exact ⟨V,hV,by rw [reg n V hV, ← reg n V hV, closure_closure]⟩
    · rintro n _ ⟨V,_,rfl⟩
      exact isOpen_interior
    · intro U hU x hx
      obtain ⟨n,V,hV,hxV,hVU⟩ := qb _ hU x hx
      exact ⟨n,interior V,mem_image_of_mem interior hV,hxV,interior_subset.trans hVU⟩

theorem mOne_to_mTwo (h : MOne X) : MTwo X := by
  obtain ⟨hX,B,cp,reg,qb⟩ := mOne_iff_regular_closed.mp h
  exact ⟨hX,B,cp,fun n V hV => by rw [← reg n V hV]; exact isClosed_closure, qb⟩

/-- Construct the stratification from the closed quasi-base. -/
theorem mTwo_to_mThree (h : MTwo X) : MThree X := by
  obtain ⟨hX,B,cp,cl,qb⟩ := h
  letI := hX
  let F (H : Set X) (k : ℕ) := ⋃₀ {V ∈ B k | V ⊆ Hᶜ}
  let G (H : Set X) (n : ℕ) := (⋃ k ∈ Finset.range (n+1), F H k)ᶜ
  have inside (H : Set X) (n : ℕ) : H ⊆ G H n := by
    intro x hx hh
    obtain ⟨k, hk⟩ := mem_iUnion.mp hh
    obtain ⟨_,V,hV,hxV⟩ := mem_iUnion.mp hk
    exact hV.2 hxV hx
  refine ⟨inferInstance,G,?_,?_,?_,?_⟩
  · intro H _ n
    refine isOpen_compl_iff.mpr (isClosed_biUnion_finset (fun k _ => cp k _ ?_))
    intro V hV
    exact ⟨V,hV.1,(cl k V hV.1).closure_eq⟩
  · intro H _ n m hnm
    apply compl_subset_compl.mpr
    exact iUnion₂_mono' fun k hk =>
      ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), Subset.rfl⟩
  · intro H hH
    have hu : (⋂ n, closure (G H n)) ⊆ H := by
      intro x hx
      by_contra hn
      obtain ⟨k,V,hV,hxV,hVH⟩ := qb _ hH.isOpen_compl x hn
      obtain ⟨y,hyV,hyG⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx k) V
        (mem_interior_iff_mem_nhds.mp hxV)
      exact hyG (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self _),
        V, ⟨hV,hVH⟩, hyV⟩)
    have hl := subset_iInter (inside H)
    have hm : (⋂ n, G H n) ⊆ ⋂ n, closure (G H n) := iInter_mono fun _ => subset_closure
    exact ⟨Subset.antisymm (hm.trans hu) hl, Subset.antisymm hu (hl.trans hm)⟩
  · intro H K _ _ hHK n
    apply compl_subset_compl.mpr
    exact iUnion₂_mono fun k _ => sUnion_mono (fun _ hV =>
      ⟨hV.1,hV.2.trans (compl_subset_compl.mpr hHK)⟩)

/-- The unresolved direction in Problem 1. -/
def problem1 (X : Type*) [TopologicalSpace X] := MThree X → MOne X

def WAP (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ¬ IsClosed A → ∃ B ⊆ A, ∃ p, closure B \ A = {p}

theorem sequential_wap [T2Space X] [SequentialSpace X] : WAP X := by
  intro A hA
  have h : ¬ IsSeqClosed A := mt isSeqClosed_iff_isClosed.mp hA
  unfold IsSeqClosed at h
  push_neg at h
  obtain ⟨s,p,hS,ht,hp⟩ := h
  refine ⟨range s, range_subset_iff.mpr hS, p, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hn⟩
    have hc := closure_minimal (subset_insert p (range s)) ht.isCompact_insert_range.isClosed hy
    rcases hc with h | h
    · exact h
    · exact (hn (range_subset_iff.mpr hS h)).elim
  · exact singleton_subset_iff.mpr ⟨mem_closure_of_tendsto ht
      (Eventually.of_forall mem_range_self), hp⟩

/-! ## Tamano’s increasing closed cover on the Baire space model of the irrationals -/

abbrev Baire := ℕ → ℕ
abbrev CK := C(Baire, ℝ)

def prefixZeros (n : ℕ) : Set Baire := {x | ∀ k < n, x k = 0}

/-- Oscillation from the basepoint is at most one. -/
def layer (n : ℕ) : Set CK :=
  {f | ∀ x ∈ prefixZeros n, |f x - f 0| ≤ 1}

theorem layer_closed (n : ℕ) : IsClosed (layer n) := by
  have he : layer n = ⋂ x ∈ prefixZeros n, {f : CK | |f x - f 0| ≤ 1} := by
    ext f
    simp [layer]
  rw [he]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
  have h (x : Baire) : Continuous (fun f : CK => f x) := continuous_eval_const x
  exact isClosed_le ((h x).sub (h 0)).abs continuous_const

theorem layer_monotone : Monotone layer := by
  intro n m hnm f hf x hx
  exact hf x fun k hk => hx k (hk.trans_le hnm)

theorem layer_covers : (⋃ n, layer n) = univ := by
  apply eq_univ_of_forall
  intro f
  by_contra hn
  simp only [mem_iUnion, layer, mem_setOf_eq] at hn
  push_neg at hn
  choose x hx hv using hn
  have ht : Tendsto x atTop (𝓝 (0 : Baire)) := by
    refine tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (hx n k hn).symm
  have h := Metric.tendsto_nhds.mp ((map_continuous f).tendsto (0 : Baire) |>.comp ht) 1 one_pos
  obtain ⟨n,hn⟩ := h.exists
  rw [Real.dist_eq, Function.comp_apply] at hn
  exact (not_lt.mpr (hv n).le) hn

/-- A perturbation supported on the clopen slab where coordinate n is i+1. -/
def perturb (f : CK) (n i : ℕ) : CK where
  toFun x := if x n = i+1 then f 0 + 2 else f x
  continuous_toFun := by
    have hc : IsClopen {x : Baire | x n = i+1} :=
      (isClopen_discrete ({i+1} : Set ℕ)).preimage (continuous_apply n)
    exact continuous_if (by simp [hc.frontier_eq]) continuousOn_const (map_continuous f).continuousOn

theorem perturb_out (f : CK) (n i : ℕ) : perturb f n i ∉ layer n := by
  let x : Baire := fun k => if k = n then i+1 else 0
  have hx : x ∈ prefixZeros n := fun k hk => if_neg hk.ne
  intro h
  have hi := h x hx
  change |(if x n = i+1 then f 0 + 2 else f x) -
          (if (0 : Baire) n = i+1 then f 0 + 2 else f 0)| ≤ 1 at hi
  simp only [x, if_true, Pi.zero_apply, Nat.zero_ne_add_one, if_false] at hi
  linarith [(abs_le.mp hi).2]

theorem perturb_tendsto (f : CK) (n : ℕ) : Tendsto (perturb f n) atTop (𝓝 f) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.mpr fun K hK U _ hU => ?_
  obtain ⟨m, hm⟩ := (hK.image (continuous_apply n)).bddAbove
  filter_upwards [eventually_ge_atTop m] with i hi
  intro x hx
  have hl : x n ≤ m := hm ⟨x,hx,rfl⟩
  change (if x n = i+1 then f 0 + 2 else f x) ∈ U
  rw [if_neg (show x n ≠ i+1 by omega)]
  exact hU hx

/-- The non-stratification hypotheses used by Tamano, Theorem 1 and Lemma 1.
The general implication from these hypotheses plus stratifiability to M1
is a separate result and is not assumed here. -/
theorem problem5_cover :
    ∃ F : ℕ → Set CK, Monotone F ∧ (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) = univ ∧
      ∀ n, ∀ f ∈ F n, ∃ seq : ℕ → CK, (∀ i, seq i ∉ F n) ∧ Tendsto seq atTop (𝓝 f) :=
  ⟨layer, layer_monotone, layer_closed, layer_covers, fun n f _ =>
    ⟨perturb f n, perturb_out f n, perturb_tendsto f n⟩⟩

/-- Problem 5 in the Baire space model. -/
def problem5 : Prop := MOne CK

/-- Question 6 restricted to sequential compact-open function spaces. -/
theorem problem6_sequential (Y : Type*) [TopologicalSpace Y] [SequentialSpace C(Y, ℝ)] :
    WAP C(Y, ℝ) := sequential_wap

/-! ## Preservation on subspaces -/

def MZero (X : Type*) [TopologicalSpace X] : Prop :=
  T3Space X ∧ ∃ B : ℕ → Set (Set X),
    (∀ n, CP (B n)) ∧ (∀ n, ∀ V ∈ B n, IsClopen V) ∧ BaseAtEveryPoint B

variable {Y : Type*} [TopologicalSpace Y]

theorem cp_pullback {B : Set (Set X)} (hB : CP B) {f : Y → X} (hf : Continuous f)
    (commute : ∀ V ∈ B, f ⁻¹' closure V = closure (f ⁻¹' V)) :
    CP ((fun V => f ⁻¹' V) '' B) := by
  intro C hC
  let D := {V ∈ closure '' B | f ⁻¹' V ∈ C}
  have eq : ⋃₀ C = f ⁻¹' (⋃₀ D) := by
    ext y
    constructor
    · rintro ⟨S,hS,hy⟩
      obtain ⟨_,⟨V,hV,rfl⟩,rfl⟩ := hC hS
      exact ⟨closure V, ⟨mem_image_of_mem closure hV, (commute V hV).symm ▸ hS⟩,
        (show y ∈ f ⁻¹' closure V by rwa [commute V hV])⟩
    · rintro ⟨S,hS,hy⟩
      exact ⟨f ⁻¹' S,hS.2,hy⟩
  rw [eq]
  exact (hB D (fun _ hx => hx.1)).preimage hf

theorem base_pullback {B : ℕ → Set (Set X)} (hB : BaseAtEveryPoint B)
    {f : Y → X} (hf : Topology.IsInducing f) :
    BaseAtEveryPoint (fun n => (fun V => f ⁻¹' V) '' B n) := by
  intro U hU y hy
  obtain ⟨V,hV,rfl⟩ := hf.isOpen_iff.mp hU
  obtain ⟨n,S,hS,hxS,hSV⟩ := hB _ hV (f y) hy
  exact ⟨n,_,mem_image_of_mem _ hS,hxS,preimage_mono hSV⟩

theorem mOne_open_subspace (h : MOne X) {S : Set X} (hs : IsOpen S) : MOne S := by
  obtain ⟨hX,B,cp,op,base⟩ := h
  letI := hX
  refine ⟨inferInstance,_,?_,?_,base_pullback base Topology.IsInducing.subtypeVal⟩
  · intro n
    exact cp_pullback (cp n) continuous_subtype_val (fun V _ =>
      hs.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val V)
  · rintro n _ ⟨V,hV,rfl⟩
    exact (op n V hV).preimage continuous_subtype_val

theorem mZero_subspace (h : MZero X) (S : Set X) : MZero S := by
  obtain ⟨hX,B,cp,op,base⟩ := h
  letI := hX
  refine ⟨inferInstance,_,?_,?_,base_pullback base Topology.IsInducing.subtypeVal⟩
  · intro n
    refine cp_pullback (cp n) continuous_subtype_val (fun V hV => ?_)
    rw [(op n V hV).isClosed.closure_eq, ((op n V hV).isClosed.preimage
      continuous_subtype_val).closure_eq]
  · rintro n _ ⟨V,hV,rfl⟩
    exact (op n V hV).preimage continuous_subtype_val

theorem mTwo_subspace (h : MTwo X) (S : Set X) : MTwo S := by
  obtain ⟨hX,B,cp,cl,qb⟩ := h
  letI := hX
  refine ⟨inferInstance,fun n => (fun V => (Subtype.val : S → X) ⁻¹' V) '' B n,?_,?_,?_⟩
  · intro n
    refine cp_pullback (cp n) continuous_subtype_val (fun V hV => ?_)
    rw [(cl n V hV).closure_eq, ((cl n V hV).preimage continuous_subtype_val).closure_eq]
  · rintro n _ ⟨V,hV,rfl⟩
    exact (cl n V hV).preimage continuous_subtype_val
  · intro U hU y hy
    obtain ⟨V,hV,rfl⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
    obtain ⟨n,T,hT,hxT,hTV⟩ := qb _ hV y.val hy
    exact ⟨n,_,mem_image_of_mem _ hT, interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_subtype_val) hxT, preimage_mono hTV⟩

/-- Weak approximation by points for a standard class of function spaces. -/
theorem problem6_locally_compact (Z : Type*) [TopologicalSpace Z]
    [WeaklyLocallyCompactSpace Z] [SigmaCompactSpace Z] : WAP C(Z, ℝ) :=
  sequential_wap

end TopologyII.Stratifiable

#print axioms TopologyII.Stratifiable.cp_iff
#print axioms TopologyII.Stratifiable.mOne_iff_regular_closed
#print axioms TopologyII.Stratifiable.mOne_to_mTwo
#print axioms TopologyII.Stratifiable.mTwo_to_mThree
#print axioms TopologyII.Stratifiable.problem5_cover
#print axioms TopologyII.Stratifiable.problem6_sequential
#print axioms TopologyII.Stratifiable.mOne_open_subspace
#print axioms TopologyII.Stratifiable.mZero_subspace
#print axioms TopologyII.Stratifiable.mTwo_subspace
#print axioms TopologyII.Stratifiable.problem6_locally_compact
