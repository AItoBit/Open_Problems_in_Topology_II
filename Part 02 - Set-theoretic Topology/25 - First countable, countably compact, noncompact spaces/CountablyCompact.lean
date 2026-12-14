import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# First countable, countably compact, noncompact spaces, Chapter 25

The file checks reductions in Problems 1, 2 and 9 and the CH case of Problem 8.
A countable cover is presented as a sequence, with repetitions allowed.
-/

open Set TopologicalSpace Topology Filter
open scoped Topology Cardinal

namespace TopologyII.Nyikos

universe u v
variable {X : Type u} [TopologicalSpace X]

def CountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ x, ∃ n, x ∈ U n) →
    ∃ N : ℕ, ∀ x, ∃ n ≤ N, x ∈ U n

def OmegaBounded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, D.Countable → IsCompact (closure D)

def StronglyOmegaBounded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsSigmaCompact A → IsCompact (closure A)

theorem CountablyCompact.closed (h : CountablyCompact X) {A : Set X} (cl : IsClosed A) :
    CountablyCompact A := by
  intro U op cov
  choose V hV eq using fun n => isOpen_induced_iff.mp (op n)
  have c : ∀ x : X, ∃ n, x ∈ V n ∪ Aᶜ := by
    intro x
    by_cases hx : x ∈ A
    · obtain ⟨n,hn⟩ := cov ⟨x,hx⟩
      rw [← eq n] at hn
      exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr hx⟩
  obtain ⟨N,hN⟩ := h _ (fun n => (hV n).union cl.isOpen_compl) c
  refine ⟨N,fun x => ?_⟩
  obtain ⟨n,hn,meet⟩ := hN x.val
  exact ⟨n,hn,by rw [← eq]; exact meet.resolve_right (fun hc => hc x.property)⟩

theorem OmegaBounded.countablyCompact (h : OmegaBounded X) : CountablyCompact X := by
  intro U op cover
  by_contra hn
  push_neg at hn
  choose x miss using hn
  obtain ⟨F,sub⟩ := (h _ (countable_range x)).elim_finite_subcover U op
    (fun z _ => mem_iUnion.mpr (cover z))
  obtain ⟨N,upper⟩ := F.finite_toSet.bddAbove
  obtain ⟨n,hn,inU⟩ := mem_iUnion₂.mp (sub (subset_closure (mem_range_self N)))
  exact miss N n (upper hn) inU

theorem OmegaBounded.compact_of_separable [SeparableSpace X] (h : OmegaBounded X) :
    CompactSpace X := by
  obtain ⟨D,count,dense⟩ := exists_countable_dense X
  exact ⟨dense.closure_eq ▸ h D count⟩

theorem countable_closure_separable {D : Set X} (hd : D.Countable) :
    SeparableSpace (closure D) := by
  letI : Countable D := hd
  exact SeparableSpace.of_denseRange (inclusion (subset_closure : D ⊆ closure D))
    ((denseRange_inclusion_iff _).mpr Subset.rfl)

/-- Problem 1 and its reformulation on p. 218. This is an equivalence of
mathematical existence statements, with no assertion about consistency. -/
theorem problem1_iff :
    (∃ (T : Type u) (_ : TopologicalSpace T), T2Space T ∧ FirstCountableTopology T ∧
        CountablyCompact T ∧ SeparableSpace T ∧ ¬ CompactSpace T) ↔
    (∃ (T : Type u) (_ : TopologicalSpace T), T2Space T ∧ FirstCountableTopology T ∧
        CountablyCompact T ∧ ¬ OmegaBounded T) := by
  constructor
  · rintro ⟨T,t,sep,fc,cc,ds,nc⟩
    exact ⟨T,t,sep,fc,cc,fun h => nc h.compact_of_separable⟩
  · rintro ⟨T,t,sep,fc,cc,hn⟩
    unfold OmegaBounded at hn
    push_neg at hn
    obtain ⟨D,hd,bad⟩ := hn
    exact ⟨closure D,inferInstance,inferInstance,inferInstance,cc.closed isClosed_closure,
      countable_closure_separable hd,fun hc => bad (isCompact_iff_compactSpace.mpr hc)⟩

/-- Problem 2, necessary restriction. The conclusion even holds when every
compact set lies in the closure of some countable ambient set. -/
theorem OmegaBounded.strong_of_small_compacts (h : OmegaBounded X)
    (small : ∀ K : Set X, IsCompact K → IsSeparable K) : StronglyOmegaBounded X := by
  rintro A ⟨K,hK,rfl⟩
  obtain ⟨D,hd,sub⟩ := IsSeparable.iUnion (fun n => small _ (hK n))
  exact (h _ hd).of_isClosed_subset isClosed_closure (closure_minimal sub isClosed_closure)

theorem OmegaBounded.obstruction (h : OmegaBounded X) (hn : ¬ StronglyOmegaBounded X) :
    ∃ K : Set X, IsCompact K ∧ ¬ SeparableSpace K := by
  by_contra hall
  push_neg at hall
  apply hn
  apply h.strong_of_small_compacts
  intro K hk
  letI : SeparableSpace K := hall K hk
  obtain ⟨D,hd,dense⟩ := exists_countable_dense K
  exact ⟨_,hd.image Subtype.val,fun x hx =>
    (closure_subtype.mp (dense (⟨x,hx⟩ : K)))⟩

section Kurepa

/-- The version with countably infinite members used on p. 222. -/
structure Kurepa {α : Type u} (F : Set (Set α)) : Prop where
  denumerable : ∀ U ∈ F, U.Countable ∧ U.Infinite
  cofinal : ∀ D : Set α, D.Countable → ∃ U ∈ F, D ⊆ U
  traces : ∀ D : Set α, D.Countable → ((fun U => U ∩ D) '' F).Countable

open Cardinal

/-- Problem 8, CH case. Use the countable initial segments of a well-order
of the reals of type ω₁, padded by a fixed infinite countable subset. -/
theorem kurepa_of_CH (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : ∃ F : Set (Set ℝ), Kurepa F := by
  classical
  let I := (ℵ₁ : Cardinal.{0}).ord.toType
  obtain ⟨e⟩ := Cardinal.eq.mp (show #ℝ = #I by
    change #ℝ = #((ℵ₁ : Cardinal.{0}).ord.toType)
    rw [mk_real, ch, mk_toType, card_ord])
  let A : Set ℝ := range (fun n : ℕ => (n : ℝ))
  have aCount : A.Countable := countable_range _
  have aInf : A.Infinite := infinite_range_of_injective (Nat.cast_injective (R := ℝ))
  let C := fun i : I => A ∪ (e ⁻¹' Iio i)
  have ini : ∀ i : I, (Iio i).Countable := fun i =>
    (countable_iff_lt_aleph_one _).mpr (mk_Iio_ord_toType i)
  have cCount : ∀ i, (C i).Countable := fun i => aCount.union ((ini i).preimage e.injective)
  have bound : ∀ D : Set ℝ, D.Countable → ∃ i : I, D ⊆ C i := by
    intro D hd
    let B := D ∪ ⋃ x ∈ D, C (e x)
    have hb : B.Countable := hd.union (hd.biUnion fun x _ => cCount _)
    have out : ∃ x, x ∉ B := by
      by_contra hn
      push_neg at hn
      have all : B = Set.univ := eq_univ_of_forall hn
      have hlt := (countable_iff_lt_aleph_one _).mp hb
      rw [all, mk_univ, mk_real, ch] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨x,hx⟩ := out
    refine ⟨e x,fun y hy => Or.inr ?_⟩
    change e y < e x
    rcases lt_trichotomy (e y) (e x) with lt|eq|gt
    · exact lt
    · exact (hx (Or.inl (e.injective eq ▸ hy))).elim
    · exact (hx (Or.inr (mem_iUnion₂.mpr ⟨y,hy,Or.inr gt⟩))).elim
  refine ⟨range C,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨cCount i, aInf.mono subset_union_left⟩
  · intro D hd
    obtain ⟨i,hi⟩ := bound D hd
    exact ⟨C i,mem_range_self _,hi⟩
  · intro D hd
    obtain ⟨i,hi⟩ := bound D hd
    apply (((ini i).image (fun j => C j ∩ D)).insert D).mono
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    rcases lt_or_ge j i with lt|ge
    · exact Or.inr (mem_image_of_mem _ lt)
    · have sub : C i ⊆ C j := union_subset_union (Subset.rfl) (preimage_mono (Iio_subset_Iio ge))
      exact Or.inl (inter_eq_self_of_subset_right (hi.trans sub))

end Kurepa

section Surjections

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [FirstCountableTopology Y]

/-- Images of countably compact spaces are closed in first countable Hausdorff targets. -/
theorem CountablyCompact.closed_range (h : CountablyCompact X) {f : X → Y}
    (hf : Continuous f) : IsClosed (range f) := by
  apply isClosed_of_closure_subset
  intro y hy
  by_contra hn
  obtain ⟨B,hB⟩ := Filter.isCountablyGenerated_iff_exists_antitone_basis.mp
    (FirstCountableTopology.nhds_generated_countable y)
  let U := fun n => f ⁻¹' (closure (B n))ᶜ
  have op : ∀ n, IsOpen (U n) := fun _ => isClosed_closure.isOpen_compl.preimage hf
  have cov : ∀ x, ∃ n, x ∈ U n := by
    intro x
    obtain ⟨A,D,oA,oD,yA,fxD,disj⟩ := t2_separation
      (show y ≠ f x from fun eq => hn ⟨x,eq.symm⟩)
    obtain ⟨n,hsub⟩ := hB.mem_iff.mp (oA.mem_nhds yA)
    refine ⟨n, fun hm => ?_⟩
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp (show f x ∈ closure (B n) from hm) D oD fxD
    exact disjoint_left.mp disj (hsub hz') hz
  obtain ⟨N,hN⟩ := h U op cov
  obtain ⟨z,hz,⟨x,rfl⟩⟩ := mem_closure_iff_nhds.mp hy _ (hB.mem N)
  obtain ⟨n,hn,hout⟩ := hN x
  exact hout (subset_closure (hB.antitone hn hz))

/-- Problem 9 reduction. The domain need not itself be first countable. -/
theorem CountablyCompact.separable_reduction (h : CountablyCompact X)
    [SeparableSpace Y] {f : X → Y} (hf : Continuous f) (onto : Function.Surjective f) :
    ∃ K : Set X, IsClosed K ∧ SeparableSpace K ∧ CountablyCompact K ∧
      Function.Surjective (fun z : K => f z.val) := by
  obtain ⟨D,hd,dense⟩ := exists_countable_dense Y
  obtain ⟨r,hr⟩ := onto.hasRightInverse
  let K := closure (r '' D)
  have cc : CountablyCompact K := h.closed isClosed_closure
  let g := fun z : K => f z.val
  have cl : IsClosed (range g) := cc.closed_range (hf.comp continuous_subtype_val)
  have sub : D ⊆ range g := fun y hy => ⟨⟨r y,subset_closure (mem_image_of_mem r hy)⟩,hr y⟩
  exact ⟨K,isClosed_closure,countable_closure_separable (hd.image r),cc,
    fun y => closure_minimal sub cl (dense y)⟩

end Surjections

#print axioms CountablyCompact.closed
#print axioms OmegaBounded.countablyCompact
#print axioms OmegaBounded.compact_of_separable
#print axioms countable_closure_separable
#print axioms problem1_iff
#print axioms OmegaBounded.strong_of_small_compacts
#print axioms OmegaBounded.obstruction
#print axioms kurepa_of_CH
#print axioms CountablyCompact.closed_range
#print axioms CountablyCompact.separable_reduction

end TopologyII.Nyikos
