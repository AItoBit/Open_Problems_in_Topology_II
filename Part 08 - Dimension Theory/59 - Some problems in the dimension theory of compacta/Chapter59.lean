import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Compact spaces with finite coordinate supports

Chapter 59, Questions 7, 10 and 17. We use the finite-support definition
on p. 649. The final reduction displays the two dimension-theoretic
transfer rules that it requires.
-/

open Filter Topology Set TopologicalSpace

namespace TopologyII.Chapter59

variable {X ι : Type*} [TopologicalSpace X]

/-- A separating system of continuous real coordinates in which each
point has finite support. Coordinates from the unit interval suffice. -/
structure Coordinates (X ι : Type*) [TopologicalSpace X] where
  value : X → ι → ℝ
  sep : Function.Injective value
  cont : ∀ i, Continuous fun x => value x i
  supp : X → Finset ι
  mem : ∀ x i, i ∈ supp x ↔ value x i ≠ 0

namespace Coordinates

variable (c : Coordinates X ι)

def above (s : Finset ι) := {x | s ⊆ c.supp x}
def slice (s : Finset ι) := {x | c.supp x ⊆ s}
def level (n : ℕ) := {x | (c.supp x).card ≤ n}
def stratum (n : ℕ) := {x | (c.supp x).card = n}

theorem above_open (s : Finset ι) : IsOpen (c.above s) := by
  have he : c.above s = ⋂ i ∈ s, {x | c.value x i ≠ 0} := by
    ext x
    simp only [above, mem_setOf_eq, mem_iInter, ← c.mem]
    rfl
  rw [he]
  exact isOpen_biInter_finset fun i _ => isOpen_ne_fun (c.cont i) continuous_const

theorem slice_closed (s : Finset ι) : IsClosed (c.slice s) := by
  have he : c.slice s = ⋂ i ∉ s, {x | c.value x i = 0} := by
    ext x
    simp only [slice, mem_setOf_eq, mem_iInter]
    constructor
    · intro h i hi
      by_contra hn
      exact hi (h ((c.mem _ _).mpr hn))
    · intro h i hi
      by_contra hn
      exact (c.mem _ _).mp hi (h i hn)
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (c.cont i) continuous_const

theorem level_closed (n : ℕ) : IsClosed (c.level n) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact mem_of_superset ((c.above_open (c.supp x)).mem_nhds
    (show x ∈ c.above (c.supp x) from Finset.Subset.refl _))
    fun _ hy hn => hx ((Finset.card_le_card hy).trans hn)

theorem slice_second_countable [CompactSpace X] (s : Finset ι) :
    SecondCountableTopology (c.slice s) := by
  haveI : CompactSpace (c.slice s) := isCompact_iff_compactSpace.mp (c.slice_closed s).isCompact
  let f (x : c.slice s) (i : ↥s) := c.value x.val i.val
  have hf : Continuous f := continuous_pi fun i => (c.cont i).comp continuous_subtype_val
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply c.sep
    funext i
    by_cases h : i ∈ s
    · exact congrFun he ⟨i, h⟩
    have hx : c.value x.val i = 0 := by
      by_contra hn
      exact h (x.property ((c.mem _ _).mpr hn))
    have hy : c.value y.val i = 0 := by
      by_contra hn
      exact h (y.property ((c.mem _ _).mpr hn))
    rw [hx, hy]
  exact (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology

/-- Baire gives a nonempty open set of bounded support size. At a maximal
support size, retaining the nonzero coordinates forces the whole support. -/
theorem open_chart (c : Coordinates X ι) [CompactSpace X] [T2Space X] [Nonempty X] :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ SecondCountableTopology U := by
  have he : ⋃ n, c.level n = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(c.supp x).card, Nat.le_refl (c.supp x).card⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed c.level_closed he
  let S := (fun z => (c.supp z).card) '' interior (c.level n)
  have hs : S.Nonempty := ⟨_, mem_image_of_mem _ hx⟩
  have hfin : S.Finite := (finite_Iic n).subset (by
    rintro _ ⟨z, hz, rfl⟩
    exact (show z ∈ c.level n from interior_subset hz))
  obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ := hfin.exists_maximalFor id S hs
  let U := interior (c.level n) ∩ c.above (c.supp y)
  have hsub : U ⊆ c.slice (c.supp y) := by
    intro z hz
    have hm : (c.supp z).card ≤ (c.supp y).card :=
      hmax (mem_image_of_mem _ hz.1) (Finset.card_le_card hz.2)
    change c.supp z ⊆ c.supp y
    rw [Finset.eq_of_subset_of_card_le hz.2 hm]
  haveI := c.slice_second_countable (c.supp y)
  exact ⟨U, isOpen_interior.inter (c.above_open _), ⟨y, hy, Finset.Subset.refl _⟩,
    (IsEmbedding.inclusion hsub).secondCountableTopology⟩

theorem homogeneous_metrizable [CompactSpace X] [T2Space X] [Nonempty X]
    (h : ∀ x y : X, ∃ e : X ≃ₜ X, e x = y) (c : Coordinates X ι) :
    MetrizableSpace X := by
  obtain ⟨U, ho, ⟨x, hx⟩, hsc⟩ := c.open_chart
  choose e he using h x
  let V (y : X) := e y '' U
  have hv (y) : IsOpen (V y) := (e y).isOpenMap _ ho
  have hcov : univ ⊆ ⋃ y, V y := fun y _ => mem_iUnion.mpr ⟨y, x, hx, he y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hv hcov
  haveI (y : ↥s) : SecondCountableTopology (V y) :=
    ((e y).image U).symm.secondCountableTopology
  haveI : SecondCountableTopology X := by
    apply secondCountableTopology_of_countable_cover (U := fun y : ↥s => V y.val)
      (fun y => hv y)
    apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hy⟩
  infer_instance

end Coordinates

theorem open_closed_union [PerfectlyNormalSpace X] {U : Set X} (ho : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ i, IsClosed (C i)) ∧ U = ⋃ i, C i := by
  obtain ⟨V, hv, he⟩ := isGδ_iff_eq_iInter_nat.mp ho.isClosed_compl.isGδ
  exact ⟨fun n => (V n)ᶜ, fun n => (hv n).isClosed_compl,
    by rw [← compl_iInter, ← he, compl_compl]⟩

namespace Coordinates

theorem countable_supports [CompactSpace X] [PerfectlyNormalSpace X]
    (c : Coordinates X ι) : (range c.supp).Countable := by
  have one (n : ℕ) : ∃ T : Set (Finset ι), T.Countable ∧
      ∀ x : X, (c.supp x).card = n → c.supp x ∈ T := by
    let B := {s : Finset ι | s.card = n}
    let U := ⋃ s ∈ B, c.above s
    have ho : IsOpen U := isOpen_iUnion fun s => isOpen_iUnion fun _ => c.above_open s
    have hl : IsLindelof U := by
      obtain ⟨C, hc, he⟩ := open_closed_union ho
      rw [he]
      exact isLindelof_iUnion fun i => (hc i).isCompact.isLindelof
    obtain ⟨T, ht, hc, hh⟩ := hl.elim_countable_subcover_image (c := c.above) (b := B)
      (fun s _ => c.above_open s) Subset.rfl
    refine ⟨T, hc, fun x hx => ?_⟩
    have hxu : x ∈ U := mem_iUnion₂.mpr ⟨c.supp x, hx, Finset.Subset.refl _⟩
    obtain ⟨s, hs, hsub⟩ := mem_iUnion₂.mp (hh hxu)
    have hcard : s.card = n := ht hs
    have he : s = c.supp x := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hx])
    exact he ▸ hs
  choose T hc ht using one
  apply (countable_iUnion hc).mono
  rintro _ ⟨x, rfl⟩
  exact mem_iUnion.mpr ⟨_, ht _ x rfl⟩

theorem perfectly_normal_metrizable [CompactSpace X] [T2Space X] [PerfectlyNormalSpace X]
    (c : Coordinates X ι) : MetrizableSpace X := by
  let I := ⋃ s ∈ range c.supp, (s : Set ι)
  have hc : I.Countable := c.countable_supports.biUnion fun s _ => s.countable_toSet
  haveI : Countable I := hc
  let f (x : X) (i : I) := c.value x i.val
  have hf : Continuous f := continuous_pi fun i => c.cont i
  have hi : Function.Injective f := by
    intro x y he
    apply c.sep
    funext i
    by_cases h : i ∈ I
    · exact congrFun he ⟨i, h⟩
    have hz (z : X) : c.value z i = 0 := by
      by_contra hn
      exact h (mem_iUnion₂.mpr ⟨_, mem_range_self z, (c.mem _ _).mpr hn⟩)
    rw [hz, hz]
  haveI := (hf.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  infer_instance

end Coordinates

/-- Finite open covers, grouped by the original index. The sets are
ambient open sets and all constraints are imposed relative to A. -/
def DimLE (n : ℕ) (A : Set X) : Prop :=
  ∀ (m : ℕ) (U : Fin (m+1) → Set X), (∀ i, IsOpen (U i)) →
    (∀ x ∈ A, ∃ i, x ∈ U i) →
    ∃ V : Fin (m+1) → Set X, (∀ i, IsOpen (V i)) ∧ (∀ x ∈ A, ∃ i, x ∈ V i) ∧
      (∀ i, A ∩ V i ⊆ U i) ∧
      ∀ x ∈ A, ∀ s : Finset (Fin (m+1)), (∀ i ∈ s, x ∈ V i) → s.card ≤ n+1

theorem dim_closed {A : Set X} (hc : IsClosed A) {n : ℕ}
    (h : DimLE n (univ : Set X)) : DimLE n A := by
  intro m U ho hu
  let W (i) := U i ∪ Aᶜ
  have hw (x : X) (_ : x ∈ univ) : ∃ i, x ∈ W i := by
    by_cases hx : x ∈ A
    · obtain ⟨i, hi⟩ := hu x hx
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr hx⟩
  obtain ⟨V, hv, hcov, hsub, hcard⟩ :=
    h m W (fun i => (ho i).union hc.isOpen_compl) hw
  exact ⟨V, hv, fun x _ => hcov x (mem_univ _),
    fun i x hx => (hsub i ⟨mem_univ _, hx.2⟩).resolve_right (fun h' => h' hx.1),
    fun x _ => hcard x (mem_univ _)⟩

/-- Combine refinements on a disjoint relatively open partition.
The partition can be uncountable. -/
theorem dim_partition {A : Set X} {n : ℕ} (W : ι → Set X) (ho : ∀ i, IsOpen (W i))
    (hc : ∀ x ∈ A, ∃ i, x ∈ W i)
    (hu : ∀ x ∈ A, ∀ i j, x ∈ W i → x ∈ W j → i = j)
    (h : ∀ i, DimLE n (A ∩ W i)) : DimLE n A := by
  intro m U hU hcov
  choose V hop hv hs hm using fun i => h i m U hU (fun x hx => hcov x hx.1)
  let R (k) := ⋃ i, W i ∩ V i k
  refine ⟨R, fun k => isOpen_iUnion fun i => (ho i).inter (hop i k), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    obtain ⟨k, hk⟩ := hv i x ⟨hx, hi⟩
    exact ⟨k, mem_iUnion.mpr ⟨i, hi, hk⟩⟩
  · rintro k x ⟨hx, h'⟩
    obtain ⟨i, hi, hk⟩ := mem_iUnion.mp h'
    exact hs i k ⟨⟨hx, hi⟩, hk⟩
  · intro x hx s h'
    obtain ⟨i, hi⟩ := hc x hx
    apply hm i x ⟨hx, hi⟩ s
    intro k hk
    obtain ⟨j, hj, hj'⟩ := mem_iUnion.mp (h' k hk)
    exact hu x hx j i hj hi ▸ hj'

/-- The subspace theorem for separable metrizable compacta, stated in
the form needed in the reduction. -/
def MetricSubspaceRule (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ C : Set X, IsCompact C → SecondCountableTopology C → DimLE n C →
    ∀ B ⊆ C, DimLE n B

/-- Countable closed sum in the subspace A, with pieces indexed by pairs. -/
def ClosedSumRule (A : Set X) (n : ℕ) : Prop :=
  ∀ C : ℕ → ℕ → Set A, (∀ i j, IsClosed (C i j)) →
    (∀ x : A, ∃ i j, x ∈ C i j) →
    (∀ i j, DimLE n (Subtype.val '' C i j)) → DimLE n A

theorem dim_fixed_size [CompactSpace X] (c : Coordinates X ι) {n : ℕ}
    (hX : DimLE n (univ : Set X)) (ht : MetricSubspaceRule X n)
    (k : ℕ) {B : Set X} (hb : B ⊆ c.stratum k) : DimLE n B := by
  let W (s : {s : Finset ι // s.card = k}) := c.above s.val
  have he (x : X) (hx : x ∈ B) (s) (hy : x ∈ W s) : s.val = c.supp x :=
    Finset.eq_of_subset_of_card_le hy
      (show (c.supp x).card ≤ s.val.card by rw [s.property]; exact le_of_eq (hb hx))
  refine dim_partition W (fun s => c.above_open _) ?_ ?_ ?_
  · intro x hx
    exact ⟨⟨c.supp x, hb hx⟩, Finset.Subset.refl _⟩
  · intro x hx i j hi hj
    exact Subtype.ext ((he x hx i hi).trans (he x hx j hj).symm)
  · intro s
    apply ht _ (c.slice_closed s.val).isCompact (c.slice_second_countable _)
      (dim_closed (c.slice_closed _) hX)
    intro x hx
    change c.supp x ⊆ s.val
    rw [he x hx.1 s hx.2]

/-- Every fixed-size support stratum is a countable union of closed
subsets relative to A whenever A is perfectly normal. -/
theorem closed_strata (c : Coordinates X ι) (A : Set X) [PerfectlyNormalSpace A] :
    ∃ C : ℕ → ℕ → Set A, (∀ i j, IsClosed (C i j)) ∧ (∀ x : A, ∃ i j, x ∈ C i j) ∧
      ∀ i j, Subtype.val '' C i j ⊆ c.stratum i := by
  let L (n : ℕ) := {x : A | n ≤ (c.supp x.val).card}
  have ho (n : ℕ) : IsOpen (L n) := by
    cases n with
    | zero =>
      have he : L 0 = univ := eq_univ_of_forall fun x => Nat.zero_le _
      rw [he]
      exact isOpen_univ
    | succ n =>
      have he : L (n+1) = (Subtype.val ⁻¹' c.level n)ᶜ := by
        ext x
        exact (not_le : ¬ (c.supp x.val).card ≤ n ↔ n < (c.supp x.val).card).symm
      rw [he]
      exact ((c.level_closed n).preimage continuous_subtype_val).isOpen_compl
  choose D hd he using fun n => open_closed_union (ho n)
  refine ⟨fun i j => D i j ∩ Subtype.val ⁻¹' c.level i,
    fun i j => (hd i j).inter ((c.level_closed i).preimage continuous_subtype_val), ?_, ?_⟩
  · intro x
    let i := (c.supp x.val).card
    have hx : x ∈ L i := Nat.le_refl i
    rw [he] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨i, j, hj, Nat.le_refl i⟩
  · rintro i j _ ⟨x, ⟨hd', hx⟩, rfl⟩
    have hy : x ∈ L i := by rw [he]; exact mem_iUnion.mpr ⟨j, hd'⟩
    exact Nat.le_antisymm hx hy

/-- Question 17 for the finite-support class, reduced to the two
classical dimension theorems displayed explicitly above. -/
theorem strong_subset [CompactSpace X] (c : Coordinates X ι)
    (A : Set X) [MetrizableSpace A] {n : ℕ} (hX : DimLE n (univ : Set X))
    (ht : MetricSubspaceRule X n) (hs : ClosedSumRule A n) : DimLE n A := by
  obtain ⟨C, hc, hcov, he⟩ := closed_strata c A
  exact hs C hc hcov fun i j => dim_fixed_size c hX ht i (he i j)

/-- Question 5, strongly countable-dimensional alternative. A Baire
piece has interior. Translate it finitely many times by homogeneity
and bound the multiplicity by the number of translates times the
individual multiplicity. -/
theorem finite_dim_of_homogeneous [CompactSpace X] [T2Space X] [Nonempty X]
    (h : ∀ x y : X, ∃ e : X ≃ₜ X, e x = y)
    (C : ℕ → Set X) (hc : ∀ i, IsClosed (C i)) (hcov : ⋃ i, C i = univ)
    (hd : ∀ i, ∃ n, DimLE n (C i)) : ∃ n, DimLE n (univ : Set X) := by
  classical
  obtain ⟨i, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  obtain ⟨n, hn⟩ := hd i
  choose e he using h x
  let W (y : X) := e y '' interior (C i)
  have hw (y) : IsOpen (W y) := (e y).isOpenMap _ isOpen_interior
  have hwc : univ ⊆ ⋃ y, W y := fun y _ => mem_iUnion.mpr ⟨y, x, hx, he y⟩
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover W hw hwc
  refine ⟨J.card * (n+1), ?_⟩
  intro m U ho hu
  choose V hv hvc hsub hcard using fun y : X =>
    hn m (fun k => e y ⁻¹' U k) (fun k => (ho k).preimage (e y).continuous)
      (fun z _ => hu (e y z) (mem_univ _))
  let B (y : X) (k) := e y '' (interior (C i) ∩ V y k)
  let R (k) := ⋃ y ∈ J, B y k
  refine ⟨R, fun k => isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    (e y).isOpenMap _ (isOpen_interior.inter (hv y k)), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, w, hw', heq⟩ := mem_iUnion₂.mp (hJ hz)
    obtain ⟨k, hk⟩ := hvc y w (interior_subset hw')
    exact ⟨k, mem_iUnion₂.mpr ⟨y, hy, w, ⟨hw', hk⟩, heq⟩⟩
  · rintro k z ⟨_, hz⟩
    obtain ⟨y, _, w, ⟨hw', h'⟩, rfl⟩ := mem_iUnion₂.mp hz
    exact hsub y k ⟨interior_subset hw', h'⟩
  · intro z _ s hs
    let L (y : X) := s.filter (fun k => z ∈ B y k)
    have hL (y) (_ : y ∈ J) : (L y).card ≤ n+1 := by
      by_cases hne : (L y).Nonempty
      · obtain ⟨k, hk⟩ := hne
        obtain ⟨w, hw', rfl⟩ := (Finset.mem_filter.mp hk).2
        apply hcard y w (interior_subset hw'.1)
        intro l hl
        obtain ⟨v, hv', heq⟩ := (Finset.mem_filter.mp hl).2
        exact (e y).injective heq ▸ hv'.2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hss : s ⊆ J.biUnion L := by
      intro k hk
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.mp (hs k hk)
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hk, hz⟩⟩
    exact (Finset.card_le_card hss).trans
      ((Finset.card_biUnion_le_card_mul J L (n+1) hL).trans (Nat.le_succ _))

#print axioms finite_dim_of_homogeneous
#print axioms Coordinates.homogeneous_metrizable
#print axioms Coordinates.perfectly_normal_metrizable
#print axioms dim_partition
#print axioms closed_strata
#print axioms strong_subset

end TopologyII.Chapter59
