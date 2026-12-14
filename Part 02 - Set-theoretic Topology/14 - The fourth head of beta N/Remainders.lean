import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Chapter 14. The remainder is the subspace of free ultrafilters.
The target of a trivial extension is the whole compactification. -/
noncomputable section
namespace FourthHead
open Set Topology Filter Function
abbrev Beta := Ultrafilter ℕ
abbrev Nstar := {u : Beta // u ∉ range (pure : ℕ → Beta)}

private theorem pure_open {S : Set Beta} (h : S ⊆ range (pure : ℕ → Beta)) :
    IsOpen S := by
  apply isOpen_iff_forall_mem_open.mpr
  intro u hu
  obtain ⟨n,rfl⟩ := h hu
  refine ⟨_, ?_, ultrafilter_isOpen_basic {n}, Ultrafilter.mem_pure.mpr rfl⟩
  intro v hv
  obtain ⟨x,hx,hvx⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton n) hv
  rw [mem_singleton_iff] at hx
  rwa [hvx,hx]

instance : CompactSpace Nstar :=
  isCompact_iff_compactSpace.mp
    (pure_open (Subset.rfl : range (pure : ℕ → Beta) ⊆ _)).isClosed_compl.isCompact

theorem free_large (u : Nstar) {s : Set ℕ} (h : s ∈ u.val) : s.Infinite := by
  intro hs
  obtain ⟨x,_,he⟩ := Ultrafilter.eq_pure_of_finite_mem hs h
  exact u.property ⟨x,he.symm⟩

theorem free_on {S : Set ℕ} (h : S.Infinite) : ∃ u : Nstar, S ∈ u.val := by
  letI : Infinite S := h.to_subtype
  let u := Ultrafilter.map (Subtype.val : S → ℕ) (hyperfilter S)
  have hu : u ∉ range (pure : ℕ → Beta) := by
    rintro ⟨n,he⟩
    have hh : {n} ∈ u := he ▸ Ultrafilter.mem_pure.mpr rfl
    have hn : (Subtype.val : S → ℕ) ⁻¹' {n} ∈ hyperfilter S :=
      Ultrafilter.mem_map.mp hh
    have fin := (finite_singleton n).preimage
      (Subtype.val_injective.injOn (s := (Subtype.val : S → ℕ) ⁻¹' {n}))
    exact (Ultrafilter.compl_mem_iff_notMem.mp
      (hyperfilter_le_cofinite fin.compl_mem_cofinite : _ ∈ hyperfilter S)) hn
  refine ⟨⟨u,hu⟩,Ultrafilter.mem_map.mpr ?_⟩
  exact mem_of_superset univ_mem fun x _ => x.property

private theorem bisect (u : Nstar) (S : Set ℕ) (hS : S.Infinite) :
    ∃ B ⊆ S, B.Infinite ∧ B ∉ u.val := by
  let e := hS.natEmbedding S
  let a := fun n : ℕ => (e (2*n)).val
  let b := fun n : ℕ => (e (2*n+1)).val
  have ha : Injective a := fun _ _ h => by
    have := e.injective (Subtype.ext h)
    omega
  have hb : Injective b := fun _ _ h => by
    have := e.injective (Subtype.ext h)
    omega
  by_cases hu : range a ∈ u.val
  · refine ⟨range b,range_subset_iff.mpr (fun n => (e _).property),infinite_range_of_injective hb,?_⟩
    intro hv
    obtain ⟨_,⟨i,rfl⟩,j,he⟩ := Filter.nonempty_of_mem (inter_mem hu hv)
    have := e.injective (Subtype.ext he)
    omega
  · exact ⟨range a,range_subset_iff.mpr (fun n => (e _).property),
      infinite_range_of_injective ha,hu⟩

/-- Countably many free ultrafilters miss some infinite subset of any infinite set. -/
theorem thin (S : Set ℕ) (hS : S.Infinite) (u : ℕ → Nstar) :
    ∃ B ⊆ S, B.Infinite ∧ ∀ i, B ∉ (u i).val := by
  let P := {A : Set ℕ // A.Infinite}
  have step (i : ℕ) (A : P) : ∃ B : P, B.val ⊆ A.val ∧ B.val ∉ (u i).val := by
    obtain ⟨B,hba,hb,hu⟩ := bisect (u i) A.val A.property
    exact ⟨⟨B,hb⟩,hba,hu⟩
  choose g hg using step
  let A (i : ℕ) := Nat.rec (motive := fun _ => P) ⟨S,hS⟩ g i
  have anti : Antitone (fun i => (A i).val) :=
    antitone_nat_of_succ_le fun i => (hg i (A i)).1
  choose b hb hgt using fun i => (A (i+1)).property.exists_gt i
  refine ⟨range b,range_subset_iff.mpr (fun i => anti (Nat.zero_le (i+1)) (hb i)),
    infinite_of_forall_exists_gt fun i => ⟨b i,mem_range_self _,hgt i⟩,?_⟩
  intro i hi
  have cp := Ultrafilter.compl_mem_iff_notMem.mpr (hg i (A i)).2
  apply free_large (u i) (inter_mem hi cp)
  apply ((finite_Iio i).image b).subset
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  exact ⟨j,lt_of_not_ge (fun h => hj (anti (Nat.succ_le_succ h) (hb j))),rfl⟩

/-- Every nonempty open subset has a nonempty open subspace missing any
prescribed countable set. In particular no nonempty open set is separable. -/
theorem avoid_countable {U A : Set Nstar} (hu : IsOpen U) (hne : U.Nonempty)
    (hc : A.Countable) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ y ∈ V, y ∉ A := by
  by_cases he : A.Nonempty
  · obtain ⟨s,rfl⟩ := hc.exists_eq_range he
    obtain ⟨x,hx⟩ := hne
    obtain ⟨O,ho,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨_,⟨B,rfl⟩,hb,hsub⟩ :=
      ultrafilterBasis_is_basis.exists_subset_of_mem_open (show x.val ∈ O from hx) ho
    obtain ⟨C,hcb,hc',hmiss⟩ := thin B (free_large x hb) s
    obtain ⟨v,hv⟩ := free_on hc'
    refine ⟨{y : Nstar | C ∈ y.val},fun y hy => hsub (mem_of_superset hy hcb),
      (ultrafilter_isOpen_basic C).preimage continuous_subtype_val,⟨v,hv⟩,?_⟩
    rintro _ hy ⟨i,rfl⟩
    exact hmiss i hy
  · exact ⟨U,Subset.rfl,hu,hne,fun y _ h => he ⟨y,h⟩⟩

/-- The extension is allowed to send natural numbers anywhere in βℕ. -/
def Trivial (f : Nstar → Nstar) : Prop :=
  ∃ h : ℕ → Beta, ∀ u : Nstar, Ultrafilter.extend h u.val = (f u).val

def NontrivialMap : Prop := ∃ f : Nstar → Nstar, Continuous f ∧ ¬Trivial f

/-- A necessary condition for a trivial injective map, expressed in the whole
compactification as in Dow's 2014 paper. -/
theorem discrete_remainder_of_extension {F : Beta → Beta} (hc : Continuous F)
    (hi : Injective (fun u : Nstar => F u.val)) :
    ∃ D : Set Beta, D.Countable ∧ DiscreteTopology D ∧
      range (fun u : Nstar => F u.val) = closure D \ D := by
  let g := fun u : Nstar => F u.val
  let K := range g
  let S := range (F ∘ (pure : ℕ → Beta))
  let D := S \ K
  have cg : Continuous g := hc.comp continuous_subtype_val
  have Dall : D ⊆ range F := by
    rintro _ ⟨⟨n,rfl⟩,_⟩
    exact ⟨pure n,rfl⟩
  have rest (y : Beta) (hy : y ∈ range F) (hk : y ∉ K) : y ∈ D := by
    obtain ⟨z,rfl⟩ := hy
    by_cases h : z ∈ range (pure : ℕ → Beta)
    · obtain ⟨n,rfl⟩ := h
      exact ⟨⟨n,rfl⟩,hk⟩
    · exact False.elim (hk ⟨⟨z,h⟩,rfl⟩)
  have small : S.Countable := countable_range _
  refine ⟨D,small.mono diff_subset,?_,?_⟩
  · apply discreteTopology_iff_isOpen_singleton.mpr
    intro d
    let V := {z | F z = d.val}
    have vo : IsOpen V := by
      apply pure_open
      intro z hz
      by_contra hn
      exact d.property.2 ⟨⟨z,hn⟩,hz⟩
    apply isOpen_induced_iff.mpr
    refine ⟨(F '' Vᶜ)ᶜ,(hc.isClosedMap _ vo.isClosed_compl).isOpen_compl,?_⟩
    ext y
    change y.val ∉ F '' Vᶜ ↔ y = d
    constructor
    · intro hy
      obtain ⟨z,hz⟩ := Dall y.property
      apply Subtype.ext
      by_contra hne
      exact hy ⟨z, fun hh => hne (hz.symm.trans hh),hz⟩
    · rintro rfl ⟨z,hz,he⟩
      exact hz he
  · apply Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨mem_closure_iff.mpr ?_, fun h => h.2 ⟨x,rfl⟩⟩
      intro O ho hO
      obtain ⟨V,hV,ov,⟨v,hv⟩,miss⟩ := avoid_countable
        (ho.preimage cg) ⟨x,hO⟩ (small.preimage (f := g) hi)
      let W := O \ g '' Vᶜ
      have hw : IsOpen W := ho.sdiff (cg.isClosedMap _ ov.isClosed_compl)
      have gv : g v ∈ W := by
        refine ⟨hV hv, ?_⟩
        rintro ⟨w,hw,hgv⟩
        exact hw ((hi hgv).symm ▸ hv)
      obtain ⟨_,hn,n,rfl⟩ := denseRange_pure.inter_open_nonempty (F ⁻¹' W)
        (hw.preimage hc) ⟨v.val,gv⟩
      refine ⟨_,hn.1,⟨n,rfl⟩,?_⟩
      rintro ⟨u,hu⟩
      by_cases h : u ∈ V
      · exact miss u h (show g u ∈ S from ⟨n,hu.symm⟩)
      · exact hn.2 ⟨u,h,hu⟩
    · intro y hy
      by_contra hk
      exact hy.2 (rest y (closure_minimal Dall hc.isClosedMap.isClosed_range hy.1) hk)

/-- Dow's stronger obstruction rules out all countable discrete witnesses in βℕ. -/
def DowCopy : Prop :=
  ∃ f : Nstar → Nstar, Continuous f ∧ Injective f ∧ interior (closure (range f)) = ∅ ∧
    ∀ D : Set Beta, D.Countable → DiscreteTopology D →
      range (fun u => (f u).val) ≠ closure D \ D

/-- Chapter 14, Question 1 reduced to the conclusion of Dow's Theorem 2.11. -/
theorem nontrivialMap_of_dowCopy (h : DowCopy) : NontrivialMap := by
  obtain ⟨f,hf,hi,_,avoid⟩ := h
  refine ⟨f,hf,?_⟩
  rintro ⟨a,ha⟩
  have hj : Injective (fun u : Nstar => Ultrafilter.extend a u.val) := by
    rw [show (fun u : Nstar => Ultrafilter.extend a u.val) = fun u => (f u).val from funext ha]
    exact fun _ _ he => hi (Subtype.ext he)
  obtain ⟨D,hc,hd,he⟩ := discrete_remainder_of_extension (continuous_ultrafilter_extend a) hj
  rw [show (fun u : Nstar => Ultrafilter.extend a u.val) = fun u => (f u).val from funext ha] at he
  exact avoid D hc hd he

#print axioms nontrivialMap_of_dowCopy

/-- Question 3 uses the relative closure of countable discrete subsets of the remainder. -/
def NontrivialCopy : Prop :=
  ∃ f : Nstar → Nstar, IsEmbedding f ∧ interior (closure (range f)) = ∅ ∧
    ∀ D : Set Nstar, D.Countable → DiscreteTopology D → range f ≠ closure D \ D

theorem nontrivialCopy_of_dowCopy (h : DowCopy) : NontrivialCopy := by
  obtain ⟨f,hf,hi,hn,avoid⟩ := h
  refine ⟨f,(hf.isClosedEmbedding hi).isEmbedding,hn,?_⟩
  intro D hc hd he
  let i : Nstar → Beta := Subtype.val
  have ci : Continuous i := continuous_subtype_val
  have inj : Injective i := Subtype.val_injective
  apply avoid (i '' D) (hc.image i)
  · apply discreteTopology_iff_isOpen_singleton.mpr
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨V,hv,hV⟩ := isOpen_induced_iff.mp
      (discreteTopology_iff_isOpen_singleton.mp hd (⟨x,hx⟩ : D))
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp hv
    refine isOpen_induced_iff.mpr ⟨W,hw,?_⟩
    ext y
    obtain ⟨z,⟨a,ha,rfl⟩⟩ := y
    change i a ∈ W ↔ _
    have hz : i a ∈ W ↔ (⟨a,ha⟩ : D) ∈ ({⟨x,hx⟩} : Set D) :=
      Set.ext_iff.mp hV ⟨a,ha⟩
    rw [hz,mem_singleton_iff,mem_singleton_iff,Subtype.mk.injEq,Subtype.mk.injEq]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg (Subtype.val : (i '' D) → Beta) h⟩
  · change range (i ∘ f) = _
    rw [range_comp,he,image_diff inj,(ci.isClosedEmbedding inj).closure_image_eq]

#print axioms nontrivialCopy_of_dowCopy

open TopologicalSpace

/-- Extending into the target itself is a stricter condition than allowing
the ambient compactification as codomain. -/
def ExtendingSurjection (K : Type*) [TopologicalSpace K] : Prop :=
  ∃ F : Beta → K, Continuous F ∧ Surjective (fun u : Nstar => F u.val)

theorem separable_of_extending {K : Type*} [TopologicalSpace K]
    (hs : ExtendingSurjection K) : SeparableSpace K := by
  obtain ⟨F,hF,hs⟩ := hs
  refine ⟨range (F ∘ (pure : ℕ → Beta)),countable_range _,dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x,hx⟩
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨_,hn,n,rfl⟩ := denseRange_pure.inter_open_nonempty (F ⁻¹' U)
    (hu.preimage hF) ⟨u.val,hx⟩
  exact ⟨_,hn,n,rfl⟩

/-- Every nonempty separable compact Hausdorff space is a continuous image of
the remainder. The surjection extends to the whole space of ultrafilters. -/
theorem extending_of_separable (K : Type*) [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [Nonempty K] [SeparableSpace K] : ExtendingSurjection K := by
  obtain ⟨d,hd⟩ := exists_dense_seq K
  let a := fun n => d (Nat.unpair n).1
  let F := Ultrafilter.extend a
  have hc : Continuous F := continuous_ultrafilter_extend a
  let g (u : Nstar) := F u.val
  have cg : Continuous g := hc.comp continuous_subtype_val
  have dr : range d ⊆ range g := by
    rintro _ ⟨n,rfl⟩
    have hi : Injective (Nat.pair n) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
    obtain ⟨u,hu⟩ := free_on (infinite_range_of_injective hi)
    refine ⟨u,ultrafilter_extend_eq_iff.mpr ?_⟩
    intro V hv
    apply Ultrafilter.mem_map.mpr
    apply mem_of_superset hu
    rintro _ ⟨k,rfl⟩
    simpa [a] using (show d n ∈ V from mem_of_mem_nhds hv)
  refine ⟨F,hc,fun x => ?_⟩
  exact closure_minimal dr cg.isClosedMap.isClosed_range (hd x)

theorem extending_iff_separable (K : Type*) [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [Nonempty K] : ExtendingSurjection K ↔ SeparableSpace K :=
  ⟨separable_of_extending, fun _ => extending_of_separable K⟩

/-- In particular, Bell's proposed target in Question 6 must be nonseparable
whenever the zero set is nonempty. -/
theorem nonseparable_of_no_image {K : Type*} [TopologicalSpace K] [T2Space K]
    [CompactSpace K] [Nonempty K]
    (h : ¬∃ f : Nstar → K, Continuous f ∧ Surjective f) : ¬SeparableSpace K := by
  intro hs
  obtain ⟨F,hF,onto⟩ := extending_of_separable K
  exact h ⟨_,hF.comp continuous_subtype_val,onto⟩

section Rectangle
open Classical
abbrev Branch := ℕ → ℕ
abbrev Box := ℕ → Set ℕ
def test (x : Branch) (R : Box) : Bool := decide (∀ i, x i ∈ R i)
def atom (x : Branch) : Box := fun i => {x i}

/-- Concrete Stone representation by the closure of the evaluation vectors. -/
abbrev RectSpace := ↥(closure (range test))

private theorem test_atom {x y : Branch} (h : test x (atom y) = true) : x = y := by
  have ht := of_decide_eq_true h
  exact funext ht

private theorem topen (R : Box) :
    IsOpen {v : Box → Bool | v R = true} :=
  (isOpen_discrete {true}).preimage (continuous_apply (A := fun _ : Box => Bool) R)

private theorem atom_unique (v : RectSpace) (x y : Branch)
    (hx : v.val (atom x) = true) (hy : v.val (atom y) = true) : x = y := by
  obtain ⟨_,⟨ha,hb⟩,b,rfl⟩ := mem_closure_iff.mp v.property _
    ((topen (atom x)).inter (topen (atom y))) ⟨hx,hy⟩
  exact (test_atom ha).symm.trans (test_atom hb)

theorem rectangle_nonseparable : ¬SeparableSpace RectSpace := by
  intro hs
  have h0 : Nonempty RectSpace := ⟨⟨test (fun _ => 0),subset_closure (mem_range_self _)⟩⟩
  obtain ⟨d,hd⟩ := exists_dense_seq RectSpace
  have miss (i : ℕ) : ∃ n : ℕ, ∀ b : Branch, (d i).val (atom b) = true → b i ≠ n := by
    by_cases h : ∃ b : Branch, (d i).val (atom b) = true
    · obtain ⟨b,hb⟩ := h
      refine ⟨b i + 1, fun c hc => ?_⟩
      rw [atom_unique (d i) c b hc hb]
      omega
    · exact ⟨0,fun c hc => False.elim (h ⟨c,hc⟩)⟩
  choose x hx using miss
  let v : RectSpace := ⟨test x,subset_closure (mem_range_self _)⟩
  have hv : v.val (atom x) = true := decide_eq_true (fun _ => rfl)
  obtain ⟨_,ha,i,rfl⟩ := hd.inter_open_nonempty _
    ((topen (atom x)).preimage continuous_subtype_val) ⟨v,hv⟩
  exact hx i x ha rfl

/-- Only target-valued extensions are ruled out. Question 7 allows arbitrary
continuous surjections of the remainder. -/
theorem rectangle_no_extending : ¬ ExtendingSurjection RectSpace :=
  fun h => rectangle_nonseparable (separable_of_extending h)
end Rectangle

#print axioms discrete_remainder_of_extension
#print axioms extending_iff_separable
#print axioms nonseparable_of_no_image
#print axioms rectangle_nonseparable
#print axioms rectangle_no_extending

end FourthHead
end
