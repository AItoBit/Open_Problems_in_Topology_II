import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Sequences
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.GDelta.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Increasing covers and punctured compact spaces

For Pearl, Chapter 26. The last theorem is a reduction of Question 20
as printed to the existence theorem of Kunen, which is not assumed as an axiom.
-/
noncomputable section
namespace TopologyII.LinearlyLindelof
open Set Topology Filter
open scoped Topology
universe u

variable {X : Type u} [TopologicalSpace X]

def Covered {ι : Type u} (U : ι → Set X) (F : Set X) : Prop :=
  ∃ t : Set ι, t.Countable ∧ F ⊆ ⋃ i ∈ t, U i

def LL (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set X),
    (∀ i, IsOpen (U i)) → Monotone U → (univ ⊆ ⋃ i, U i) → Covered U univ

theorem ll_of_lindelof [LindelofSpace X] : LL X := by
  intro ι _ _ U hU _ hc
  exact isLindelof_univ.elim_countable_subcover U hU hc

/-- Countable closed refinement for countable open covers of closed sets. -/
def CountableShrink (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type u} [Countable ι] (V : ι → Set X) (F : Set X),
    (∀ i, IsOpen (V i)) → IsClosed F → (F ⊆ ⋃ i, V i) →
    ∃ B : Set (Set X), B.Countable ∧ F ⊆ ⋃₀ B ∧
      ∀ S ∈ B, IsClosed S ∧ S ⊆ F ∧ ∃ i, S ⊆ V i

theorem shrink_of_lindelof [RegularSpace X] [LindelofSpace X] : CountableShrink X := by
  intro ι _ V F op cl cov
  have aux (x : F) : ∃ K : Set X, x.val ∈ interior K ∧ IsClosed K ∧ ∃ i, K ⊆ V i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov x.property)
    obtain ⟨K,hx,hK,hKi⟩ := exists_mem_nhds_isClosed_subset ((op i).mem_nhds hi)
    exact ⟨K,mem_interior_iff_mem_nhds.mpr hx,hK,i,hKi⟩
  choose K hx hK hk using aux
  obtain ⟨t,ht,htc⟩ := cl.isLindelof.elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine ⟨(fun x => K x ∩ F) '' t, ht.image _, ?_, ?_⟩
  · intro x h
    obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (htc h)
    exact ⟨_,mem_image_of_mem _ hy, interior_subset hyx,h⟩
  · rintro _ ⟨x,_,rfl⟩
    obtain ⟨i,hi⟩ := hk x
    exact ⟨(hK x).inter cl, inter_subset_right, i, inter_subset_left.trans hi⟩

/-- The induction step works on any closed subset of the original space. -/
private theorem covered_step (h : LL X) (shr : CountableShrink X)
    {ι κ : Type u} [LinearOrder κ] [WellFoundedLT κ]
    (U : ι → Set X) (V : κ → Set X) (F : Set X) (hf : IsClosed F)
    (op : ∀ i, IsOpen (V i)) (mon : Monotone V) (cov : F ⊆ ⋃ i, V i)
    (ih : ∀ i, ∀ S : Set X, IsClosed S → S ⊆ V i → Covered U S) :
    Covered U F := by
  classical
  by_cases hn : Nonempty κ
  · letI := hn
    obtain ⟨t,ht,htc⟩ := h (fun i => V i ∪ Fᶜ)
      (fun i => (op i).union hf.isOpen_compl)
      (fun _ _ hij => union_subset_union_left _ (mon hij)) (by
        intro x _
        by_cases hx : x ∈ F
        · obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
          exact mem_iUnion.mpr ⟨i,Or.inl hi⟩
        · exact mem_iUnion.mpr ⟨Classical.choice hn,Or.inr hx⟩)
    letI := ht.to_subtype
    obtain ⟨B,hB,hBF,hmem⟩ := shr (fun i : t => V i.val) F
      (fun i => op i.val) hf (by
        intro x hx
        obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (htc (mem_univ x))
        exact mem_iUnion.mpr ⟨⟨i,hi⟩, hx'.resolve_right (fun hc => hc hx)⟩)
    have aux (S : B) : Covered U S.val := by
      obtain ⟨cl,_,i,hi⟩ := hmem S.val S.property
      exact ih i.val S.val cl hi
    unfold Covered at aux
    choose J hJ hJS using aux
    letI := hB.to_subtype
    refine ⟨⋃ S, J S, countable_iUnion hJ, ?_⟩
    intro x hx
    obtain ⟨S,hS,hxS⟩ := hBF hx
    obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hJS ⟨S,hS⟩ hxS)
    exact mem_iUnion₂.mpr ⟨i,mem_iUnion.mpr ⟨⟨S,hS⟩,hi⟩,hu⟩
  · refine ⟨∅, countable_empty, ?_⟩
    intro x hx
    obtain ⟨i,_⟩ := mem_iUnion.mp (cov hx)
    exact (hn ⟨i⟩).elim

/-- The shrinking criterion from page 226. The forward implication needs no separation. -/
theorem lindelof_of_shrink (h : LL X) (shr : CountableShrink X) :
    LindelofSpace X := by
  classical
  apply isLindelof_univ_iff.mp
  apply isLindelof_of_countable_subcover
  intro ι U op cov
  obtain ⟨ord,wf⟩ := exists_wellOrder ι
  let V (i : ι) := ⋃ j ≤ i, U j
  have hv : ∀ i, IsOpen (V i) := fun _ => isOpen_iUnion fun j => isOpen_iUnion fun _ => op j
  have hm : Monotone V := fun i k hik => iUnion₂_mono' fun j hj => ⟨j,hj.trans hik,Subset.rfl⟩
  refine covered_step h shr U V univ isClosed_univ hv hm
    (cov.trans (iUnion_mono fun i _ hx => mem_iUnion₂.mpr ⟨i,le_rfl,hx⟩)) ?_
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro F hF hFi
    have hc : Covered U (F \ U i) := by
      refine covered_step h shr U (fun j : Iio i => V j.val) _ (hF.inter (op i).isClosed_compl)
        (fun j => hv j.val) (fun _ _ hj => hm hj) ?_ (fun j => ih j.val j.property)
      intro x hx
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hFi hx.1)
      have hji : j < i := hj.lt_of_ne (by rintro rfl; exact hx.2 hxj)
      exact mem_iUnion.mpr ⟨⟨j,hji⟩,mem_iUnion₂.mpr ⟨j,le_rfl,hxj⟩⟩
    obtain ⟨s,hs,hsc⟩ := hc
    refine ⟨insert i s, hs.insert i, ?_⟩
    intro x hx
    by_cases hxi : x ∈ U i
    · exact mem_iUnion₂.mpr ⟨i,mem_insert _ _,hxi⟩
    · obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsc ⟨hx,hxi⟩)
      exact mem_iUnion₂.mpr ⟨j,mem_insert_of_mem _ hj,hxj⟩

theorem problem1_criterion [RegularSpace X] (h : LL X) :
    LindelofSpace X ↔ CountableShrink X :=
  ⟨fun _ => shrink_of_lindelof, lindelof_of_shrink h⟩

/-! ## Question 3 under countable tightness -/

/-- It suffices to assume the tightness test on discrete sets of size at most ℵ₁.
Here we state that test on all discrete sets. -/
def DiscreteTightness (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, DiscreteTopology D → ∀ x ∈ closure D,
    ∃ B ⊆ D, B.Countable ∧ x ∈ closure B

def DiscretelyLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, DiscreteTopology D → IsLindelof (closure D)

open Cardinal in
abbrev Ω := (ℵ₁ : Cardinal.{0}).ord.toType

private theorem initial_countable (i : Ω) : (Iio i).Countable :=
  (Cardinal.countable_iff_lt_aleph_one _).mpr (Cardinal.mk_Iio_ord_toType i)

private theorem omega_bound {t : Set Ω} (ht : t.Countable) : ∃ i : Ω, ∀ j ∈ t, j < i := by
  by_contra! h
  have hc : (univ : Set Ω).Countable := by
    refine Countable.mono (s₂ := ⋃ j ∈ t, insert j (Iio j)) ?_
      (ht.biUnion (fun j _ => (initial_countable j).insert j))
    intro i _
    obtain ⟨j,hj,hij⟩ := h i
    exact mem_iUnion₂.mpr ⟨j,hj,hij.eq_or_lt⟩
  have := (Cardinal.countable_iff_lt_aleph_one _).mp hc
  rw [Cardinal.mk_univ, Ω, Cardinal.mk_ord_toType] at this
  exact lt_irrefl _ this

theorem problem3_discrete_tightness (dl : DiscretelyLindelof X)
    (tight : DiscreteTightness X) : LindelofSpace X := by
  classical
  apply isLindelof_univ_iff.mp
  apply isLindelof_of_countable_subcover
  intro ι U op cov
  by_contra hn
  have pick (A : Set ι) (hA : A.Countable) : ∃ x : X, x ∉ ⋃ i ∈ A, U i := by
    by_contra! he
    exact hn ⟨A,hA,fun x _ => he x⟩
  have point (x : X) : ∃ i, x ∈ U i := mem_iUnion.mp (cov (mem_univ x))
  choose p hp using point
  have get (D : Set X) : ∃ J : Set ι, J.Countable ∧
      (DiscreteTopology D → closure D ⊆ ⋃ j ∈ J, U j) := by
    by_cases h : DiscreteTopology D
    · obtain ⟨J,cJ,hJ⟩ := (dl D h).elim_countable_subcover U op ((subset_univ _).trans cov)
      exact ⟨J,cJ,fun _ => hJ⟩
    · exact ⟨∅,countable_empty,fun e => (h e).elim⟩
  choose J cnt hJ using get
  let past (i : Ω) (g : ∀ j, j < i → X) := range (fun j : Iio i => g j.val j.property)
  let block (i : Ω) (g : ∀ j, j < i → X) :=
    J (past i g) ∪ ⋃ j, ⋃ hj : j < i, insert (p (g j hj)) (J (past j (fun k h => g k (h.trans hj))))
  have bc (i : Ω) (g : ∀ j, j < i → X) : (block i g).Countable :=
    (cnt _).union ((initial_countable i).biUnion (fun j hj => (cnt _).insert _))
  let step (i : Ω) (g : ∀ j, j < i → X) := Classical.choose (pick _ (bc i g))
  let f : Ω → X := wellFounded_lt.fix (C := fun _ => X) step
  let D (i : Ω) := past i (fun j _ => f j)
  let V (i : Ω) := ⋃ j ∈ J (D i), U j
  have avoid (i : Ω) : f i ∉ ⋃ j ∈ block i (fun k _ => f k), U j := by
    change wellFounded_lt.fix (C := fun _ => X) step i ∉ _
    rw [WellFounded.fix_eq]
    exact Classical.choose_spec (pick _ (bc i (fun j _ => f j)))
  have out (i : Ω) : f i ∉ V i := by
    intro hi
    obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp hi
    exact avoid i (mem_iUnion₂.mpr ⟨k,Or.inl hk,hx⟩)
  have later {i j : Ω} (hij : i < j) : f j ∉ U (p (f i)) :=
    fun h => avoid j (mem_iUnion₂.mpr ⟨_,Or.inr (mem_iUnion₂.mpr ⟨i,hij,Or.inl rfl⟩),h⟩)
  have disc (S : Set X) (sub : S ⊆ range f)
      (hs : ∀ i, f i ∈ S → f i ∉ closure (D i)) : DiscreteTopology S := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    obtain ⟨i,hi⟩ := sub x.property
    apply IsInducing.subtypeVal.isOpen_iff.mpr
    refine ⟨U (p (f i)) ∩ (closure (D i))ᶜ, (op _).inter isClosed_closure.isOpen_compl, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := sub y.property
      rcases lt_trichotomy j i with lt | eq | gt
      · exact (hy.2 (subset_closure ⟨⟨j,lt⟩,hj⟩)).elim
      · exact Subtype.ext (hj.symm.trans (eq ▸ hi))
      · exact (later gt (hj.symm ▸ hy.1)).elim
    · rintro (rfl : y = x)
      exact ⟨hi ▸ hp (f i),hi ▸ hs i (hi.symm ▸ y.property)⟩
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (later lt (he ▸ hp (f i))).elim
    · exact eq
    · exact (later gt (he.symm ▸ hp (f j))).elim
  have free (i : Ω) : f i ∉ closure (D i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have d : DiscreteTopology (D i) := by
        apply disc _ (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)
        rintro k ⟨j,hj⟩
        exact ih k ((inj hj : j.val = k) ▸ j.property)
      exact fun he => out i (hJ _ d he)
  have d := disc _ (Subset.rfl : range f ⊆ range f) (fun i _ => free i)
  have vc : closure (range f) ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨B,hB,cB,hxB⟩ := tight _ d x hx
    obtain ⟨i,hi⟩ := omega_bound (cB.preimage inj)
    have sub : B ⊆ D i := by
      intro y hy
      obtain ⟨j,rfl⟩ := hB hy
      exact ⟨⟨j,hi j hy⟩,rfl⟩
    have di : DiscreteTopology (D i) :=
      disc _ (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩) (fun j _ => free j)
    exact mem_iUnion.mpr ⟨i,hJ _ di (closure_mono sub hxB)⟩
  obtain ⟨t,ct,tc⟩ := (dl _ d).elim_countable_subcover V
    (fun _ => isOpen_iUnion fun j => isOpen_iUnion fun _ => op j) vc
  obtain ⟨i,hi⟩ := omega_bound ct
  obtain ⟨k,hk,hx⟩ := mem_iUnion₂.mp (tc (subset_closure (mem_range_self i)))
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx
  exact avoid i (mem_iUnion₂.mpr ⟨j,Or.inr (mem_iUnion₂.mpr ⟨k,hi k hk,Or.inr hj⟩),hxj⟩)

/-! ## Cardinality bounds for Questions 5 and 6 -/
open Cardinal TopologicalSpace

omit [TopologicalSpace X] in
private theorem continuum_of_encoding {D : Type u} [Countable D]
    (e : X → Set D) (he : Function.Injective e) : #X ≤ 𝔠 := by
  refine (mk_le_of_injective he).trans ?_
  rw [mk_set, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero mk_le_aleph0

theorem problem5_separable [SeparableSpace X] [T2Space X] [FrechetUrysohnSpace X] :
    #X ≤ 𝔠 := by
  obtain ⟨D,cD,hd⟩ := exists_countable_dense X
  letI := cD.to_subtype
  choose f hD hf using (fun x : X => mem_closure_iff_seq_limit.mp (hd x))
  let e (x : X) : Set (ℕ × D) := {a | f x a.1 = a.2.val}
  apply continuum_of_encoding e
  intro x y he
  have hxy : f y = f x := by
    funext n
    have hm : (n,⟨f x n,hD x n⟩) ∈ e x := rfl
    rw [he] at hm
    exact hm
  exact tendsto_nhds_unique (hf x) (hxy ▸ hf y)

theorem problem6_regular [SeparableSpace X] [RegularSpace X]
    (pseudo : ∀ x : X, IsGδ ({x} : Set X)) : #X ≤ 𝔠 := by
  obtain ⟨D,cD,hd⟩ := exists_countable_dense X
  letI := cD.to_subtype
  choose U op hu using (fun x => isGδ_iff_eq_iInter_nat.mp (pseudo x))
  have mem (x : X) (n : ℕ) : x ∈ U x n :=
    mem_iInter.mp (show x ∈ ⋂ n, U x n by rw [← hu x]; exact rfl) n
  choose K hx cl sub using fun x n => exists_mem_nhds_isClosed_subset
    ((op x n).mem_nhds (mem x n))
  let e (x : X) : Set (ℕ × D) := {a | a.2.val ∈ interior (K x a.1)}
  apply continuum_of_encoding e
  intro x y he
  change x ∈ ({y} : Set X)
  rw [hu y]
  refine mem_iInter.mpr fun n => sub y n (closure_minimal (s := interior (K x n) ∩ D)
    ?_ (cl y n) (hd.open_subset_closure_inter isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (hx x n))))
  intro z hz
  have hm : (n,⟨z,hz.2⟩) ∈ e x := hz.1
  rw [he] at hm
  exact interior_subset hm


/-! ## Punctures and long convergent sequences -/

abbrev Puncture (p : X) := ↥({p}ᶜ : Set X)

/-- Every convergent transfinite sequence avoiding p has countable cofinality. -/
def NoLongApproach (p : X) : Prop :=
  ∀ {ι : Type u} [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (f : ι → X),
    (∀ i, f i ≠ p) → Tendsto f atTop (𝓝 p) → ∃ t : Set ι, t.Countable ∧ IsCofinal t

theorem noLong_of_ll [T2Space X] {p : X} (h : LL (Puncture p)) :
    NoLongApproach p := by
  intro ι _ _ _ f avoid lim
  let V (i : ι) := (Subtype.val : Puncture p → X) ⁻¹' (closure (f '' Ici i))ᶜ
  have op : ∀ i, IsOpen (V i) := fun _ =>
    isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have mon : Monotone V := fun _ _ hij =>
    preimage_mono (compl_subset_compl.mpr (closure_mono (image_mono (Ici_subset_Ici.mpr hij))))
  have cov : (univ : Set (Puncture p)) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨U,W,hU,hW,hx,hp,hd⟩ := t2_separation (show x.val ≠ p from x.property)
    obtain ⟨i,hi⟩ := eventually_atTop.mp (lim.eventually (hW.mem_nhds hp))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    intro hc
    obtain ⟨_,hy,j,hj,rfl⟩ := mem_closure_iff.mp hc U hU hx
    exact disjoint_left.mp hd hy (hi j hj)
  obtain ⟨t,ht,htc⟩ := h V op mon cov
  refine ⟨t,ht,?_⟩
  intro i
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (htc (mem_univ (⟨f i,avoid i⟩ : Puncture p)))
  exact ⟨j,hj,le_of_not_ge (fun hji => hx (subset_closure ⟨i,hji,rfl⟩))⟩

theorem ll_of_noLong [CompactSpace X] [T2Space X] {p : X} (h : NoLongApproach p) :
    LL (Puncture p) := by
  classical
  intro ι _ _ U op mon cov
  by_contra hn
  have hx (i : ι) : ∃ x : Puncture p, x ∉ U i := by
    by_contra! h'
    exact hn ⟨{i},countable_singleton i,fun x _ => mem_iUnion₂.mpr ⟨i,rfl,h' x⟩⟩
  choose x hxo using hx
  haveI : Nonempty ι := by
    by_contra he
    exact hn ⟨∅,countable_empty,fun y hy => by
      obtain ⟨i,_⟩ := mem_iUnion.mp (cov hy)
      exact (he ⟨i⟩).elim⟩
  let V (i : ι) := (Subtype.val : Puncture p → X) '' U i
  have vo : ∀ i, IsOpen (V i) := fun i =>
    isOpen_compl_singleton.isOpenMap_subtype_val _ (op i)
  have lim : Tendsto (fun i => (x i).val) atTop (𝓝 p) := by
    apply tendsto_nhds.mpr
    intro W hw hp
    have hc : Wᶜ ⊆ ⋃ i, V i := by
      intro y hy
      have hyp : y ≠ p := by rintro rfl; exact hy hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (mem_univ (⟨y,hyp⟩ : Puncture p)))
      exact mem_iUnion.mpr ⟨i,_,hi,rfl⟩
    obtain ⟨i,hi⟩ := hw.isClosed_compl.isCompact.elim_directed_cover V vo hc
      (fun a b => ⟨max a b,image_mono (mon (le_max_left _ _)),image_mono (mon (le_max_right _ _))⟩)
    refine eventually_atTop.mpr ⟨i,?_⟩
    intro j hj
    by_contra hW
    obtain ⟨y,hy,he⟩ := hi (show (x j).val ∈ Wᶜ from hW)
    exact hxo j (mon hj (show x j ∈ U i from (Subtype.ext he : y = x j) ▸ hy))
  obtain ⟨t,ht,htc⟩ := h _ (fun i => (x i).property) lim
  apply hn
  refine ⟨t,ht,?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hy)
  obtain ⟨j,hj,hij⟩ := htc i
  exact mem_iUnion₂.mpr ⟨j,hj,mon hij hi⟩

theorem puncture_ll_iff [CompactSpace X] [T2Space X] (p : X) :
    LL (Puncture p) ↔ NoLongApproach p :=
  ⟨noLong_of_ll, ll_of_noLong⟩

theorem puncture_lindelof_iff [CompactSpace X] [T2Space X] (p : X) :
    LindelofSpace (Puncture p) ↔ IsGδ ({p} : Set X) := by
  rw [← isLindelof_iff_LindelofSpace]
  constructor
  · intro h
    have aux (x : Puncture p) : ∃ U V : Set X,
        IsOpen U ∧ IsOpen V ∧ x.val ∈ U ∧ p ∈ V ∧ Disjoint U V :=
      t2_separation x.property
    choose U V hu hv hx hp hd using aux
    obtain ⟨t,ht,hc⟩ := h.elim_countable_subcover U hu
      (fun x hy => mem_iUnion.mpr ⟨⟨x,hy⟩,hx ⟨x,hy⟩⟩)
    have he : ({p} : Set X) = ⋂ i ∈ t, V i := by
      refine Subset.antisymm (singleton_subset_iff.mpr (mem_iInter₂.mpr (fun i _ => hp i))) ?_
      intro x hy
      by_contra hn
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hc hn)
      exact disjoint_left.mp (hd i) hx' (mem_iInter₂.mp hy i hi)
    rw [he]
    exact IsGδ.biInter_of_isOpen ht (fun i _ => hv i)
  · intro hg
    obtain ⟨U,hu,he⟩ := isGδ_iff_eq_iInter_nat.mp hg
    rw [he, compl_iInter]
    exact isLindelof_iUnion fun i => (hu i).isClosed_compl.isCompact.isLindelof

/-! ## Question 20 in its printed form -/

/-- The p-space condition, witnessed in a compactification in the same universe.
For each point, the intersection of its stars must miss the remainder. -/
def PSpace (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K)
    (e : Y → K), IsEmbedding e ∧ DenseRange e ∧
    ∃ B : ℕ → Set (Set K), (∀ n, ∀ U ∈ B n, IsOpen U) ∧
      (∀ n, range e ⊆ ⋃₀ B n) ∧
      ∀ y, (⋂ n, ⋃₀ {U ∈ B n | e y ∈ U}) ⊆ range e

theorem puncture_pSpace [CompactSpace X] [T2Space X] {p : X}
    (hg : ¬ IsGδ ({p} : Set X)) : PSpace (Puncture p) := by
  let e : Puncture p → X := Subtype.val
  have hr : range e = {p}ᶜ := Subtype.range_val
  have hd : DenseRange e := by
    intro x
    rw [hr]
    by_cases h : x = p
    · subst x
      apply mem_closure_iff.mpr
      intro W hw hp
      by_contra hn
      have he : W = {p} := Subset.antisymm
        (fun y hy => by by_contra h'; exact hn ⟨y,hy,h'⟩) (singleton_subset_iff.mpr hp)
      exact hg (he ▸ hw.isGδ)
    · exact subset_closure h
  refine ⟨X, inferInstance, inferInstance, inferInstance, e, IsEmbedding.subtypeVal, hd,
    fun _ => {range e}, ?_, ?_, ?_⟩
  · rintro _ _ (rfl : _ = range e)
    rw [hr]
    exact isOpen_compl_singleton
  · intro n
    exact fun x hx => ⟨_,rfl,hx⟩
  · intro y x hx
    obtain ⟨U,hu,hxU⟩ := mem_iInter.mp hx 0
    exact (show U = range e from hu.1) ▸ hxU

/-- Both product conclusions fail given the compactum from Kunen's theorem. -/
theorem problem20_reduction [CompactSpace X] [T2Space X] (p : X)
    (h : NoLongApproach p) (hg : ¬ IsGδ ({p} : Set X)) :
    LL (Puncture p) ∧ PSpace (Puncture p) ∧
    ¬ LindelofSpace (Puncture p × Puncture p) ∧
    ¬ LindelofSpace (ℕ → Puncture p) := by
  have hn := mt (puncture_lindelof_iff p).mp hg
  refine ⟨ll_of_noLong h, puncture_pSpace hg, ?_, ?_⟩
  · intro hL
    exact hn (LindelofSpace.of_continuous_surjective continuous_fst
      (fun y => ⟨(y,y),rfl⟩))
  · intro hL
    exact hn (LindelofSpace.of_continuous_surjective (continuous_apply (0 : ℕ))
      (fun y => ⟨fun _ => y,rfl⟩))

end TopologyII.LinearlyLindelof

#print axioms TopologyII.LinearlyLindelof.problem1_criterion
#print axioms TopologyII.LinearlyLindelof.puncture_ll_iff
#print axioms TopologyII.LinearlyLindelof.puncture_lindelof_iff
#print axioms TopologyII.LinearlyLindelof.problem20_reduction

#print axioms TopologyII.LinearlyLindelof.problem3_discrete_tightness

#print axioms TopologyII.LinearlyLindelof.problem5_separable
#print axioms TopologyII.LinearlyLindelof.problem6_regular
