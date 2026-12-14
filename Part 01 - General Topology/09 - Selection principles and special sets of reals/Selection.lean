import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Constructions

/-!
# Selection principles, Chapter 9

Problem 6.2 asks for Fσ heredity of S₁(Γ, Ω) and Sfin(Γ, Ω).
The proof uses ambient extensions along an increasing closed exhaustion.
Families are sets of sets, so repeating one member never counts as infinitely many.
-/

open Set

namespace TopologyII.Selection

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Every member of a cover is open and proper. -/
def ProperOpen (U : Set (Set X)) : Prop :=
  ∀ V ∈ U, IsOpen V ∧ V ≠ univ

structure Gamma (U : Set (Set X)) : Prop where
  proper : ProperOpen U
  infinite : U.Infinite
  misses : ∀ x : X, {V ∈ U | x ∉ V}.Finite

structure Omega (U : Set (Set X)) : Prop where
  proper : ProperOpen U
  covers : ∀ K : Set X, K.Finite → ∃ V ∈ U, K ⊆ V

def SOne (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, Gamma (U n)) →
    ∃ f : ℕ → Set X, (∀ n, f n ∈ U n) ∧ Omega (range f)

def SFin (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, Gamma (U n)) →
    ∃ F : ℕ → Set (Set X), (∀ n, (F n).Finite ∧ F n ⊆ U n) ∧ Omega (⋃ n, F n)

def FSigma (A : Set X) : Prop :=
  ∃ D : ℕ → Set X, (∀ n, IsClosed (D n)) ∧ A = ⋃ n, D n

/-- Selectors can be finite or single-valued. -/
def Size {α : Type u} (single : Bool) (F : Set α) : Prop :=
  F.Finite ∧ (single = true → ∃ a : α, F = {a})

def Picks (single : Bool) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, Gamma (U n)) →
    ∃ F : ℕ → Set (Set X), (∀ n, Size single (F n) ∧ F n ⊆ U n) ∧ Omega (⋃ n, F n)

theorem picks_one : Picks true X ↔ SOne X := by
  constructor
  · intro h U hU
    obtain ⟨F,hF,om⟩ := h U hU
    choose f hf using fun n => (hF n).1.2 rfl
    refine ⟨f, fun n => (hF n).2 (by rw [hf]; exact mem_singleton _), ?_⟩
    have eq : range f = ⋃ n, F n := by
      ext x
      simp only [mem_range, mem_iUnion, hf, mem_singleton_iff, eq_comm]
    rwa [eq]
  · intro h U hU
    obtain ⟨f,hf,om⟩ := h U hU
    refine ⟨fun n => {f n}, fun n =>
      ⟨⟨finite_singleton _,fun _ => ⟨_,rfl⟩⟩, singleton_subset_iff.mpr (hf n)⟩, ?_⟩
    simpa using om

theorem picks_fin : Picks false X ↔ SFin X := by
  simp [Picks, Size, SFin]

theorem Gamma.omega {U : Set (Set X)} (h : Gamma U) : Omega U := by
  refine ⟨h.proper, ?_⟩
  intro K hK
  have fin : (⋃ x ∈ K, {V ∈ U | x ∉ V}).Finite := hK.biUnion fun x _ => h.misses x
  obtain ⟨V,hV,hnot⟩ := h.infinite.exists_notMem_finite fin
  refine ⟨V,hV,fun x hx => ?_⟩
  by_contra hn
  exact hnot (mem_iUnion₂.mpr ⟨x,hx,hV,hn⟩)

/-- Each finite family of proper sets can be defeated by one finite set. -/
private theorem escape {U : Set (Set X)} (hp : ProperOpen U) (hf : U.Finite) :
    ∃ K : Set X, K.Finite ∧ ∀ V ∈ U, ¬ K ⊆ V := by
  have h : ∀ V : U, ∃ x : X, x ∉ V.val := by
    intro V
    by_contra hn
    exact (hp _ V.property).2 (eq_univ_of_forall (fun x => by
      by_contra hh
      exact hn ⟨x,hh⟩))
  choose f miss using h
  letI : Finite U := hf
  exact ⟨range f, finite_range f, fun V hV sub =>
    miss ⟨V,hV⟩ (sub (mem_range_self (⟨V,hV⟩ : U)))⟩

theorem Omega.infinite {U : Set (Set X)} (h : Omega U) : U.Infinite := by
  intro fin
  obtain ⟨K,hK,avoid⟩ := escape h.proper fin
  obtain ⟨V,hV,sub⟩ := h.covers K hK
  exact avoid V hV sub

/-- The selected union still covers every finite set after any finite prefix. -/
theorem Omega.tail {F : ℕ → Set (Set X)} (h : Omega (⋃ n, F n))
    (hf : ∀ n, (F n).Finite) (N : ℕ) {K : Set X} (hK : K.Finite) :
    ∃ n ≥ N, ∃ V ∈ F n, K ⊆ V := by
  let U := ⋃ i ∈ {n : ℕ | n < N}, F i
  have sub : U ⊆ ⋃ n, F n := by
    intro V hV
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hV
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨L,hL,avoid⟩ := escape (U := U) (fun V hV => h.proper V (sub hV))
    ((finite_lt_nat N).biUnion fun i _ => hf i)
  obtain ⟨V,hV,hsub⟩ := h.covers _ (hK.union hL)
  obtain ⟨n,hn⟩ := mem_iUnion.mp hV
  refine ⟨n, ?_, V,hn,subset_union_left.trans hsub⟩
  exact le_of_not_gt fun hlt =>
    avoid V (mem_iUnion₂.mpr ⟨n,hlt,hn⟩) (subset_union_right.trans hsub)

private theorem exhaustion {A : Set X} (hA : FSigma A) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ (∀ n, C n ⊆ A) ∧
      ∀ K : Set A, K.Finite → ∃ N, ∀ n ≥ N, Subtype.val '' K ⊆ C n := by
  obtain ⟨D,hD,eq⟩ := hA
  let C := fun n => ⋃ i ∈ {i : ℕ | i ≤ n}, D i
  refine ⟨C, fun n => (finite_le_nat n).isClosed_biUnion (fun i _ => hD i), ?_, ?_⟩
  · intro n x hx
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
    rw [eq]
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro K hK
    have ex : ∀ a : A, ∃ n, a.val ∈ D n :=
      fun a => mem_iUnion.mp (show a.val ∈ ⋃ n, D n by rw [← eq]; exact a.property)
    choose j hj using ex
    obtain ⟨N,hN⟩ := (hK.image j).bddAbove
    refine ⟨N, fun n hn => ?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact mem_iUnion₂.mpr ⟨j a, le_trans (hN (mem_image_of_mem j ha)) hn, hj a⟩

/-- Outside C, the extension covers every point. Inside C it agrees with V. -/
def extend {A : Set X} (C : Set X) (V : Set A) : Set X :=
  Cᶜ ∪ Subtype.val '' V

theorem extend_open {A C : Set X} (hC : IsClosed C) (sub : C ⊆ A)
    {V : Set A} (op : IsOpen V) : IsOpen (extend C V) := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp op
  have eq : extend C (Subtype.val ⁻¹' O : Set A) = Cᶜ ∪ O := by
    ext x
    constructor
    · rintro (hx|⟨y,hy,rfl⟩)
      · exact Or.inl hx
      · exact Or.inr hy
    · rintro (hx|hx)
      · exact Or.inl hx
      · by_cases hc : x ∈ C
        · exact Or.inr ⟨⟨x,sub hc⟩,hx,rfl⟩
        · exact Or.inl hc
  rw [eq]
  exact hC.isOpen_compl.union hO

omit [TopologicalSpace X] in
theorem recover {A C : Set X} {K V : Set A} (hC : Subtype.val '' K ⊆ C)
    (hV : Subtype.val '' K ⊆ extend C V) : K ⊆ V := by
  intro a ha
  rcases hV (mem_image_of_mem _ ha) with out | ⟨b,hb,eq⟩
  · exact (out (hC (mem_image_of_mem _ ha))).elim
  · exact (Subtype.ext eq : b = a) ▸ hb

theorem extend_gamma {A C : Set X} (hC : IsClosed C) (sub : C ⊆ A)
    {U : Set (Set A)} (h : Gamma U) (hne : univ ∉ extend C '' U) :
    Gamma (extend C '' U) := by
  have hp : ProperOpen (extend C '' U) := by
    rintro _ ⟨V,hV,rfl⟩
    exact ⟨extend_open hC sub (h.proper V hV).1,
      fun eq => hne (eq ▸ (mem_image_of_mem (extend C) hV))⟩
  have ho : Omega (extend C '' U) := by
    refine ⟨hp, ?_⟩
    intro K hK
    have fin : (Subtype.val ⁻¹' K : Set A).Finite :=
      hK.preimage Subtype.val_injective.injOn
    obtain ⟨V,hV,hsub⟩ := h.omega.covers _ fin
    refine ⟨_,mem_image_of_mem (extend C) hV, fun x hx => ?_⟩
    by_cases hc : x ∈ C
    · exact Or.inr ⟨⟨x,sub hc⟩,hsub (show (⟨x,sub hc⟩ : A) ∈ Subtype.val ⁻¹' K from hx),rfl⟩
    · exact Or.inl hc
  refine ⟨hp,ho.infinite,?_⟩
  intro x
  by_cases hc : x ∈ C
  · apply ((h.misses ⟨x, sub hc⟩).image (extend C)).subset
    rintro _ ⟨⟨V,hV,rfl⟩,hn⟩
    exact ⟨V,⟨hV,fun hx => hn (Or.inr ⟨⟨x,sub hc⟩,hx,rfl⟩)⟩,rfl⟩
  · apply (finite_empty (α := Set X)).subset
    rintro _ ⟨⟨V,_,rfl⟩,hn⟩
    exact (hn (Or.inl hc)).elim

private theorem lift_picks {α β : Type u} {f : α → β} {U : Set α} {s : Bool}
    {B : Set β} (size : Size s B) (sub : B ⊆ f '' U) :
    ∃ T : Set α, Size s T ∧ T ⊆ U ∧ B ⊆ f '' T := by
  have ex : ∀ b : B, ∃ a ∈ U, f a = b.val := fun b => sub b.property
  choose k hk eq using ex
  letI : Finite B := size.1
  refine ⟨range k, ⟨finite_range k, ?_⟩, range_subset_iff.mpr hk,
    fun b hb => ⟨_,mem_range_self (⟨b,hb⟩ : B),eq _⟩⟩
  intro hs
  obtain ⟨b,hb⟩ := size.2 hs
  let p : B := ⟨b,by rw [hb]; exact mem_singleton _⟩
  refine ⟨k p, Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_range_self p))⟩
  rintro _ ⟨q,rfl⟩
  have he : q = p := by
    apply Subtype.ext
    have hq := q.property
    simp only [hb, mem_singleton_iff] at hq
    exact hq
  rw [he]
  exact mem_singleton _

private theorem picked_open {U F : ℕ → Set (Set X)}
    (hU : ∀ n, Gamma (U n)) (sub : ∀ n, F n ⊆ U n) : ProperOpen (⋃ n, F n) := by
  intro V hV
  obtain ⟨n,hn⟩ := mem_iUnion.mp hV
  exact (hU n).proper _ (sub n hn)

/-- Both selection principles pass to countable unions of closed subspaces.
The selection hypothesis concerns the ambient space only. -/
theorem Picks.fsigma {s : Bool} (h : Picks s X) {A : Set X} (hA : FSigma A) :
    Picks s A := by
  classical
  intro U hU
  obtain ⟨C,cl,sub,exh⟩ := exhaustion hA
  let D := fun n => extend (C n) '' U n
  by_cases often : ∀ N, ∃ n ≥ N, univ ∈ D n
  · have pick : ∀ n, ∃ V ∈ U n, univ ∈ D n → extend (C n) V = univ := by
      intro n
      by_cases good : univ ∈ D n
      · obtain ⟨V,hV,eq⟩ := good
        exact ⟨V,hV,fun _ => eq⟩
      · obtain ⟨V,hV⟩ := (hU n).infinite.nonempty
        exact ⟨V,hV,fun hbad => (good hbad).elim⟩
    choose f hf hit using pick
    have hs : ∀ n, {f n} ⊆ U n := fun n => singleton_subset_iff.mpr (hf n)
    refine ⟨fun n => {f n},fun n =>
      ⟨⟨finite_singleton _,fun _ => ⟨_,rfl⟩⟩,hs n⟩, picked_open hU hs, ?_⟩
    intro K hK
    obtain ⟨N,hN⟩ := exh K hK
    obtain ⟨n,hn,hall⟩ := often N
    exact ⟨f n,mem_iUnion.mpr ⟨n,mem_singleton _⟩,
      recover (hN n hn) (by rw [hit n hall]; exact subset_univ _)⟩
  · push_neg at often
    obtain ⟨N,hN⟩ := often
    let j := fun n => max n N
    have gamma : ∀ n, Gamma (D (j n)) := fun n =>
      extend_gamma (cl _) (sub _) (hU _) (hN _ (le_max_right _ _))
    obtain ⟨F,hF,om⟩ := h (fun n => D (j n)) gamma
    have pick : ∀ n, ∃ T : Set (Set A), Size s T ∧ T ⊆ U n ∧
        (N ≤ n → F n ⊆ extend (C n) '' T) := by
      intro n
      by_cases hn : N ≤ n
      · have cover : F n ⊆ D n := by
          have hsub := (hF n).2
          rwa [show j n = n from max_eq_left hn] at hsub
        obtain ⟨T,sz,st,img⟩ := lift_picks (hF n).1 cover
        exact ⟨T,sz,st,fun _ => img⟩
      · obtain ⟨V,hV⟩ := (hU n).infinite.nonempty
        exact ⟨{V},⟨finite_singleton _,fun _ => ⟨_,rfl⟩⟩, singleton_subset_iff.mpr hV,
          fun hbad => (hn hbad).elim⟩
    choose G sz incl lift using pick
    refine ⟨G,fun n => ⟨sz n, incl n⟩,picked_open hU incl,?_⟩
    intro K hK
    obtain ⟨M,hM⟩ := exh K hK
    obtain ⟨n,hn,V,hV,hsub⟩ :=
      om.tail (fun i => (hF i).1.1) (max M N) (hK.image Subtype.val)
    obtain ⟨W,hW,rfl⟩ := lift n ((le_max_right _ _).trans hn) hV
    exact ⟨W,mem_iUnion.mpr ⟨n,hW⟩,
      recover (hM n ((le_max_left _ _).trans hn)) hsub⟩

/-- Problem 6.2, margin 237. -/
theorem sfin_fsigma (h : SFin X) {A : Set X} (hA : FSigma A) : SFin A :=
  picks_fin.mp ((picks_fin.mpr h).fsigma hA)

/-- Problem 6.2, margin 238. -/
theorem sone_fsigma (h : SOne X) {A : Set X} (hA : FSigma A) : SOne A :=
  picks_one.mp ((picks_one.mpr h).fsigma hA)

end TopologyII.Selection

#print axioms TopologyII.Selection.picks_one
#print axioms TopologyII.Selection.picks_fin
#print axioms TopologyII.Selection.Gamma.omega
#print axioms TopologyII.Selection.Omega.infinite
#print axioms TopologyII.Selection.Omega.tail
#print axioms TopologyII.Selection.extend_open
#print axioms TopologyII.Selection.recover
#print axioms TopologyII.Selection.extend_gamma
#print axioms TopologyII.Selection.Picks.fsigma
#print axioms TopologyII.Selection.sfin_fsigma
#print axioms TopologyII.Selection.sone_fsigma
