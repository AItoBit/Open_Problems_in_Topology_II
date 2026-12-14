import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Chapter 34 — indecomposable continua

The parameter space P is arbitrary. No existence or uniqueness theorem
for the pseudo-arc is assumed as an axiom. We distinguish Lewis's connected
families of maps from the potentially narrower compact connected families.
-/

open Set Function Topology TopologicalSpace

namespace LewisContinua

universe u v
variable {P : Type u} [TopologicalSpace P] {X : Type v} [TopologicalSpace X]

/-- A negative answer to Q22, for the compact-open topology. -/
def RigidFamilies (P : Type u) [TopologicalSpace P] : Prop :=
  ∀ S : Set C(P, P), IsPreconnected S →
    S.Subsingleton ∨ ∀ f ∈ S, ∀ x y, f x = f y

/-- Only compact connected parameter sets are tested here. -/
def RigidCompactFamilies (P : Type u) [TopologicalSpace P] : Prop :=
  ∀ S : Set C(P, P), IsCompact S → IsPreconnected S →
    S.Subsingleton ∨ ∀ f ∈ S, ∀ x y, f x = f y

theorem RigidFamilies.compact (h : RigidFamilies P) : RigidCompactFamilies P :=
  fun S _ hs => h S hs

/-- A map on a product ignores one variable. -/
def Splits (f : C(X × P, P)) : Prop :=
  (∀ x y p, f (x,p) = f (y,p)) ∨ (∀ x p q, f (x,p) = f (x,q))

theorem split_of_range {f : C(X × P, P)}
    (h : (range f.curry).Subsingleton ∨ ∀ g ∈ range f.curry, ∀ x y, g x = g y) :
    Splits f := by
  rcases h with h | h
  · exact Or.inl fun x y p =>
      DFunLike.congr_fun (h (mem_range_self x) (mem_range_self y)) p
  · exact Or.inr fun x => h _ (mem_range_self x)

theorem split [CompactSpace X] [PreconnectedSpace X] (h : RigidCompactFamilies P)
    (f : C(X × P, P)) : Splits f :=
  split_of_range (h _ (isCompact_range f.curry.continuous)
    (isPreconnected_range f.curry.continuous))

/-- The converse uses the whole connected family as parameter space. -/
theorem rigidity_iff [LocallyCompactSpace P] :
    RigidFamilies P ↔ ∀ (T : Set C(P, P)) (_ : PreconnectedSpace T)
      (f : C(T × P, P)), Splits f := by
  constructor
  · intro T' T _ f
    exact split_of_range (T' _ (isPreconnected_range f.curry.continuous))
  intro h S hs
  haveI := isPreconnected_iff_preconnectedSpace.mp hs
  let f : C(S × P, P) := ⟨fun z => z.1.val z.2,
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd⟩
  rcases h S inferInstance f with h1 | h2
  · left
    intro g hg k hk
    exact ContinuousMap.ext fun p => h1 ⟨g,hg⟩ ⟨k,hk⟩ p
  · exact Or.inr fun g hg => h2 ⟨g,hg⟩

def FixedPointProperty (P : Type u) [TopologicalSpace P] : Prop :=
  ∀ f : C(P,P), ∃ x, f x = x

/-- A sufficient condition for a negative answer to Q14. -/
theorem product_fixed_point [ConnectedSpace P] [CompactSpace X] [ConnectedSpace X]
    (hp : FixedPointProperty P) (hx : FixedPointProperty X)
    (hr : RigidCompactFamilies P) : FixedPointProperty (X × P) := by
  intro F
  let g : C(X × P, P) := ⟨fun z => (F z).2, F.continuous.snd⟩
  rcases split hr g with h | h
  · obtain ⟨a⟩ := ‹ConnectedSpace X›.toNonempty
    obtain ⟨p, hp⟩ := hp (g.curry a)
    obtain ⟨x, hx⟩ := hx ⟨fun x => (F (x,p)).1,
      F.continuous.fst.comp (Continuous.prodMk_left _)⟩
    exact ⟨(x,p), Prod.ext hx ((h x a p).trans hp)⟩
  · obtain ⟨a⟩ := ‹ConnectedSpace P›.toNonempty
    let k : C(X, P) := ⟨fun x => g (x,a), g.continuous.comp (Continuous.prodMk_left _)⟩
    obtain ⟨x, hx⟩ := hx ⟨fun x => (F (x,k x)).1,
      F.continuous.fst.comp (continuous_id.prodMk k.continuous)⟩
    exact ⟨(x,k x), Prod.ext hx (h x (k x) a)⟩

/-- Q19 obstruction. The parameter space is placed first. -/
theorem no_pseudo_contraction [Nontrivial P] [CompactSpace X] [ConnectedSpace X]
    (h : RigidCompactFamilies P) (f : C(X × P, P)) (a b : X) (p : P)
    (ha : ∀ x, f (a,x) = x) (hb : ∀ x, f (b,x) = p) : False := by
  obtain ⟨x, hx⟩ := exists_ne p
  rcases split h f with h | h
  · exact hx ((ha x).symm.trans ((h a b x).trans (hb x)))
  · exact hx ((ha x).symm.trans ((h a x p).trans (ha p)))

/-- Q20. A map into the diagonal is represented by its common coordinate. -/
theorem diagonal_retraction [CompactSpace P] [ConnectedSpace P]
    (h : RigidCompactFamilies P) (f : C(P × P, P)) (hd : ∀ x, f (x,x) = x) :
    (∀ x y, f (x,y) = x) ∨ (∀ x y, f (x,y) = y) := by
  rcases split h f with h | h
  · exact Or.inr fun x y => (h x y y).trans (hd y)
  · exact Or.inl fun x y => (h x y x).trans (hd x)

/-- Q21 follows from a negative answer to Q22. The group has the
subspace topology in C(P,P), as for a compact Hausdorff domain. -/
theorem homeomorphisms_disconnected [Nontrivial P] (h : RigidFamilies P) :
    IsTotallyDisconnected {g : C(P, P) | IsHomeomorph g} := by
  intro S hs hc
  rcases h S hc with ht | ht
  · exact ht
  intro g hg f _
  obtain ⟨a, b, hab⟩ := exists_pair_ne P
  exact (hab ((show IsHomeomorph g from hs hg).injective (ht g hg a b))).elim

/-- Q24 in its unrestricted cardinality reading. -/
abbrev LargeGroup (P : Type u) := (P → P) → Equiv.Perm Bool

/-- Even a faithful action by arbitrary selfmaps is impossible. -/
theorem no_injection (P : Type u) (f : LargeGroup P → P → P) : ¬ Injective f := by
  classical
  let e := fun (S : Set (P → P)) (g : P → P) =>
    if g ∈ S then Equiv.swap false true else (1 : Equiv.Perm Bool)
  have he : Injective e := by
    intro A B h
    ext g
    have hh := congrArg (fun q : Equiv.Perm Bool => q false) (congrFun h g)
    by_cases ha : g ∈ A <;> by_cases hb : g ∈ B <;> simp_all [e]
  exact fun hf => cantor_injective _ (hf.comp he)

theorem no_faithful_action (P : Type u) [SMul (LargeGroup P) P] :
    ¬ FaithfulSMul (LargeGroup P) P := by
  intro h
  exact no_injection P (fun g x => g • x)
    (fun _ _ he => FaithfulSMul.eq_of_smul_eq_smul (congrFun he))

/-- Compactness turns clopen separation into a clopen basis. -/
theorem clopen_basis [CompactSpace X]
    (h : ∀ x y : X, x ≠ y → ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ y ∉ U) :
    IsTopologicalBasis {U : Set X | IsClopen U} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun U (hU : IsClopen U) => hU.isOpen)
  intro x V hx hv
  choose U hu hxu hyu using fun y : (Vᶜ : Set X) => h x y.val (by
    intro e
    exact y.property (e ▸ hx))
  obtain ⟨D, hd⟩ := hv.isClosed_compl.isCompact.elim_finite_subcover
    (fun y => (U y)ᶜ) (fun y => (hu y).isClosed.isOpen_compl)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, hyu ⟨y,hy⟩⟩)
  refine ⟨⋂ y ∈ D, U y, isClopen_biInter_finset (fun y _ => hu y),
    mem_iInter₂.mpr (fun y _ => hxu y), ?_⟩
  intro z hz
  by_contra hn
  obtain ⟨y, hm, hy⟩ := mem_iUnion₂.mp (hd hn)
  exact hy (mem_iInter₂.mp hz y hm)

theorem large_compact_group (P : Type u) :
    ∃ _ : TopologicalSpace (LargeGroup P), T2Space (LargeGroup P) ∧
      CompactSpace (LargeGroup P) ∧ IsTopologicalGroup (LargeGroup P) ∧
      IsTopologicalBasis {U : Set (LargeGroup P) | IsClopen U} := by
  letI : TopologicalSpace (Equiv.Perm Bool) := ⊥
  haveI : DiscreteTopology (Equiv.Perm Bool) := ⟨rfl⟩
  haveI : ContinuousMul (Equiv.Perm Bool) := ⟨continuous_of_discreteTopology⟩
  haveI : ContinuousInv (Equiv.Perm Bool) := ⟨continuous_of_discreteTopology⟩
  haveI : IsTopologicalGroup (Equiv.Perm Bool) := ⟨⟩
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, clopen_basis ?_⟩
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  exact ⟨(fun g => g i) ⁻¹' {x i},
    (isClopen_discrete _).preimage (continuous_apply i), rfl, fun he => hi he.symm⟩

/-- Q25. The standard odd-period construction in any monoid. -/
theorem odd_period_root {G : Type*} [Monoid G] {g : G} {n : ℕ} (h : g^(2*n+1) = 1) :
    ∃ f : G, f * f = g := by
  refine ⟨g^(n+1), ?_⟩
  rw [← pow_add, show n+1+(n+1) = 2*n+1+1 by omega, pow_succ, h, one_mul]

/-- A subcontinuum in the compact Hausdorff setting of the last section. -/
def Cont (K : Set P) : Prop := IsCompact K ∧ IsConnected K

def Indecomposable (K : Set P) : Prop :=
  ∀ A B : Set P, Cont A → Cont B → K = A ∪ B → K = A ∨ K = B

def HI (P : Type u) [TopologicalSpace P] : Prop :=
  ∀ K : Set P, Cont K → Indecomposable K

/-- The order characterization of hereditary indecomposability. -/
theorem nested_of_HI (h : HI P) {A B : Set P} (ha : Cont A) (hb : Cont B)
    (hi : (A ∩ B).Nonempty) : A ⊆ B ∨ B ⊆ A := by
  have hc : Cont (A ∪ B) := ⟨ha.1.union hb.1, IsConnected.union hi ha.2 hb.2⟩
  rcases h _ hc A B ha hb rfl with he | he
  · exact Or.inr ((show B ⊆ A ∪ B from subset_union_right).trans_eq he)
  · exact Or.inl ((show A ⊆ A ∪ B from subset_union_left).trans_eq he)

theorem HI_of_nested [T2Space P]
    (h : ∀ A B : Set P, Cont A → Cont B → (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A) :
    HI P := by
  intro K hk A B ha hb he
  have hi : (A ∩ B).Nonempty := by
    have hc := isPreconnected_closed_iff.mp hk.2.2
    rw [he] at hc
    exact (hc A B ha.1.isClosed hb.1.isClosed Subset.rfl
      (ha.2.1.mono fun _ hx => ⟨Or.inl hx, hx⟩)
      (hb.2.1.mono fun _ hx => ⟨Or.inr hx, hx⟩)).mono inter_subset_right
  rcases h A B ha hb hi with hl | hr
  · exact Or.inr (he.trans (union_eq_self_of_subset_left hl))
  · exact Or.inl (he.trans (union_eq_self_of_subset_right hr))

/-- A proper subcontinuum of an HI compact Hausdorff continuum has
empty interior. The proof uses clopen neighbourhoods of a component
inside the complement of the interior. -/
theorem no_interior [CompactSpace P] [T2Space P] [ConnectedSpace P] (h : HI P)
    {K : Set P} (hk : Cont K) (hp : K ≠ univ) : ¬ (interior K).Nonempty := by
  rintro ⟨x, hx⟩
  let L := (interior K)ᶜ
  have hL : IsClosed L := isOpen_interior.isClosed_compl
  haveI : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).mp hp
  let p : L := ⟨y, fun hm => hy (interior_subset hm)⟩
  let C := (Subtype.val : L → P) '' connectedComponent p
  have hc : Cont C := ⟨isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  have hd : (Subtype.val ⁻¹' K : Set L) ∩ connectedComponent p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    rcases nested_of_HI h hk hc ⟨z.val, hz.1, z, hz.2, rfl⟩ with hl | hr
    · obtain ⟨w, _, he⟩ := hl (interior_subset hx)
      exact w.property (he.symm ▸ hx)
    exact hy (hr ⟨p, mem_connectedComponent, rfl⟩)
  rw [connectedComponent_eq_iInter_isClopen] at hd
  let I := {U : Set L // IsClopen U ∧ p ∈ U}
  obtain ⟨d, hdis⟩ := (hk.1.isClosed.preimage
    (continuous_subtype_val (p := fun z => z ∈ L))).isCompact.elim_finite_subfamily_closed
    (fun U : I => U.val) (fun U => U.property.1.isClosed) hd
  let W := ⋂ U ∈ d, U.val
  have hw : IsClopen W := isClopen_biInter_finset fun U _ => U.property.1
  have hwp : p ∈ W := mem_iInter₂.mpr fun U _ => U.property.2
  obtain ⟨V, hv, he⟩ := isOpen_induced_iff.mp hw.isOpen
  have hw' : IsOpen ((Subtype.val : L → P) '' W) := by
    have eq : (Subtype.val : L → P) '' W = V ∩ Kᶜ := by
      ext z
      constructor
      · rintro ⟨w, hm, rfl⟩
        exact ⟨show w ∈ Subtype.val ⁻¹' V by rw [he]; exact hm,
          fun hmk => (disjoint_iff_inter_eq_empty.mpr hdis).le_bot ⟨hmk, hm⟩⟩
      · intro hz
        let w : L := ⟨z, fun hm => hz.2 (interior_subset hm)⟩
        exact ⟨w, he ▸ (show w ∈ Subtype.val ⁻¹' V from hz.1), rfl⟩
    rw [eq]
    exact hv.inter hk.1.isClosed.isOpen_compl
  have hu := (show IsClopen ((Subtype.val : L → P) '' W) from
    ⟨hL.isClosedMap_subtype_val W hw.isClosed, hw'⟩).eq_univ ⟨y, p, hwp, rfl⟩
  obtain ⟨w, _, he⟩ := (show x ∈ (Subtype.val : L → P) '' W by rw [hu]; trivial)
  exact w.property (he.symm ▸ hx)

/-- The composant of x is the union of all proper subcontinua through x. -/
def composant (x : P) : Set P :=
  {y | ∃ K : Set P, Cont K ∧ K ≠ univ ∧ x ∈ K ∧ y ∈ K}

/-- A one-composant HI continuum must contain each countable subset in
one proper subcontinuum. The Baire property holds for compact Hausdorff spaces. -/
theorem countable_bounded [CompactSpace P] [T2Space P] [ConnectedSpace P] [BaireSpace P]
    (h : HI P) {x : P} (hc : composant x = univ) {D : Set P} (hd : D.Countable) :
    ∃ K : Set P, Cont K ∧ K ≠ univ ∧ D ⊆ K := by
  haveI : Countable D := hd.to_subtype
  choose K hk hp hx hy using fun y : D =>
    (show y.val ∈ composant x by rw [hc]; trivial)
  have hn : (⋃ y, K y) ≠ univ := by
    intro he
    obtain ⟨y, hi⟩ := nonempty_interior_of_iUnion_of_closed
      (fun y => (hk y).1.isClosed) he
    exact no_interior h (hk y) (hp y) hi
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).mp hn
  obtain ⟨A, ha, hp', hx', hz'⟩ := (show z ∈ composant x by rw [hc]; trivial)
  refine ⟨A, ha, hp', ?_⟩
  intro y hm
  rcases nested_of_HI h (hk ⟨y, hm⟩) ha ⟨x, hx _, hx'⟩ with hl | hr
  · exact hl (hy ⟨y, hm⟩)
  exact (hz (mem_iUnion.mpr ⟨⟨y, hm⟩, hr hz'⟩)).elim

theorem q36_nonseparable [CompactSpace P] [T2Space P] [ConnectedSpace P] [BaireSpace P]
    (h : HI P) {x : P} (hc : composant x = univ) : ¬ SeparableSpace P := by
  intro hs
  obtain ⟨D, hd, hD⟩ := exists_countable_dense P
  obtain ⟨K, hk, hp, hsub⟩ := countable_bounded h hc hd
  exact hp (eq_univ_of_subset (closure_minimal hsub hk.1.isClosed) hD.closure_eq)

theorem q25_odd_period {h : P → P} (hh : IsHomeomorph h) {n : ℕ}
    (hp : h^[2*n+1] = id) : ∃ g : P → P, IsHomeomorph g ∧ g ∘ g = h := by
  have hi : ∀ i, IsHomeomorph h^[i] := by
    intro i
    induction i with
    | zero => exact (Homeomorph.refl P).isHomeomorph
    | succ i ih => exact ih.comp hh
  refine ⟨_, hi (n+1), ?_⟩
  rw [← iterate_add, show n+1+(n+1) = (2*n+1).succ by omega, iterate_succ, hp, id_comp]

omit [TopologicalSpace P] in
/-- Every solution of Q25 commutes with the map it squares to. -/
theorem root_commutes {h g : P → P} (he : g ∘ g = h) : g ∘ h = h ∘ g := by
  rw [← he]
  rfl

/-- Q16 and Q32. A continuous retraction realizes its target exactly as
a fixed point set. -/
theorem retraction_fixed_set {K : Set P} (r : C(P,P)) (h : ∀ x, r x ∈ K)
    (hid : ∀ x ∈ K, r x = x) : {x | r x = x} = K := by
  ext x
  exact ⟨fun (he : r x = x) => he ▸ h x, hid x⟩

/-- Q37–38. Membership in a common proper subcontinuum is transitive
under indecomposability, with no hereditary hypothesis. -/
theorem composant_trans (h : Indecomposable (univ : Set P)) {x y z : P}
    (hy : y ∈ composant x) (hz : z ∈ composant y) : z ∈ composant x := by
  obtain ⟨A, ha, hp, hx, hy⟩ := hy
  obtain ⟨B, hb, hq, hy', hz⟩ := hz
  refine ⟨A ∪ B, ⟨ha.1.union hb.1, IsConnected.union ⟨y,hy,hy'⟩ ha.2 hb.2⟩, ?_,
    Or.inl hx, Or.inr hz⟩
  intro he
  exact (h A B ha hb he.symm).elim (fun h => hp h.symm) (fun h => hq h.symm)

theorem composant_equivalence [Nontrivial P] (h : Indecomposable (univ : Set P)) :
    Equivalence (fun x y : P => y ∈ composant x) := by
  constructor
  · intro x
    obtain ⟨y, hy⟩ := exists_ne x
    have hn : ({x} : Set P) ≠ univ := fun he =>
      hy (mem_singleton_iff.mp (he.symm ▸ (mem_univ y) : y ∈ ({x} : Set P)))
    exact ⟨{x}, ⟨isCompact_singleton, isConnected_singleton⟩, hn, rfl, rfl⟩
  · rintro x y ⟨A, ha, hp, hx, hy⟩
    exact ⟨A, ha, hp, hy, hx⟩
  · exact composant_trans h

end LewisContinua
