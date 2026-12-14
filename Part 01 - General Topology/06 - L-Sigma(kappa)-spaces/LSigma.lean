import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Data.Set.Card

/-!
# Okunev, Chapter 6, Problem 15 (margin 146)

Formalization of the Alexandroff duplicate construction of Casarrubias Segura,
Okunev and Paniagua Ramírez, *Some results on LΣ(κ)-spaces*, Theorems 3.1–3.2.
We code points by two binary sequences instead of a real number.
-/

open Set Topology TopologicalSpace

namespace LSigma

universe u v w

/-- Upper semicontinuity of a multivalued map. Empty values are allowed. -/
def USC {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] (p : M → Set X) : Prop :=
  ∀ U, IsOpen U → IsOpen {m | p m ⊆ U}

/-- The conditions on the map in an LΣ(≤ω) presentation. For a subspace,
weight at most ω means exactly that its topology is second countable. -/
structure Presentation {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (p : M → Set X) : Prop where
  usc : USC p
  covers : ∀ x, ∃ m, x ∈ p m
  compact : ∀ m, IsCompact (p m)
  small : ∀ m, SecondCountableTopology (p m)

/-- The parameter of a presentation is regular T₁ and second countable,
equivalently metrizable and second countable. The input space itself need
only be Hausdorff for the duplicate construction. -/
def AtMostOmega (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type v) (_ : TopologicalSpace M), T3Space M ∧ SecondCountableTopology M ∧
    ∃ p : M → Set X, Presentation p

/-- Same property with a compact parameter. -/
def KAtMostOmega (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (M : Type v) (_ : TopologicalSpace M), T3Space M ∧ SecondCountableTopology M ∧
    CompactSpace M ∧ ∃ p : M → Set X, Presentation p

/-- A separate type keeps the duplicate topology distinct from the product topology. -/
structure Duplicate (X : Type u) where
  point : X
  layer : Bool

namespace Duplicate

variable {X : Type u} [TopologicalSpace X]

def base (x : X) : Duplicate X := ⟨x, false⟩
def tip (x : X) : Duplicate X := ⟨x, true⟩

/-- The upper layer is isolated. At a lower point x take both layers of
an open neighborhood of x and delete the single upper point over x. -/
instance : TopologicalSpace (Duplicate X) where
  IsOpen U := ∀ x, base x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∀ y ∈ V, base y ∈ U ∧ (y ≠ x → tip y ∈ U)
  isOpen_univ := fun _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ =>
    ⟨mem_univ _, fun _ => mem_univ _⟩⟩
  isOpen_inter := by
    intro S T hS hT x hx
    obtain ⟨V, hV, hxV, h⟩ := hS x hx.1
    obtain ⟨W, hW, hxW, k⟩ := hT x hx.2
    exact ⟨V ∩ W, hV.inter hW, ⟨hxV, hxW⟩, fun y hy =>
      ⟨⟨(h y hy.1).1, (k y hy.2).1⟩, fun e => ⟨(h y hy.1).2 e, (k y hy.2).2 e⟩⟩⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxu⟩ := hx
    obtain ⟨V, hV, hxV, h⟩ := hS U hU x hxu
    exact ⟨V, hV, hxV, fun y hy =>
      ⟨⟨U, hU, (h y hy).1⟩, fun e => ⟨U, hU, (h y hy).2 e⟩⟩⟩

theorem isOpen_iff {U : Set (Duplicate X)} : IsOpen U ↔
    ∀ x, base x ∈ U → ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, base y ∈ U ∧ (y ≠ x → tip y ∈ U) := Iff.rfl

theorem continuous_point : Continuous (point : Duplicate X → X) := by
  refine continuous_def.mpr fun U hU => isOpen_iff.mpr fun x hx => ?_
  exact ⟨U, hU, hx, fun y hy => ⟨hy, fun _ => hy⟩⟩

theorem continuous_base : Continuous (base : X → Duplicate X) := by
  refine continuous_def.mpr fun U hU => isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨V, hV, hxV, h⟩ := isOpen_iff.mp hU x hx
  exact ⟨V, fun y hy => (h y hy).1, hV, hxV⟩

theorem tips_open (S : Set X) : IsOpen (tip '' S) := by
  refine isOpen_iff.mpr fun x hx => ?_
  obtain ⟨y, _, h⟩ := hx
  cases h

instance [T1Space X] : T1Space (Duplicate X) where
  t1 := by
    rintro ⟨x, b⟩
    refine isOpen_compl_iff.mp (isOpen_iff.mpr fun y hy => ?_)
    by_cases h : y = x
    · subst y
      refine ⟨univ, isOpen_univ, mem_univ _, fun z _ => ⟨?_, ?_⟩⟩
      · intro he
        have hzx : z = x := congrArg point (show base z = ⟨x, b⟩ from he)
        subst z
        exact hy he
      · exact fun hz he => hz (congrArg point (show tip z = ⟨x, b⟩ from he))
    · refine ⟨{x}ᶜ, isOpen_compl_singleton, h, fun z hz => ⟨?_, ?_⟩⟩
      · exact fun he => hz (congrArg point (show base z = ⟨x, b⟩ from he))
      · exact fun _ he => hz (congrArg point (show tip z = ⟨x, b⟩ from he))

/-- Lift the whole lower copy of K, but only one possible upper point. -/
def liftSet {C : Type*} (j : X → C) (K : Set X) (t : C) : Set (Duplicate X) :=
  base '' K ∪ tip '' {x ∈ K | j x = t}

omit [TopologicalSpace X] in
theorem point_mem {C : Type*} {j : X → C} {K : Set X} {t : C} {d : Duplicate X}
    (hd : d ∈ liftSet j K t) : d.point ∈ K := by
  rcases hd with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact hx
  · exact hx.1

theorem compact_liftSet {C : Type*} {j : X → C} (hj : Function.Injective j)
    {K : Set X} (hK : IsCompact K) (t : C) : IsCompact (liftSet j K t) := by
  have hs : {x ∈ K | j x = t}.Subsingleton := fun _ hx _ hy => hj (hx.2.trans hy.2.symm)
  exact (hK.image continuous_base).union (hs.image tip).finite.isCompact

theorem small_liftSet [T2Space X] {C : Type*} {j : X → C} (hj : Function.Injective j)
    {K : Set X} (hK : IsCompact K) [SecondCountableTopology K] (t : C) :
    SecondCountableTopology (liftSet j K t) := by
  haveI : CompactSpace (liftSet j K t) := isCompact_iff_compactSpace.mp (compact_liftSet hj hK t)
  let A := {x ∈ K | j x = t}
  have hs : A.Subsingleton := fun _ hx _ hy => hj (hx.2.trans hy.2.symm)
  let f : liftSet j K t → K := fun d => ⟨d.val.point, point_mem d.property⟩
  have hf : Continuous f := (continuous_point.comp continuous_subtype_val).subtype_mk _
  let g : liftSet j K t → Bool := fun d => d.val.layer
  have hg : Continuous g := by
    rw [continuous_bool_rng true]
    have eq : g ⁻¹' {true} = Subtype.val ⁻¹' (tip '' A) := by
      ext d
      constructor
      · intro h
        change d.val.layer = true at h
        rcases d.property with ⟨y, _, he⟩ | ht
        · rw [← he] at h
          cases h
        · exact ht
      · rintro ⟨y, _, he⟩
        change d.val.layer = true
        rw [← he]
        rfl
    rw [eq]
    exact ⟨(hs.image tip).finite.isClosed.preimage continuous_subtype_val,
      (tips_open A).preimage continuous_subtype_val⟩
  have hinj : Function.Injective (fun d => (f d, g d)) := by
    intro a b h
    apply Subtype.ext
    have h₁ : a.val.point = b.val.point := congrArg Subtype.val (Prod.mk.inj h).1
    have h₂ : a.val.layer = b.val.layer := (Prod.mk.inj h).2
    exact congrArg₂ Duplicate.mk h₁ h₂
  exact ((hf.prodMk hg).isClosedEmbedding hinj).isEmbedding.secondCountableTopology

/-- For a fixed lifted compact set in an open U, there is one open
neighborhood of K and an open neighborhood of its code that suffice to
stay inside U. Only finitely many codes need to be avoided. -/
theorem tube {C : Type*} [TopologicalSpace C] [T1Space C] {j : X → C}
    {K : Set X} (hK : IsCompact K) {t : C} {U : Set (Duplicate X)} (hU : IsOpen U)
    (h : liftSet j K t ⊆ U) :
    ∃ V : Set X, ∃ T : Set C, IsOpen V ∧ IsOpen T ∧ K ⊆ V ∧ t ∈ T ∧
      ∀ L ⊆ V, ∀ s ∈ T, liftSet j L s ⊆ U := by
  classical
  have H (x : K) := isOpen_iff.mp hU x.val (h (Or.inl ⟨x.val, x.property, rfl⟩))
  choose W hw hwx hwsub using H
  have cov : K ⊆ ⋃ x : K, W x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hwx ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover W hw cov
  let B : K → Set C := fun x => if tip x.val ∈ U then univ else {j x.val}ᶜ
  have oB (x : K) : IsOpen (B x) := by
    unfold B
    split
    · exact isOpen_univ
    · exact isOpen_compl_singleton
  refine ⟨⋃ x ∈ F, W x, ⋂ x ∈ F, B x, isOpen_iUnion (fun x =>
    isOpen_iUnion fun _ => hw x), isOpen_biInter_finset (fun x _ => oB x), hF, ?_, ?_⟩
  · refine mem_iInter₂.mpr fun x _ => ?_
    unfold B
    split
    · exact mem_univ _
    · rename_i hbad
      intro he
      exact hbad (h (Or.inr ⟨x.val, ⟨x.property, (show t = j x.val from he).symm⟩, rfl⟩))
  · intro L hL s hs d hd
    rcases hd with ⟨y, hy, rfl⟩ | ⟨y, ⟨hy, hys⟩, rfl⟩
    · obtain ⟨x, _, hyx⟩ := mem_iUnion₂.mp (hL hy)
      exact (hwsub x y hyx).1
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hL hy)
      by_cases hxy : y = x.val
      · subst y
        by_contra ht
        have hmem : s ∈ B x := mem_iInter₂.mp hs x hx
        rw [show B x = {j x.val}ᶜ from if_neg ht] at hmem
        exact hmem hys.symm
      · exact (hwsub x y hyx).2 hxy

/-- No continuity of the point coding j is needed. -/
theorem lift_presentation [T2Space X] {M C : Type*} [TopologicalSpace M]
    [TopologicalSpace C] [T1Space C] {p : M → Set X} (hp : Presentation p)
    {j : X → C} (hj : Function.Injective j) :
    Presentation (fun z : M × C => liftSet j (p z.1) z.2) where
  usc := by
    intro U hU
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro ⟨m, t⟩ h
    obtain ⟨V, T, hV, hT, hm, ht, hsub⟩ := tube (j := j) (t := t) (hp.compact m) hU h
    exact ⟨{n | p n ⊆ V} ×ˢ T, fun z hz => hsub (p z.1) hz.1 z.2 hz.2,
      (hp.usc V hV).prod hT, hm, ht⟩
  covers := by
    rintro ⟨x, b⟩
    obtain ⟨m, hx⟩ := hp.covers x
    refine ⟨(m, j x), ?_⟩
    cases b
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, rfl⟩, rfl⟩
  compact := fun z => compact_liftSet hj (hp.compact z.1) z.2
  small := by
    intro z
    haveI := hp.small z.1
    exact small_liftSet hj (hp.compact z.1) z.2

end Duplicate

/-- Code a point by the basic open sets that contain it. -/
theorem binary_code (A : Type*) [TopologicalSpace A] [T1Space A] [SecondCountableTopology A] :
    ∃ f : A → ℕ → Bool, Function.Injective f := by
  classical
  let P (x : A) (n : ℕ) := ∃ B : countableBasis A, Encodable.encode B = n ∧ x ∈ B.val
  refine ⟨fun x n => decide (P x n), ?_⟩
  intro x y he
  by_contra hxy
  obtain ⟨V, hV, hx, hy⟩ := (isBasis_countableBasis A).exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set A) from hxy) isOpen_compl_singleton
  let B : countableBasis A := ⟨V, hV⟩
  have hx' : P x (Encodable.encode B) := ⟨B, rfl, hx⟩
  have hy' : P y (Encodable.encode B) := by
    apply of_decide_eq_true
    exact (congrFun he (Encodable.encode B)).symm.trans (decide_eq_true hx')
  obtain ⟨D, hD, hDy⟩ := hy'
  have e : D = B := Encodable.encode_injective hD
  rw [e] at hDy
  exact hy hDy rfl

abbrev Codes := (ℕ → Bool) × (ℕ → Bool)

/-- Pair a code for a chosen parameter with a code for the point inside its fiber. -/
theorem Presentation.codes {M X : Type*} [TopologicalSpace M] [T1Space M]
    [SecondCountableTopology M] [TopologicalSpace X] [T1Space X]
    {p : M → Set X} (hp : Presentation p) : ∃ j : X → Codes, Function.Injective j := by
  obtain ⟨a, ha⟩ := binary_code M
  have h (m : M) : ∃ f : (p m) → ℕ → Bool, Function.Injective f := by
    haveI := hp.small m
    exact binary_code (p m)
  choose b hb using h
  choose r hr using hp.covers
  refine ⟨fun x => (a (r x), b (r x) ⟨x, hr x⟩), ?_⟩
  intro x y he
  have eq : r x = r y := ha (Prod.mk.inj he).1
  have aux (m n : M) (e : m = n) (u : p m) (v : p n) (h : b m u = b n v) :
      u.val = v.val := by
    subst n
    exact congrArg Subtype.val (hb m h)
  exact aux _ _ eq ⟨x, hr x⟩ ⟨y, hr y⟩ (Prod.mk.inj he).2

/-- Okunev Problem 15, with the universe of the parameter unchanged. -/
theorem alexandroff_duplicate {X : Type u} [TopologicalSpace X] [T2Space X]
    (h : AtMostOmega.{u,v} X) : AtMostOmega.{u,v} (Duplicate X) := by
  obtain ⟨M, tM, hM, sM, p, hp⟩ := h
  obtain ⟨j, hj⟩ := hp.codes
  exact ⟨M × Codes, inferInstance, inferInstance, inferInstance, _,
    Duplicate.lift_presentation hp hj⟩

/-- The compact-parameter version, Theorem 3.2 of the same paper. -/
theorem compact_parameter_duplicate {X : Type u} [TopologicalSpace X] [T2Space X]
    (h : KAtMostOmega.{u,v} X) : KAtMostOmega.{u,v} (Duplicate X) := by
  obtain ⟨M, tM, hM, sM, cM, p, hp⟩ := h
  obtain ⟨j, hj⟩ := hp.codes
  exact ⟨M × Codes, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Duplicate.lift_presentation hp hj⟩

/-! ## Problem 11 (margin 142)

A variant of Okunev and Hernández Rendón, Theorem 9 (2010).
A countable dense subset of the parameter subspace meeting A replaces
the transfinite recursive construction of their second case.
-/

/-- A single uniform bound, as distinct from merely finite fibers. -/
def FiniteBound {M X : Type*} (p : M → Set X) (n : ℕ) : Prop :=
  ∀ m, (p m).Finite ∧ (p m).ncard ≤ n

/-- Countable tightness in the closure formulation. -/
def CountableTightness (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, ∀ x ∈ closure A, ∃ B ⊆ A, B.Countable ∧ x ∈ closure B

/-- In fact the ambient closure point need not lie in the image. -/
theorem thin_closure {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (n : ℕ) {M : Type v} [TopologicalSpace M] [SecondCountableTopology M]
    {p : M → Set X} (hp : USC p) (hbound : FiniteBound p n)
    (A : Set X) (hA : ∀ a ∈ A, ∃ m, a ∈ p m) (x : X) (hx : x ∈ closure A) :
    ∃ B ⊆ A, B.Countable ∧ x ∈ closure B := by
  induction n generalizing M A with
  | zero =>
    obtain ⟨a, _, ha⟩ := mem_closure_iff.mp hx univ isOpen_univ (mem_univ _)
    obtain ⟨m, hm⟩ := hA a ha
    exact False.elim ((Nat.not_lt_of_ge (hbound m).2)
      ((ncard_pos (hbound m).1).mpr ⟨a, hm⟩))
  | succ n ih =>
    let S := {m | (p m ∩ A).Nonempty}
    have hit (s : S) : ∃ a : X, a ∈ p s.val ∧ a ∈ A := s.property
    choose f hf using hit
    obtain ⟨D, hc, hd⟩ := exists_countable_dense S
    let B := f '' D
    by_cases h : x ∈ closure B
    · exact ⟨B, image_subset_iff.mpr (fun d _ => (hf d).2), hc.image _, h⟩
    obtain ⟨P, hxP, hP, hsub⟩ :=
      exists_mem_nhds_isClosed_subset (isClosed_closure.isOpen_compl.mem_nhds h)
    let q : S → Set X := fun s => p s.val ∩ P
    have usc : USC q := by
      intro U hU
      have eq : {s | q s ⊆ U} = Subtype.val ⁻¹' {m | p m ⊆ U ∪ Pᶜ} := by
        ext s
        constructor
        · intro hs a ha
          by_cases haP : a ∈ P
          · exact Or.inl (hs ⟨ha, haP⟩)
          · exact Or.inr haP
        · intro hs a ha
          exact (hs ha.1).resolve_right (fun hnp => hnp ha.2)
      rw [eq]
      exact (hp _ (hU.union hP.isOpen_compl)).preimage continuous_subtype_val
    have bound : FiniteBound q n := by
      intro s
      refine ⟨(hbound s.val).1.inter_of_left P,
        Nat.le_of_lt_succ (lt_of_lt_of_le (ncard_lt_ncard ?_ (hbound s.val).1)
          (hbound s.val).2)⟩
      refine ⟨inter_subset_left, fun hfull => ?_⟩
      have hu : IsOpen {s : S | p s.val ⊆ (closure B)ᶜ} :=
        (hp _ isClosed_closure.isOpen_compl).preimage continuous_subtype_val
      obtain ⟨d, hgood, hdD⟩ := hd.inter_open_nonempty _ hu
        ⟨s, fun a ha => hsub (hfull ha).2⟩
      exact hgood (hf d).1 (subset_closure ⟨d, hdD, rfl⟩)
    have hAP : x ∈ closure (A ∩ P) := by
      refine mem_closure_iff_nhds.mpr fun V hV => ?_
      obtain ⟨a, ⟨haV, haP⟩, ha⟩ :=
        mem_closure_iff_nhds.mp hx (V ∩ P) (Filter.inter_mem hV hxP)
      exact ⟨a, haV, ha, haP⟩
    have cov : ∀ a ∈ A ∩ P, ∃ s, a ∈ q s := by
      intro a ha
      obtain ⟨m, hm⟩ := hA a ha.1
      exact ⟨⟨m, a, hm, ha.1⟩, hm, ha.2⟩
    obtain ⟨C, hC, hcC, hxC⟩ := ih usc bound (A ∩ P) cov hAP
    exact ⟨C, hC.trans inter_subset_left, hcC, hxC⟩

/-- No uniformly finite upper semicontinuous image of a second-countable
space can have uncountable tightness when its target is regular. -/
theorem finite_bound_countable_tightness {X : Type u} [TopologicalSpace X] [RegularSpace X]
    {M : Type v} [TopologicalSpace M] [SecondCountableTopology M] {p : M → Set X}
    (hp : USC p) (cov : ∀ x, ∃ m, x ∈ p m) {n : ℕ} (hbound : FiniteBound p n) :
    CountableTightness X :=
  fun A => thin_closure n hp hbound A (fun x _ => cov x)

/-! ## Problems 4 and 5 (135 and 136)

We give the countable pseudocharacter argument directly. Maximize the size
of the intersection of all fibers through a point, then transport the
resulting countable separating family by the group difference map.
-/

def CountableNetwork (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧
    ∀ x : X, ∀ U, IsOpen U → x ∈ U → ∃ F ∈ N, x ∈ F ∧ F ⊆ U

section Network
variable {X : Type u} [TopologicalSpace X] [T3Space X]
  {M : Type v} [TopologicalSpace M] [SecondCountableTopology M]
  {p : M → Set X} {n : ℕ}

/-- A countable family of closed sets between fibers and their neighborhoods. -/
theorem closed_network (hp : USC p) (hb : FiniteBound p n) :
    ∃ N : Set (Set X), N.Countable ∧ (∀ F ∈ N, IsClosed F) ∧
      ∀ m : M, ∀ U, IsOpen U → p m ⊆ U → ∃ F ∈ N, p m ⊆ F ∧ F ⊆ U := by
  let f : Set M → Set X := fun V => closure (⋃ z ∈ V, p z)
  refine ⟨f '' countableBasis M, (countable_countableBasis M).image _, ?_, ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact isClosed_closure
  · intro m U hU h
    obtain ⟨V, hV, hm, hc⟩ := (hb m).1.isCompact.exists_isOpen_closure_subset
      (hU.mem_nhdsSet.mpr h)
    obtain ⟨B, hB, hmb, hBV⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
      (show m ∈ {z | p z ⊆ V} from hm) (hp V hV)
    refine ⟨f B, ⟨B, hB, rfl⟩, fun x hx => subset_closure (mem_biUnion hmb hx),
      (closure_mono ?_).trans hc⟩
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
    exact hBV hz hxz

omit [T3Space X] in
theorem finite_fiber_lindelof (hp : USC p) (hb : FiniteBound p n)
    (cov : ∀ x, ∃ m, x ∈ p m) (W : X → Set X) (ho : ∀ x, IsOpen (W x))
    (hw : ∀ x, x ∈ W x) : ∃ D : Set X, D.Countable ∧ ∀ x, ∃ y ∈ D, x ∈ W y := by
  have H (m : M) := (hb m).1.isCompact.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x, hw x⟩)
  choose F hF using H
  let V (m : M) := {z | p z ⊆ ⋃ x ∈ F m, W x}
  have vo (m : M) : IsOpen (V m) := hp _
    (isOpen_iUnion fun x => isOpen_iUnion fun _ => ho x)
  obtain ⟨S, hS, hcov⟩ := isLindelof_univ.elim_countable_subcover V vo
    (fun m _ => mem_iUnion.mpr ⟨m, hF m⟩)
  refine ⟨⋃ m ∈ S, (F m : Set X), hS.biUnion (fun m _ => (F m).finite_toSet.countable), ?_⟩
  intro x
  obtain ⟨m, hx⟩ := cov x
  obtain ⟨z, hz, hm⟩ := mem_iUnion₂.mp (hcov (mem_univ m))
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hm hx)
  exact ⟨y, mem_biUnion hz hy, hxy⟩

theorem separating_point [Nonempty X] (hp : USC p) (hb : FiniteBound p n)
    (cov : ∀ x, ∃ m, x ∈ p m) :
    ∃ x : X, ∃ T : Set (Set X), T.Countable ∧
      (∀ U ∈ T, IsOpen U ∧ x ∈ U) ∧ (∀ y ≠ x, ∃ U ∈ T, y ∉ U) := by
  classical
  obtain ⟨N, hc, hclosed, hnet⟩ := closed_network hp hb
  let S (x : X) := {y | ∀ m, x ∈ p m → y ∈ p m}
  have hf (x : X) : (S x).Finite ∧ (S x).ncard ≤ n := by
    obtain ⟨m, hm⟩ := cov x
    have hs : S x ⊆ p m := fun _ h => h m hm
    exact ⟨(hb m).1.subset hs, (ncard_le_ncard hs (hb m).1).trans (hb m).2⟩
  let P (k : ℕ) := ∃ x, (S x).ncard = k
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := Nat.findGreatest_spec (P := P) (hf a).2 ⟨a, rfl⟩
  let R := {F ∈ N | x ∉ F}
  let D := S x \ {x}
  refine ⟨x, (fun F : Set X => Fᶜ) '' R ∪ (fun y : X => ({y} : Set X)ᶜ) '' D,
    ((hc.mono (sep_subset _ _)).image _).union (((hf x).1.diff).countable.image _), ?_, ?_⟩
  · rintro _ (⟨F, hF, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨(hclosed F hF.1).isOpen_compl, hF.2⟩
    · exact ⟨isOpen_compl_singleton, fun h => hy.2 (show x = y from h).symm⟩
  · intro y hne
    by_cases h : y ∈ S x
    · exact ⟨{y}ᶜ, Or.inr ⟨y, ⟨h, hne⟩, rfl⟩, fun hn => hn rfl⟩
    have h' : x ∉ S y := by
      intro hy
      have hs : S x ⊆ S y := fun _ hz m hm => hz m (hy m hm)
      have hle : (S y).ncard ≤ (S x).ncard := by
        rw [hx]
        exact Nat.le_findGreatest (hf y).2 ⟨y, rfl⟩
      apply h
      rw [eq_of_subset_of_ncard_le hs hle (hf y).1]
      exact fun _ h => h
    change ¬∀ m, y ∈ p m → x ∈ p m at h'
    push_neg at h'
    obtain ⟨m, hym, hxm⟩ := h'
    obtain ⟨F, hF, hsub, hxF⟩ := hnet m {x}ᶜ isOpen_compl_singleton
      (fun z hz e => hxm ((show z = x from e) ▸ hz))
    exact ⟨Fᶜ, Or.inl ⟨F, ⟨hF, fun h => hxF h rfl⟩, rfl⟩, fun h => h (hsub hym)⟩

/-- A continuous diagonal test transports countable pseudocharacter at
one point to a countable network. -/
theorem network_of_test [Nonempty X] (hp : USC p) (hb : FiniteBound p n)
    (cov : ∀ x, ∃ m, x ∈ p m)
    (test : ∀ x : X, ∃ f : X × X → X, Continuous f ∧ ∀ a b, f (a,b) = x ↔ a = b) :
    CountableNetwork X := by
  classical
  obtain ⟨x, T, hcT, hT, hs⟩ := separating_point hp hb cov
  obtain ⟨f, hf, he⟩ := test x
  have squares (U : T) : ∃ L : Set (Set X), L.Countable ∧
      (∀ a, ∃ F ∈ L, a ∈ F) ∧ ∀ F ∈ L, IsClosed F ∧ F ×ˢ F ⊆ f ⁻¹' U.val := by
    have H (a : X) : ∃ F : Set X, a ∈ interior F ∧ IsClosed F ∧ F ×ˢ F ⊆ f ⁻¹' U.val := by
      have ha : (a, a) ∈ f ⁻¹' U.val := by
        rw [mem_preimage, (he a a).mpr rfl]
        exact (hT _ U.property).2
      obtain ⟨V, W, hV, hW, hv, hw, hsub⟩ :=
        isOpen_prod_iff.mp ((hT _ U.property).1.preimage hf) a a ha
      obtain ⟨F, hF, hcl, hfw⟩ :=
        exists_mem_nhds_isClosed_subset ((hV.inter hW).mem_nhds ⟨hv, hw⟩)
      exact ⟨F, mem_interior_iff_mem_nhds.mpr hF, hcl, fun z hz =>
        hsub ⟨(hfw hz.1).1, (hfw hz.2).2⟩⟩
    choose F hF hcl hsub using H
    obtain ⟨D, hcD, hD⟩ := finite_fiber_lindelof hp hb cov
      (fun a => interior (F a)) (fun _ => isOpen_interior) hF
    refine ⟨F '' D, hcD.image _, ?_, ?_⟩
    · intro a
      obtain ⟨b, hb', ha⟩ := hD a
      exact ⟨F b, ⟨b, hb', rfl⟩, interior_subset ha⟩
    · rintro _ ⟨a, _, rfl⟩
      exact ⟨hcl a, hsub a⟩
  choose L hcL hoL hsL using squares
  haveI : Countable T := hcT.to_subtype
  let R := ⋃ U, L U
  have hcR : R.Countable := countable_iUnion hcL
  have sep (a b : X) (hab : a ≠ b) : ∃ F ∈ R, IsClosed F ∧ a ∈ F ∧ b ∉ F := by
    obtain ⟨U, hU, hne⟩ := hs (f (a,b)) (fun h => hab ((he a b).mp h))
    obtain ⟨F, hF, ha⟩ := hoL ⟨U, hU⟩ a
    have h := hsL ⟨U, hU⟩ F hF
    exact ⟨F, mem_iUnion.mpr ⟨⟨U, hU⟩, hF⟩, h.1, ha, fun h' => hne (h.2 ⟨ha, h'⟩)⟩
  obtain ⟨N, hcN, _, hN⟩ := closed_network hp hb
  refine ⟨_, hcN.image2 (countable_setOf_finite_subset hcR)
    (fun V D => V ∩ ⋂₀ D), ?_⟩
  intro a U hU hax
  obtain ⟨m, hm⟩ := cov a
  let K := p m \ U
  have E (b : K) := sep a b.val (fun h => b.property.2 (h ▸ hax))
  choose F hF hcl hA hB using E
  haveI : Finite K := (show K.Finite from (hb m).1.diff).to_subtype
  let D := range F
  have closed : IsClosed (⋂₀ D) := by
    apply isClosed_sInter
    rintro _ ⟨b, rfl⟩
    exact hcl b
  have big : p m ⊆ U ∪ (⋂₀ D)ᶜ := by
    intro b hb'
    by_cases h : b ∈ U
    · exact Or.inl h
    · let c : K := ⟨b, hb', h⟩
      exact Or.inr fun hx => hB c (mem_sInter.mp hx (F c) ⟨c, rfl⟩)
  obtain ⟨V, hv, hv₁, hv₂⟩ := hN m _ (hU.union closed.isOpen_compl) big
  have hD : D ⊆ R := by
    rintro _ ⟨c, rfl⟩
    exact hF c
  have haD : a ∈ ⋂₀ D := by
    apply mem_sInter.mpr
    rintro _ ⟨c, rfl⟩
    exact hA c
  exact ⟨V ∩ ⋂₀ D, ⟨V, hv, D, ⟨finite_range _, hD⟩, rfl⟩, ⟨hv₁ hm, haD⟩,
    fun _ h => (hv₂ h.1).resolve_right (fun hc => hc h.2)⟩

end Network

/-- Okunev Problem 4. -/
theorem group_network {G : Type u} [Group G] [TopologicalSpace G] [T3Space G]
    [IsTopologicalGroup G] {M : Type v} [TopologicalSpace M] [SecondCountableTopology M]
    {p : M → Set G} (hp : USC p) {n : ℕ} (hb : FiniteBound p n)
    (cov : ∀ x, ∃ m, x ∈ p m) : CountableNetwork G := by
  apply network_of_test hp hb cov
  intro x
  refine ⟨fun z => z.1 * z.2⁻¹ * x, (continuous_fst.mul continuous_snd.inv).mul continuous_const,
    fun a b => ?_⟩
  change a * b⁻¹ * x = x ↔ a = b
  rw [mul_eq_right, mul_inv_eq_one]

/-- Real function separation for complete regularity. Together with T₁
this gives the Tychonoff hypothesis used in the chapter. -/
def SeparatesClosed (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U, IsOpen U → x ∈ U →
    ∃ f : X → ℝ, Continuous f ∧ f x = 0 ∧ ∀ y, y ∉ U → f y = 1

/-- Subspace topology inherited from the product of copies of ℝ. -/
abbrev Cp (X : Type*) [TopologicalSpace X] := {f : X → ℝ // Continuous f}

/-- Okunev Problem 5. The proof uses the additive diagonal test on Cp(X),
then evaluates functions from each network element. -/
theorem cp_network {X : Type u} [TopologicalSpace X] (hX : SeparatesClosed X)
    {M : Type v} [TopologicalSpace M] [SecondCountableTopology M]
    {p : M → Set (Cp X)} (hp : USC p) {n : ℕ} (hb : FiniteBound p n)
    (cov : ∀ x, ∃ m, x ∈ p m) : CountableNetwork X := by
  haveI : Nonempty (Cp X) := ⟨⟨fun _ => 0, continuous_const⟩⟩
  have hcp : CountableNetwork (Cp X) := by
    apply network_of_test hp hb cov
    intro g
    let r : Cp X × Cp X → (X → ℝ) := fun z => z.1.val - z.2.val + g.val
    have hc : Continuous r := ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).add continuous_const
    have hr (z : Cp X × Cp X) : Continuous (r z) :=
      (z.1.property.sub z.2.property).add g.property
    refine ⟨fun z => ⟨r z, hr z⟩, hc.subtype_mk _, ?_⟩
    intro a b
    rw [Subtype.ext_iff]
    change a.val - b.val + g.val = g.val ↔ a = b
    rw [add_eq_right, sub_eq_zero, Subtype.ext_iff]
  obtain ⟨N, hcN, hN⟩ := hcp
  let W (F : Set (Cp X)) := {y : X | ∀ g ∈ F, g.val y ≠ 1}
  refine ⟨W '' N, hcN.image _, ?_⟩
  intro x U hU hx
  obtain ⟨f, hf, hfx, hfU⟩ := hX x U hU hx
  have ho : IsOpen {g : Cp X | g.val x ≠ 1} :=
    isOpen_compl_singleton.preimage ((continuous_apply x).comp continuous_subtype_val)
  obtain ⟨F, hF, hfF, hsub⟩ := hN ⟨f, hf⟩ _ ho
    (show f x ≠ 1 by rw [hfx]; exact zero_ne_one)
  refine ⟨W F, ⟨F, hF, rfl⟩, fun _ hg => hsub hg, ?_⟩
  intro y hy
  exact by_contra fun h => hy ⟨f, hf⟩ hfF (hfU y h)

/-- The duplicate of a Tychonoff space is Tychonoff. The T₁ part was
proved separately. At a lower point one adjusts only the upper twin. -/
theorem duplicate_separates_closed {X : Type u} [TopologicalSpace X] [T1Space X]
    (hX : SeparatesClosed X) : SeparatesClosed (Duplicate X) := by
  classical
  open Duplicate in
    have patch (x : X) (r : ℝ) (f : X → ℝ) (hf : Continuous f) :
        Continuous (fun d : Duplicate X => if d = tip x then r else f d.point) := by
      refine continuous_def.mpr fun U hU => isOpen_iff.mpr fun a ha => ?_
      have e (b : X) : base b ≠ tip x := by intro h; cases h
      change (if base a = tip x then r else f a) ∈ U at ha
      rw [if_neg (e a)] at ha
      have sub (V : Set X) (hV : IsOpen V) (hav : a ∈ V)
          (hv : V ⊆ f ⁻¹' U) (hne : ∀ b ∈ V, b ≠ a → b ≠ x) :
          ∃ W : Set X, IsOpen W ∧ a ∈ W ∧ ∀ b ∈ W,
            base b ∈ (fun d : Duplicate X => if d = tip x then r else f d.point) ⁻¹' U ∧
            (b ≠ a → tip b ∈ (fun d : Duplicate X => if d = tip x then r else f d.point) ⁻¹' U) := by
        refine ⟨V, hV, hav, fun b hb => ⟨?_, ?_⟩⟩
        · rw [mem_preimage, if_neg (e b)]
          exact hv hb
        · intro h
          rw [mem_preimage, if_neg (show tip b ≠ tip x from
            fun he => hne b hb h (congrArg Duplicate.point he))]
          exact hv hb
      by_cases h : a = x
      · exact sub _ (hU.preimage hf) ha (Subset.refl _) (by subst a; exact fun _ _ he => he)
      · exact sub _ ((hU.preimage hf).inter isOpen_compl_singleton)
          ⟨ha, h⟩ inter_subset_left (fun _ hb _ => hb.2)
    rintro ⟨x, b⟩ U ho hx
    cases b
    · obtain ⟨V, hV, hxV, hv⟩ := isOpen_iff.mp ho x hx
      obtain ⟨f, hf, hfx, hff⟩ := hX x V hV hxV
      refine ⟨_, patch x 1 f hf, ?_, ?_⟩
      · rw [if_neg (by intro h; cases h)]
        exact hfx
      · rintro ⟨y, i⟩ hy
        split
        · rfl
        · rename_i hne
          apply hff y
          intro h
          apply hy
          cases i
          · exact (hv y h).1
          · exact (hv y h).2 (fun he => hne (congrArg tip he))
    · refine ⟨_, patch x 0 (fun _ => 1) continuous_const, if_pos rfl, ?_⟩
      intro y hy
      exact if_neg (show y ≠ tip x from fun he => hy (he.symm ▸ hx))

end LSigma

#print axioms LSigma.group_network
#print axioms LSigma.cp_network
#print axioms LSigma.finite_bound_countable_tightness
#print axioms LSigma.alexandroff_duplicate
#print axioms LSigma.compact_parameter_duplicate
#print axioms LSigma.duplicate_separates_closed
