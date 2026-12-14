import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith

/-! Chapter 36. A criterion for orbits using simultaneous finite metric tests. -/
noncomputable section
namespace Nadler
open Set Topology

abbrev Scale := {r : ℝ // 0 < r}
variable {X : Type} [MetricSpace X]

def Bounds (a b : X) (v w : X × X) (d e : Scale) : Prop :=
  (dist a b < d.val → dist v.1 w.1 ≤ e.val) ∧
  (dist a b < d.val → dist v.2 w.2 ≤ e.val) ∧
  (dist v.1 b < d.val → dist a w.2 ≤ e.val) ∧
  (dist a w.2 < d.val → dist v.1 b ≤ e.val)

/-- For each finite sample and list of requested accuracies, choose two points
per sample point. Only the positive scale assignment persists between tests. -/
def FiniteTest (D : X → X → Prop) : Prop :=
  ∃ m : Scale → Scale, ∀ (A : Finset X) (E : Finset Scale), ∃ q : A → X × X,
    (∀ a : A, ∀ b, D a.val b → (q a).1 = b) ∧
    ∀ a b : A, ∀ e ∈ E, Bounds a.val b.val (q a) (q b) (m e) e

private def patch (D : X → X → Prop) (m : Scale → Scale)
    (I : Finset X × Finset Scale) : Set (X → X × X) :=
  {q | (∀ a : I.1, ∀ b, D a.val b → (q a).1 = b) ∧
    ∀ a b : I.1, ∀ e : I.2, Bounds a.val b.val (q a) (q b) (m e) e}

private theorem closed_all {Z : Type} [TopologicalSpace Z] {ι : Sort*}
    (P : ι → Z → Prop) (h : ∀ i, IsClosed {z | P i z}) :
    IsClosed {z | ∀ i, P i z} := by
  rw [setOf_forall]
  exact isClosed_iInter h

private theorem patch_closed (D : X → X → Prop) (m : Scale → Scale)
    (I : Finset X × Finset Scale) : IsClosed (patch D m I) := by
  unfold patch
  rw [setOf_and]
  apply IsClosed.inter
  · apply closed_all
    intro a
    apply closed_all
    intro b
    apply closed_all
    intro _
    exact isClosed_eq (continuous_apply a.val).fst continuous_const
  · apply closed_all
    intro a
    apply closed_all
    intro b
    apply closed_all
    intro e
    unfold Bounds
    simp only [setOf_and]
    exact (isClosed_imp (isOpen_lt continuous_const continuous_const)
      (isClosed_le ((continuous_apply a.val).fst.dist (continuous_apply b.val).fst)
        continuous_const)).inter
      ((isClosed_imp (isOpen_lt continuous_const continuous_const)
        (isClosed_le ((continuous_apply a.val).snd.dist (continuous_apply b.val).snd)
          continuous_const)).inter
        ((isClosed_imp (isOpen_lt ((continuous_apply a.val).fst.dist continuous_const)
          continuous_const) (isClosed_le (continuous_const.dist (continuous_apply b.val).snd)
            continuous_const)).inter
          (isClosed_imp (isOpen_lt (continuous_const.dist (continuous_apply b.val).snd)
            continuous_const) (isClosed_le ((continuous_apply a.val).fst.dist continuous_const)
              continuous_const))))

variable [CompactSpace X]

private theorem globalize {D : X → X → Prop} (ht : FiniteTest D) :
    ∃ (m : Scale → Scale) (q : X → X × X),
      (∀ a b, D a b → (q a).1 = b) ∧
      ∀ a b e, Bounds a b (q a) (q b) (m e) e := by
  classical
  obtain ⟨m,hm⟩ := ht
  have hh : (univ ∩ ⋂ I, patch D m I).Nonempty := by
    refine isCompact_univ.inter_iInter_nonempty _ (patch_closed D m) ?_
    intro J
    let A := J.biUnion Prod.fst
    let E := J.biUnion Prod.snd
    obtain ⟨q,hq,hb⟩ := hm A E
    let Q (a : X) := if h : a ∈ A then q ⟨a,h⟩ else (a,a)
    refine ⟨Q,mem_univ _,mem_iInter₂.mpr ?_⟩
    intro I hI
    have hA : I.1 ⊆ A := Finset.subset_biUnion_of_mem Prod.fst hI
    have hE : I.2 ⊆ E := Finset.subset_biUnion_of_mem Prod.snd hI
    constructor
    · intro a b hd
      simp only [Q,dif_pos (hA a.property)]
      exact hq ⟨a.val,hA a.property⟩ b hd
    · intro a b e
      simp only [Q,dif_pos (hA a.property),dif_pos (hA b.property)]
      exact hb ⟨a.val,hA a.property⟩ ⟨b.val,hA b.property⟩ e.val (hE e.property)
  obtain ⟨q,_,hq⟩ := hh
  refine ⟨m,q,?_,?_⟩
  · intro a b hd
    exact (mem_iInter.mp hq ({a},∅)).1 ⟨a,by simp⟩ b hd
  · intro a b e
    exact (mem_iInter.mp hq ({a,b},{e})).2 ⟨a,by simp⟩ ⟨b,by simp⟩ ⟨e,by simp⟩

omit [CompactSpace X] in
private theorem metric_zero {x y : X} (h : ∀ e : Scale, dist x y ≤ e.val) : x = y := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro r hr
  rw [zero_add]
  exact h ⟨r,hr⟩

theorem finiteTest_iff (D : X → X → Prop) :
    FiniteTest D ↔ ∃ f : X ≃ₜ X, ∀ a b, D a b → f a = b := by
  constructor
  · intro ht
    obtain ⟨m,q,hq,hb⟩ := globalize ht
    let f (x : X) := (q x).1
    let g (x : X) := (q x).2
    have li : Function.LeftInverse g f := by
      intro x
      symm
      exact metric_zero fun e => (hb x (f x) e).2.2.1
        (by change dist (f x) (f x) < _; rw [dist_self]; exact (m e).property)
    have ri : Function.RightInverse g f := by
      intro x
      exact metric_zero fun e => (hb (g x) x e).2.2.2
        (by change dist (g x) (g x) < _; rw [dist_self]; exact (m e).property)
    have cf : Continuous f := by
      apply Metric.continuous_iff.mpr
      intro b r hr
      let e : Scale := ⟨r/2,by linarith⟩
      exact ⟨_,(m e).property,fun a ha =>
        lt_of_le_of_lt ((hb a b e).1 ha) (show r/2 < r by linarith)⟩
    have cg : Continuous g := by
      apply Metric.continuous_iff.mpr
      intro b r hr
      let e : Scale := ⟨r/2,by linarith⟩
      exact ⟨_,(m e).property,fun a ha =>
        lt_of_le_of_lt ((hb a b e).2.1 ha) (show r/2 < r by linarith)⟩
    exact ⟨⟨⟨f,g,li,ri⟩,cf,cg⟩,hq⟩
  · rintro ⟨f,hf⟩
    have hu := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous)
    have hv := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.symm.continuous)
    choose d hd hd' using fun e : Scale => hu e.val e.property
    choose k hk hk' using fun e : Scale => hv e.val e.property
    let m (e : Scale) : Scale := ⟨min (d e) (k e),lt_min (hd e) (hk e)⟩
    refine ⟨m,fun A E => ⟨fun a => (f a,f.symm a),fun a => hf _,?_⟩⟩
    intro a b e _
    refine ⟨fun h => (hd' e (lt_of_lt_of_le h (min_le_left _ _))).le,
      fun h => (hk' e (lt_of_lt_of_le h (min_le_right _ _))).le,?_,?_⟩
    · intro h
      have hh := (hk' e (lt_of_lt_of_le h (min_le_right _ _))).le
      simpa using hh
    · intro h
      have hh := (hd' e (lt_of_lt_of_le h (min_le_left _ _))).le
      simpa using hh

def Move (x y : X) : Prop := ∃ f : X ≃ₜ X, f x = y

def IsOrbit (R : Set X) : Prop := ∃ x : X, R = {y | Move x y}

/-- Problem 3.6 in the equivalent remainder-orbit formulation. -/
theorem problem36 (R : Set X) : IsOrbit R ↔
    ∃ x : X, ∀ y, y ∈ R ↔ FiniteTest (fun a b => a = x ∧ b = y) := by
  have he (x y : X) : Move x y ↔ FiniteTest (fun a b => a = x ∧ b = y) := by
    rw [finiteTest_iff]
    constructor
    · rintro ⟨f,hf⟩
      exact ⟨f,by rintro _ _ ⟨rfl,rfl⟩; exact hf⟩
    · rintro ⟨f,hf⟩
      exact ⟨f,hf x y ⟨rfl,rfl⟩⟩
  simp only [← he]
  exact exists_congr fun x => Set.ext_iff

/-- Two-point homogeneity at p in Nadler's fixed-point convention. -/
def TwoAt (p : X) : Prop := ∀ x y, x ≠ p → y ≠ p → ∃ f : X ≃ₜ X, f p = p ∧ f x = y

def PointTest (p : X) : Prop := ∀ x y, x ≠ p → y ≠ p →
  FiniteTest (fun a b => (a = p ∧ b = p) ∨ (a = x ∧ b = y))

theorem problem39 (p : X) : TwoAt p ↔ PointTest p := by
  simp only [PointTest,TwoAt,finiteTest_iff]
  constructor
  · intro h x y hx hy
    obtain ⟨f,hp,hf⟩ := h x y hx hy
    refine ⟨f,?_⟩
    rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact hp
    · exact hf
  · intro h x y hx hy
    obtain ⟨f,hf⟩ := h x y hx hy
    exact ⟨f,hf p p (Or.inl ⟨rfl,rfl⟩),hf x y (Or.inr ⟨rfl,rfl⟩)⟩

def Cut (p : X) : Prop := ¬ IsPreconnected ({p}ᶜ : Set X)

def TwoOrbits (X : Type) [MetricSpace X] : Prop :=
  ∃ a b : X, ¬ Move a b ∧ ∀ x, Move a x ∨ Move b x

omit [CompactSpace X] in
theorem unique_cut_fixed (p : X) (hp : ∀ x, Cut x ↔ x = p) (f : X ≃ₜ X) : f p = p := by
  apply (hp _).mp
  intro hc
  apply (hp p).mpr rfl
  have hi := IsPreconnected.image hc _ f.symm.continuous.continuousOn
  rwa [f.symm.image_compl,image_singleton,f.symm_apply_apply] at hi

/-- Problem 3.8. No assumption on diameters or number of components. -/
theorem problem38 [Nontrivial X] (p : X) (hp : ∀ x, Cut x ↔ x = p) :
    TwoOrbits X ↔ PointTest p := by
  rw [← problem39]
  have fixed := unique_cut_fixed p hp
  have hfrom (a : X) (h : Move a p) : a = p := by
    obtain ⟨f,hf⟩ := h
    exact f.injective (hf.trans (fixed f).symm)
  have hto (a : X) (h : Move p a) : a = p := by
    obtain ⟨f,hf⟩ := h
    exact hf.symm.trans (fixed f)
  constructor
  · rintro ⟨a,b,_,hc⟩
    have common : ∃ t, ∀ x, x ≠ p → Move t x := by
      rcases hc p with ha | hb
      · rw [hfrom a ha] at hc
        exact ⟨b,fun x hx => (hc x).resolve_left (fun h => hx (hto x h))⟩
      · rw [hfrom b hb] at hc
        exact ⟨a,fun x hx => (hc x).resolve_right (fun h => hx (hto x h))⟩
    obtain ⟨t,ht⟩ := common
    intro x y hx hy
    obtain ⟨f,hf⟩ := ht x hx
    obtain ⟨g,hg⟩ := ht y hy
    exact ⟨f.symm.trans g,fixed _,by simp [← hf,hg]⟩
  · intro h
    obtain ⟨b,hb⟩ := exists_ne p
    refine ⟨p,b,fun hm => hb (hto b hm),fun x => ?_⟩
    by_cases hx : x = p
    · exact Or.inl ⟨Homeomorph.refl X,hx.symm⟩
    obtain ⟨f,_,hf⟩ := h b x hb hx
    exact Or.inr ⟨f,hf⟩

#print axioms finiteTest_iff
#print axioms problem36
#print axioms problem38
#print axioms problem39

def HasOrbits (n : ℕ) (X : Type) [MetricSpace X] : Prop :=
  ∃ x : Fin n → X, (∀ i j, Move (x i) (x j) → i = j) ∧ ∀ y, ∃ i, Move (x i) y

def Match (x y : X) := FiniteTest (fun a b => a = x ∧ b = y)

theorem match_iff (x y : X) : Match x y ↔ Move x y := by
  rw [Match,finiteTest_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,h x y ⟨rfl,rfl⟩⟩
  · rintro ⟨f,h⟩
    exact ⟨f,by rintro _ _ ⟨rfl,rfl⟩; exact h⟩

/-- Applies also to the compact metric hyperspaces in Problem 5.11. -/
theorem orbit_count (n : ℕ) : HasOrbits n X ↔
    ∃ x : Fin n → X, (∀ i j, Match (x i) (x j) → i = j) ∧ ∀ y, ∃ i, Match (x i) y := by
  simp only [HasOrbits,match_iff]

#print axioms orbit_count
end Nadler
