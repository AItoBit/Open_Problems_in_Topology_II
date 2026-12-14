import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Baire.Lemmas

/-!
# Cantor set problems (Garity and Repovš, Chapter 62)

Rigidity under ambient changes of coordinates, a Baire category lemma for
low-cost covers, and full dimension of positive-volume realizations.
The geometric density argument and measure transport are in the accompanying text.
-/

open Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace TopologyII.CantorEmbeddings

variable {X : Type*} [TopologicalSpace X]

def Rigid (C : Set X) : Prop :=
  ∀ g : X ≃ₜ X, g '' C = C → ∀ x ∈ C, g x = x

theorem Rigid.image {C : Set X} (h : Rigid C) (f : X ≃ₜ X) : Rigid (f '' C) := by
  intro g same
  let k := (f.trans g).trans f.symm
  have stable : k '' C = C := by
    change (f.symm ∘ g ∘ f) '' C = C
    rw [Set.image_comp,Set.image_comp,same,← Set.image_comp]
    simp
  rintro _ ⟨x,hx,rfl⟩
  have e : f.symm (g (f x)) = x := h k stable x hx
  exact f.symm.injective (e.trans (f.symm_apply_apply x).symm)

theorem rigid_image_iff (C : Set X) (f : X ≃ₜ X) : Rigid (f '' C) ↔ Rigid C := by
  refine ⟨fun h => ?_,fun h => h.image f⟩
  have e : f.symm '' (f '' C) = C := by rw [← Set.image_comp]; simp
  exact e ▸ h.image f.symm

section Thin

variable {E : Type*} [MetricSpace E] {P : Type*} [TopologicalSpace P]

/-- At scale r the set has a finite open cover of total s-cost at most one. -/
def Cheap (s : ℝ≥0) (r : ℝ≥0∞) (C : Set E) : Prop :=
  ∃ (k : ℕ) (U : Fin k → Set E), (∀ i, IsOpen (U i)) ∧ C ⊆ ⋃ i, U i ∧
    (∀ i, EMetric.diam (U i) ≤ r) ∧ (∑ i, EMetric.diam (U i) ^ (s : ℝ)) ≤ 1

/-- Only compactness of the starting set and continuous evaluation of the
parameterized maps are required for openness. -/
theorem cheap_open {C : Set E} (hc : IsCompact C) (F : P → E ≃ₜ E)
    (cont : Continuous fun z : P × E => F z.1 z.2) (s : ℝ≥0) (r : ℝ≥0∞) :
    IsOpen {p | Cheap s r (F p '' C)} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨k,U,op,cov,bd,cost⟩
  have sub : ({p} : Set P) ×ˢ C ⊆ (fun z : P × E => F z.1 z.2) ⁻¹' (⋃ i, U i) := by
    rintro ⟨q,x⟩ ⟨hq,hx⟩
    change q = p at hq
    subst q
    exact cov (mem_image_of_mem (F p) hx)
  obtain ⟨A,B,oa,_,pa,cb,tube⟩ := generalized_tube_lemma isCompact_singleton hc
    ((isOpen_iUnion op).preimage cont) sub
  refine ⟨A,?_,oa,pa (mem_singleton _)⟩
  intro q hq
  refine ⟨k,U,op,?_,bd,cost⟩
  rintro _ ⟨x,hx,rfl⟩
  exact tube (show (q,x) ∈ A ×ˢ B from ⟨hq,cb hx⟩)

theorem cheap_dim {C : Set E} {s : ℝ≥0} {r : ℕ → ℝ≥0∞}
    (lim : Tendsto r atTop (𝓝 0)) (h : ∀ n, Cheap s (r n) C) :
    dimH C ≤ (s : ℝ≥0∞) := by
  borelize E
  choose k U _ cov bd cost using h
  have le : μH[(s : ℝ)] C ≤ 1 := by
    refine (hausdorffMeasure_le_liminf_sum (ι := fun n => Fin (k n)) _ C r lim U
      (Eventually.of_forall bd) (Eventually.of_forall cov)).trans ?_
    apply liminf_le_of_le
    · isBoundedDefault
    · intro b ev
      obtain ⟨n,hn⟩ := ev.exists
      exact hn.trans (cost n)
  exact dimH_le_of_hausdorffMeasure_ne_top (lt_of_le_of_lt le ENNReal.one_lt_top).ne

/-- A common realization satisfying all scales, preserving rigidity. -/
theorem thin_realization [BaireSpace P] [Nonempty P]
    {C : Set E} (hc : IsCompact C) (rigid : Rigid C) (F : P → E ≃ₜ E)
    (cont : Continuous fun z : P × E => F z.1 z.2)
    {s : ℝ≥0} {r : ℕ → ℝ≥0∞} (lim : Tendsto r atTop (𝓝 0))
    (dense : ∀ n, Dense {p | Cheap s (r n) (F p '' C)}) :
    ∃ p, Rigid (F p '' C) ∧ dimH (F p '' C) ≤ (s : ℝ≥0∞) := by
  obtain ⟨p,hp⟩ := (dense_iInter_of_isOpen_nat (fun n => cheap_open hc F cont s (r n))
    dense).nonempty
  exact ⟨p,rigid.image _,cheap_dim lim (mem_iInter.mp hp)⟩

end Thin

/-- Sup-norm coordinates in finite-dimensional real space. -/
abbrev Coord (n : ℕ) := Fin n → ℝ

theorem full_dimension {n : ℕ} {C : Set (Coord n)} (h : volume C ≠ 0) :
    dimH C = n := by
  have pos : μH[(n : ℝ)] C ≠ 0 := by
    have e := hausdorffMeasure_pi_real (ι := Fin n)
    rw [Fintype.card_fin] at e
    rwa [e]
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin _)) ?_
  rw [← ENNReal.coe_natCast]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  rwa [NNReal.coe_natCast]

/-- Distinction in Question 11, with the two geometric inputs explicit. -/
theorem different_dimensions {n : ℕ} {C : Set (Coord n)} (rigid : Rigid C)
    (thin fat : Coord n ≃ₜ Coord n) (small : dimH (thin '' C) < n)
    (big : volume (fat '' C) ≠ 0) :
    Rigid (thin '' C) ∧ Rigid (fat '' C) ∧ dimH (thin '' C) < dimH (fat '' C) :=
  ⟨rigid.image thin,rigid.image fat,small.trans_eq (full_dimension big).symm⟩

/-- At full dimension rigidity is not determined by the dimension, once
positive-volume representatives of both ambient types have been chosen. -/
theorem same_dimension {n : ℕ} {C D : Set (Coord n)} (rigid : Rigid C)
    (flex : ¬ Rigid D) (f g : Coord n ≃ₜ Coord n)
    (bigC : volume (f '' C) ≠ 0) (bigD : volume (g '' D) ≠ 0) :
    Rigid (f '' C) ∧ ¬ Rigid (g '' D) ∧ dimH (f '' C) = dimH (g '' D) :=
  ⟨rigid.image f,mt (rigid_image_iff D g).mp flex,
    (full_dimension bigC).trans (full_dimension bigD).symm⟩

/-- Choose all grid coordinates simultaneously. Even though a given
coordinate is shared by many cells, every selected grid vertex avoids C. -/
theorem avoiding_grid {n k : ℕ} {C : Set (Coord n)} (closed : IsClosed C)
    (thin : Dense Cᶜ) {W : Set (Fin n → Fin k → ℝ)}
    (op : IsOpen W) (ne : W.Nonempty) :
    ∃ a ∈ W, ∀ b : Fin n → Fin k, (fun i => a i (b i)) ∉ C := by
  let eval := fun (b : Fin n → Fin k) (a : Fin n → Fin k → ℝ) (i : Fin n) => a i (b i)
  have cont : ∀ b, Continuous (eval b) := fun b =>
    continuous_pi fun i => (continuous_apply (b i)).comp (continuous_apply i)
  have opened : ∀ b, IsOpenMap (eval b) := by
    intro b
    exact IsOpenMap.piMap (A := fun _ : Fin n => Fin k → ℝ) (B := fun _ => ℝ)
      (f := fun i f => f (b i)) (fun i => isOpenMap_eval _)
      (Eventually.of_forall fun _ x => ⟨fun _ => x,rfl⟩)
  have dense : Dense (⋂ b, eval b ⁻¹' Cᶜ) := dense_iInter_of_isOpen
    (fun b => closed.isOpen_compl.preimage (cont b)) (fun b => thin.preimage (opened b))
  obtain ⟨a,ha,avoid⟩ := dense.inter_open_nonempty W op ne
  exact ⟨a,ha,fun b => mem_iInter.mp avoid b⟩

#print axioms Rigid.image
#print axioms rigid_image_iff
#print axioms cheap_open
#print axioms cheap_dim
#print axioms thin_realization
#print axioms full_dimension
#print axioms different_dimensions
#print axioms same_dimension
#print axioms avoiding_grid

end TopologyII.CantorEmbeddings
