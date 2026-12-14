import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Chapter 49. Instability of intersections and certified ambient deformations
-/
noncomputable section
namespace TopologyII.Chapter49
open Set Topology Filter unitInterval
open scoped NNReal Topology

abbrev Point := ℝ × ℝ × ℝ

/-- The intersection of z = 0 and z = x² - t on bounded patches. -/
def cut (t : ℝ) : Set Point :=
  {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ I ∧ p.2.2 = 0 ∧ p.2.2 = p.1 ^ 2 - t}

theorem negative_empty {t : ℝ} (ht : t < 0) : cut t = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro p ⟨_,_,hz,he⟩
  nlinarith [sq_nonneg p.1]

theorem tangent : cut 0 = (fun y : ℝ => ((0,y,0) : Point)) '' I := by
  ext p
  rcases p with ⟨x,y,z⟩
  constructor
  · rintro ⟨_,hy,hz,he⟩
    change z = 0 at hz
    change z = x ^ 2 - 0 at he
    have hx : x = 0 := by nlinarith
    exact ⟨y,hy,by simp [hz,hx]⟩
  · rintro ⟨a,ha,h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨⟨by norm_num,by norm_num⟩,ha,rfl,by norm_num⟩

theorem tangent_connected : IsConnected (cut 0) := by
  rw [tangent]
  exact (isConnected_Icc zero_le_one).image _ (continuous_const.prodMk
    (continuous_id.prodMk continuous_const)).continuousOn

theorem split_cut {a : ℝ} (ha : 0 < a) (hle : a ≤ 1) :
    ¬ IsPreconnected (cut (a ^ 2)) := by
  have hp : (a,0,0) ∈ cut (a^2) := by
    exact ⟨⟨by linarith,hle⟩,zero_mem,rfl,by simp⟩
  have hn : (-a,0,0) ∈ cut (a^2) := by
    exact ⟨⟨by linarith,by linarith⟩,zero_mem,rfl,by simp⟩
  intro hc
  obtain ⟨p,hp',he⟩ := hc.intermediate_value hn hp continuous_fst.continuousOn
    (show (0 : ℝ) ∈ Icc (-a) a from ⟨by linarith,ha.le⟩)
  have := hp'.2.2.2
  rw [he,hp'.2.2.1] at this
  nlinarith

/-- Smooth graphs can move by less than any specified tolerance and
change a connected intersection into a disconnected one. The separation
of the positive root from zero defeats any proposed Lipschitz bound L. -/
theorem question3_3 (δ L : ℝ) (hd : 0 < δ) (hl : 0 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      (∀ x : ℝ, |(x^2-a^2)-x^2| < δ) ∧ L * a^2 < a ∧
      IsConnected (cut 0) ∧ ¬ IsPreconnected (cut (a^2)) ∧ cut (-(a^2)) = ∅ := by
  let a := min (δ/2) (1/(L+1))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hd' : a ≤ δ/2 := min_le_left _ _
  have hb : a * (L+1) ≤ 1 := (le_div_iff₀ (by linarith : 0 < L+1)).mp (min_le_right _ _)
  have hle : a ≤ 1 := by nlinarith
  refine ⟨a,ha,hle,?_,?_,tangent_connected,split_cut ha hle,negative_empty (by nlinarith)⟩
  · intro x
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hb ha.le]

/-- A displacement budget small enough to preserve a separation margin. -/
theorem question6_3 {Y : Type*} [MetricSpace Y] {x y x' y' : Y} {δ budgetRadius : ℝ}
    (margin : δ ≤ dist x y) (dx : dist x x' ≤ budgetRadius) (dy : dist y y' ≤ budgetRadius)
    (budget : 2 * budgetRadius < δ) : 0 < dist x' y' := by
  rw [dist_comm y y'] at dy
  linarith [dist_triangle x x' y,dist_triangle x' y' y]

/-! ## A sufficient global certificate for a deformed mesh -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : E → E} {K : ℝ≥0}

def warp (v : E → E) (t : I) (x : E) := x + (t : ℝ) • v x

def solve (v : E → E) (p : I × E) (x : E) := p.2 - (p.1 : ℝ) • v x

omit [CompleteSpace E] in
theorem solve_contract (lip : LipschitzWith K v) (small : K < 1) (p : I × E) :
    ContractingWith K (solve v p) := by
  refine ⟨small,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [solve,solve,dist_sub_left,dist_smul₀,Real.norm_of_nonneg p.1.property.1]
  exact (mul_le_of_le_one_left dist_nonneg p.1.property.2).trans (lip.dist_le_mul x y)

def undo (lip : LipschitzWith K v) (small : K < 1) (p : I × E) : E :=
  ContractingWith.fixedPoint _ (solve_contract lip small p)

theorem undo_eq (lip : LipschitzWith K v) (small : K < 1) (p : I × E) :
    solve v p (undo lip small p) = undo lip small p :=
  (solve_contract lip small p).fixedPoint_isFixedPt

theorem undo_continuous (lip : LipschitzWith K v) (small : K < 1) :
    Continuous (undo lip small) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := undo lip small p
  let error (q : I × E) := dist x (solve v q x) / (1 - (K : ℝ))
  have hc : Continuous error := (continuous_const.dist
    (continuous_snd.sub (continuous_fst.subtype_val.smul continuous_const))).div_const _
  have hz : error p = 0 := by
    unfold error x
    rw [undo_eq,dist_self,zero_div]
  have lim := (hc.tendsto p)
  rw [hz] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun q => dist_nonneg)
    (fun q => by rw [dist_comm]; exact (solve_contract lip small q).dist_fixedPoint_le x) lim

/-- The homeomorphism of space-time preserves time and starts at the identity.
This includes joint continuity of the inverse. -/
theorem question9_1 (lip : LipschitzWith K v) (small : K < 1) :
    ∃ H : (I × E) ≃ₜ (I × E),
      (∀ t x, H (t,x) = (t,warp v t x)) ∧
      (∀ x, H (0,x) = (0,x)) ∧ (∀ x, H (1,x) = (1,x + v x)) := by
  let H : (I × E) ≃ₜ (I × E) := {
    toFun := fun p => (p.1,warp v p.1 p.2)
    invFun := fun p => (p.1,undo lip small p)
    left_inv := by
      intro p
      refine Prod.ext rfl ?_
      apply Eq.symm
      apply (solve_contract lip small (p.1,warp v p.1 p.2)).fixedPoint_unique
      exact add_sub_cancel_right _ _
    right_inv := by
      intro p
      refine Prod.ext rfl ?_
      exact (sub_eq_iff_eq_add.mp (undo_eq lip small p)).symm
    continuous_toFun := continuous_fst.prodMk
      (continuous_snd.add (continuous_fst.subtype_val.smul (lip.continuous.comp continuous_snd)))
    continuous_invFun := continuous_fst.prodMk (undo_continuous lip small)
  }
  exact ⟨H,fun _ _ => rfl,fun x => by change ((0 : I),warp v 0 x) = _; simp [warp],
    fun x => by change ((1 : I),warp v 1 x) = _; simp [warp]⟩

/-- If the data are uncertain by r and the computed parameter lies farther
from zero than r, every admissible value has the same strict sign. -/
theorem question5_5 {t a r : ℝ} (ha : |t-a| ≤ r) (margin : r < |a|) :
    (0 < a ∧ 0 < t) ∨ (a < 0 ∧ t < 0) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ha
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at margin
    exact Or.inl ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos h] at margin
    exact Or.inr ⟨by linarith,by linarith⟩

/-! ## Erosion of a multiparameter rank invariant -/

def sublevel {D J : Type*} (f : D → J → ℝ) (a : J → ℝ) : Set D :=
  {x | ∀ j, f x j ≤ a j}

/-- The rank comparison applies to any functor on subsets taking inclusions
to linear maps. Its instantiation by homology is external to this proof. -/
theorem question10_3 {D J : Type*} (M : Set D → Type*)
    [∀ s, AddCommGroup (M s)] [∀ s, Module ℚ (M s)]
    (H : ∀ {s t : Set D}, s ⊆ t → (M s →ₗ[ℚ] M t))
    (comp : ∀ {s t u : Set D} (h : s ⊆ t) (k : t ⊆ u),
      H (h.trans k) = (H k).comp (H h))
    (f g : D → J → ℝ) (a b : J → ℝ) (ab : a ≤ b) (ε : ℝ)
    (close : ∀ x j, |f x j - g x j| ≤ ε) :
    ∃ (inner : sublevel g a ⊆ sublevel g b)
      (outer : sublevel f (fun j => a j - ε) ⊆ sublevel f (fun j => b j + ε)),
      LinearMap.rank (H outer) ≤ LinearMap.rank (H inner) := by
  have left : sublevel f (fun j => a j - ε) ⊆ sublevel g a := by
    intro x hx j
    have := (abs_le.mp (close x j)).1
    have h : f x j ≤ a j - ε := hx j
    linarith
  have right : sublevel g b ⊆ sublevel f (fun j => b j + ε) := by
    intro x hx j
    have := (abs_le.mp (close x j)).2
    have h : g x j ≤ b j := hx j
    linarith
  have mid : sublevel g a ⊆ sublevel g b := fun _ hx j => (hx j).trans (ab j)
  refine ⟨mid,(left.trans mid).trans right,?_⟩
  have h1 := LinearMap.rank_comp_le_left (H left) (H mid)
  have h2 := LinearMap.rank_comp_le_right (H (left.trans mid)) (H right)
  rw [← comp left mid] at h1
  rw [← comp (left.trans mid) right] at h2
  exact h2.trans h1

end TopologyII.Chapter49
#print axioms TopologyII.Chapter49.question3_3
#print axioms TopologyII.Chapter49.question6_3
#print axioms TopologyII.Chapter49.question9_1
#print axioms TopologyII.Chapter49.question5_5
#print axioms TopologyII.Chapter49.question10_3
