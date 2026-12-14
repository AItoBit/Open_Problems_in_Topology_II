import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Chapter 37. A nondegenerate counterexample to the Class IV clause of Question 28

The dyadic solenoid is constructed as the closed subgroup of compatible
threads in the countable power of the unit circle.
-/
noncomputable section
namespace TopologyII.Chapter37
open Set Topology TopologicalSpace
open scoped ComplexConjugate

def Homogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ h : X ≃ₜ X, h x = y

def sol : Subgroup (ℕ → Circle) where
  carrier := {x | ∀ n, x (n+1) * x (n+1) = x n}
  one_mem' := fun _ => one_mul _
  mul_mem' := by
    intro x y hx hy n
    simp only [Pi.mul_apply, mul_mul_mul_comm (x (n+1)) (y (n+1)), hx n, hy n]
  inv_mem' := by
    intro x hx n
    simp only [Pi.inv_apply, ← mul_inv, hx n]

abbrev Sol := ↥sol

def coord (n : ℕ) (x : Sol) : Circle := x.val n

theorem coord_cont (n : ℕ) : Continuous (coord n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem compat (n : ℕ) (x : Sol) : coord (n+1) x * coord (n+1) x = coord n x :=
  x.property n

instance compact_sol : CompactSpace Sol := by
  apply isCompact_iff_compactSpace.mp
  have he : (sol : Set (ℕ → Circle)) =
      ⋂ n : ℕ, {x | x (n+1) * x (n+1) = x n} := by
    ext x
    simp [sol]
  rw [he]
  exact (isClosed_iInter fun n => isClosed_eq
    ((continuous_apply (n+1)).mul (continuous_apply (n+1))) (continuous_apply n)).isCompact

theorem homogeneous_sol : Homogeneous Sol := by
  intro x y
  exact ⟨Homeomorph.mulLeft (y * x⁻¹), by simp [mul_assoc]⟩

/-- Each neighborhood contains the full fiber of some coordinate, and of
all later coordinates. This is a consequence of compactness. -/
theorem fiber_inside {U : Set Sol} (ho : IsOpen U) {x : Sol} (hx : x ∈ U) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ y : Sol, coord m y = coord m x → y ∈ U := by
  let F (i : ℕ) := Uᶜ ∩ {y : Sol | coord i y = coord i x}
  have cl (i : ℕ) : IsClosed (F i) :=
    ho.isClosed_compl.inter (isClosed_eq (coord_cont i) continuous_const)
  have dec (i : ℕ) : F (i+1) ⊆ F i := by
    rintro y ⟨hy,h⟩
    exact ⟨hy,(compat i y).symm.trans
      ((congrArg (fun z => z*z) (show coord (i+1) y = coord (i+1) x from h)).trans (compat i x))⟩
  have mono := antitone_nat_of_succ_le dec
  by_contra! h
  have ne (i : ℕ) : (F i).Nonempty := by
    obtain ⟨m,hm,y,he,hn⟩ := h i
    exact ⟨y,mono hm ⟨hn,he⟩⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F dec ne (cl 0).isCompact cl
  have he : y = x := Subtype.ext (funext fun i => (mem_iInter.mp hy i).2)
  exact (mem_iInter.mp hy 0).1 (he.symm ▸ hx)

/-- A dense one-parameter subgroup. -/
def winding (t : ℝ) : Sol := ⟨fun n => Circle.exp (t / 2^n), by
  intro n
  rw [← Circle.exp_add]
  congr 1
  rw [pow_succ]
  field_simp
  ring⟩

theorem winding_cont : Continuous winding :=
  Continuous.subtype_mk (continuous_pi fun n =>
    (map_continuous Circle.exp).comp (continuous_id.div_const ((2:ℝ)^n))) _

theorem winding_onto (n : ℕ) (u : Circle) : ∃ t, coord n (winding t) = u := by
  refine ⟨Complex.arg u * 2^n, ?_⟩
  change Circle.exp (_ * 2^n / 2^n) = u
  rw [mul_div_cancel_right₀ _ (by positivity), Circle.exp_arg]

theorem winding_dense : DenseRange winding := by
  intro x
  apply mem_closure_iff.mpr
  intro U hu hx
  obtain ⟨n,hn⟩ := fiber_inside hu hx
  obtain ⟨t,ht⟩ := winding_onto n (coord n x)
  exact ⟨_,hn n le_rfl _ ht,mem_range_self t⟩

instance connected_sol : ConnectedSpace Sol where
  toPreconnectedSpace := winding_dense.preconnectedSpace winding_cont
  toNonempty := ⟨1⟩

def minusOne : Circle := Circle.exp Real.pi

theorem neg_coeff : (minusOne : ℂ) = -1 := by
  rw [minusOne,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem neg_square : minusOne * minusOne = 1 := by
  apply Circle.ext
  rw [Circle.coe_mul,neg_coeff,Circle.coe_one]
  simp

instance nontrivial_sol : Nontrivial Sol := by
  obtain ⟨t,ht⟩ := winding_onto 0 minusOne
  refine ⟨winding t,1,fun e => Circle.exp_pi_ne_one ?_⟩
  exact ht.symm.trans (congrArg (coord 0) e)

private theorem eq_of_real_ratio (a b : Circle) (h : ((a / b : Circle) : ℂ).im = 0) :
    a * a = b * b := by
  have inv : (a/b)⁻¹ = a/b := by
    apply Circle.ext
    rw [Circle.coe_inv_eq_conj]
    apply Complex.ext
    · exact Complex.conj_re _
    · rw [Complex.conj_im,h,neg_zero]
  have e : (a/b) * (a/b) = 1 := by
    calc
      _ = (a/b)⁻¹ * (a/b) := congrArg (· * (a/b)) inv.symm
      _ = 1 := inv_mul_cancel _
  rwa [div_mul_div_comm,div_eq_one] at e

/-- The projections of a connected set containing a whole fiber cannot
miss the indicated coordinate of a point outside the set. -/
theorem proper_empty_interior (K : Set Sol) (hc : IsClosed K)
    (hk : IsPreconnected K) (hp : K ≠ univ) : interior K = ∅ := by
  by_contra hn
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨x,hx⟩ := nonempty_compl.mpr hp
  obtain ⟨a,ha⟩ := fiber_inside isOpen_interior hy
  obtain ⟨b,hb⟩ := fiber_inside hc.isOpen_compl hx
  let n := max a b
  obtain ⟨t,ht⟩ := winding_onto (n+1) (minusOne * coord (n+1) y)
  have same : coord n (winding t) = coord n y := by
    rw [← compat n,ht, mul_mul_mul_comm,neg_square,one_mul,compat]
  have hz : winding t ∈ K := interior_subset (ha n (le_max_left _ _) _ same)
  let v (z : Sol) : ℝ := ((coord (n+1) z / coord (n+1) x : Circle) : ℂ).im
  have cv : Continuous v :=
    Complex.continuous_im.comp
      (show Continuous (fun z : Sol => ((coord (n+1) z / coord (n+1) x : Circle) : ℂ)) from
        ((coord_cont (n+1)).div' continuous_const).subtype_val)
  have neg : v (winding t) = -v y := by
    unfold v
    rw [ht, Circle.coe_div, Circle.coe_mul, neg_coeff, neg_one_mul, neg_div, Complex.neg_im,
      Circle.coe_div]
  have zero : (0 : ℝ) ∈ v '' K := by
    rcases le_total (v y) 0 with hl | hr
    · exact hk.intermediate_value (interior_subset hy) hz cv.continuousOn
        ⟨hl,by rw [neg]; exact neg_nonneg.mpr hl⟩
    · exact hk.intermediate_value hz (interior_subset hy) cv.continuousOn
        ⟨by rw [neg]; exact neg_nonpos.mpr hr,hr⟩
  obtain ⟨z,hz',hv⟩ := zero
  have eq := eq_of_real_ratio (coord (n+1) z) (coord (n+1) x) hv
  rw [compat,compat] at eq
  exact hb n (le_max_right _ _) z eq hz'

/-! ## The hyperspace and its minimal ample members -/

variable {X : Type*} [TopologicalSpace X]

def Subcontinuum (K : Set X) : Prop := IsCompact K ∧ IsConnected K

def Ample (K : Set X) : Prop :=
  Subcontinuum K ∧ ∀ U : Set X, IsOpen U → K ⊆ U →
    ∃ B : Set X, Subcontinuum B ∧ K ⊆ interior B ∧ B ⊆ U

def MinimalAmple (K : Set X) : Prop :=
  Ample K ∧ ∀ B : Set X, Ample B → B ⊆ K → B = K

def Filament (K : Set X) : Prop :=
  Subcontinuum K ∧ ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
    ∀ x ∈ K, interior (connectedComponentIn U x) = ∅

def CoFilament (C : Set X) : Prop :=
  ∀ K : Set X, Subcontinuum K → K ⊆ Cᶜ → Filament K

def ClassIV (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, Subcontinuum C → CoFilament C → C = univ

abbrev Hyp (X : Type*) [TopologicalSpace X] :=
  {K : NonemptyCompacts X // IsPreconnected (K : Set X)}

def A₀ (X : Type*) [TopologicalSpace X] : Set (Hyp X) :=
  {K | MinimalAmple (K.val : Set X)}

theorem ample_univ [CompactSpace X] [ConnectedSpace X] : Ample (univ : Set X) := by
  have hc : Subcontinuum (univ : Set X) := ⟨isCompact_univ,isConnected_univ⟩
  exact ⟨hc,fun _ _ h => ⟨univ,hc,by rw [interior_univ],h⟩⟩

theorem only_ample {K : Set Sol} (h : Ample K) : K = univ := by
  by_contra hn
  obtain ⟨x,hx⟩ := nonempty_compl.mpr hn
  obtain ⟨B,hB,sub,avoid⟩ := h.2 {x}ᶜ isOpen_compl_singleton
    (by intro y hy he; exact hx ((show y = x from he) ▸ hy))
  have ne : B ≠ univ := by
    rintro rfl
    exact avoid (mem_univ x) rfl
  have he := proper_empty_interior B hB.1.isClosed hB.2.2 ne
  exact (h.1.2.1.mono sub).ne_empty he

def whole : Hyp Sol :=
  ⟨⟨⟨univ,isCompact_univ⟩,univ_nonempty⟩, isPreconnected_univ⟩

theorem minimal_family : A₀ Sol = {whole} := by
  ext K
  constructor
  · intro h
    exact Subtype.ext (NonemptyCompacts.ext (only_ample h.1))
  · rintro (rfl : K = whole)
    exact ⟨ample_univ,fun _ h _ => only_ample h⟩

theorem singleton_coFilament (p : Sol) : CoFilament ({p} : Set Sol) := by
  intro K hk ha
  obtain ⟨U,op,sub,hc⟩ :=
    normal_exists_closure_subset hk.1.isClosed isOpen_compl_singleton ha
  refine ⟨hk,U,op,sub,?_⟩
  intro x _
  let C := connectedComponentIn U x
  have hC : closure C ≠ univ := by
    intro he
    have hp : p ∈ closure C := he.symm ▸ mem_univ p
    exact hc (closure_mono (connectedComponentIn_subset U x) hp) rfl
  have hem := proper_empty_interior (closure C) isClosed_closure
    isPreconnected_connectedComponentIn.closure hC
  exact eq_empty_of_subset_empty ((interior_mono (subset_closure (s := C))).trans hem.subset)

theorem sol_not_classIV : ¬ ClassIV Sol := by
  intro h
  obtain ⟨a,b,hn⟩ := exists_pair_ne Sol
  have he := h {a} ⟨isCompact_singleton,isConnected_singleton⟩ (singleton_coFilament a)
  exact hn (show b = a from (he.symm ▸ mem_univ b : b ∈ ({a} : Set Sol))).symm

/-- The nondegenerate counterexample is a compact connected metric space.
The topology of Hyp is induced by the Hausdorff metric on nonempty compact sets. -/
theorem question28_classIV_false :
    ∃ (Y : Type) (_ : MetricSpace Y), CompactSpace Y ∧ ConnectedSpace Y ∧
      Nontrivial Y ∧ Homogeneous Y ∧ IsClosed (A₀ Y) ∧ ¬ ClassIV Y := by
  letI : MetrizableSpace Sol :=
    (IsEmbedding.subtypeVal (p := fun x : ℕ → Circle => x ∈ sol)).metrizableSpace
  letI : MetricSpace Sol := TopologicalSpace.metrizableSpaceMetric Sol
  refine ⟨Sol, inferInstance, compact_sol, connected_sol, nontrivial_sol,
    homogeneous_sol, ?_, sol_not_classIV⟩
  rw [minimal_family]
  exact isClosed_singleton

end TopologyII.Chapter37

#print axioms TopologyII.Chapter37.proper_empty_interior
#print axioms TopologyII.Chapter37.minimal_family
#print axioms TopologyII.Chapter37.question28_classIV_false
