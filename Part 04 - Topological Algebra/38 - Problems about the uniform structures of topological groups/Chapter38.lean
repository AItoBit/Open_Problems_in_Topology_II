import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform structures on topological groups (Bouziad and Troallic, Chapter 38)

An explicit counterexample to the bounded case of Question 6. The group is
the increasing automorphism group of [0,1] with its uniform topology.
-/

open Filter Topology Set
open scoped Pointwise

namespace TopologyII.FunctionalBalance

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G]

def LUC (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G), ∀ x y, x⁻¹ * y ∈ U → |f x - f y| < ε

def RUC (f : G → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : G), ∀ x y, x * y⁻¹ ∈ U → |f x - f y| < ε

def Bounded (f : G → ℝ) : Prop := ∃ M : ℝ, ∀ x, |f x| ≤ M

def BoundedGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ f : G → ℝ, LUC f → Bounded f

def FSIN (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ f : G → ℝ, Bounded f → LUC f → RUC f

def SFSIN (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ f : G → ℝ, LUC f → RUC f

def SIN (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), ∀ x y, x * y⁻¹ ∈ V → x⁻¹ * y ∈ U

theorem SIN.strong (h : SIN G) : SFSIN G := by
  intro f hf ε ep
  obtain ⟨U,hu,h⟩ := hf ε ep
  rename_i hsin
  obtain ⟨V,hv,c⟩ := hsin U hu
  exact ⟨V,hv,fun x y hxy => h x y (c x y hxy)⟩

theorem SFSIN.weak (h : SFSIN G) : FSIN G := fun f _ hf => h f hf

theorem BoundedGroup.equiv (hb : BoundedGroup G) : FSIN G ↔ SFSIN G :=
  ⟨fun h f hf => h f (hb f hf) hf, SFSIN.weak⟩

abbrev I := Icc (0 : ℝ) 1
abbrev AutI := I ≃o I

local instance : Group AutI where
  one := OrderIso.refl _
  mul x y := y.trans x
  inv := OrderIso.symm
  mul_assoc _ _ _ := rfl
  mul_one _ := rfl
  one_mul _ := rfl
  inv_mul_cancel g := by apply OrderIso.ext; funext x; exact g.symm_apply_apply x

def ball (ε : ℝ) : Set AutI := {g | ∀ x : I, dist (g x) x < ε}

def basis : GroupFilterBasis AutI where
  sets := {U | ∃ ε : ℝ, 0 < ε ∧ U = ball ε}
  nonempty := ⟨ball 1,1,one_pos,rfl⟩
  inter_sets := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨_,⟨min a b,lt_min ha hb,rfl⟩,fun _ hg =>
      ⟨fun x => lt_of_lt_of_le (hg x) (min_le_left _ _),
       fun x => lt_of_lt_of_le (hg x) (min_le_right _ _)⟩⟩
  one' := by
    rintro _ ⟨a,ha,rfl⟩ x
    exact (dist_self x).trans_lt ha
  mul' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨_,⟨a/2,half_pos ha,rfl⟩,?_⟩
    rintro _ ⟨g,hg,h,hh,rfl⟩ x
    exact (dist_triangle (g (h x)) (h x) x).trans_lt
      ((add_lt_add (hg (h x)) (hh x)).trans_eq (add_halves a))
  inv' := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨_,⟨a,ha,rfl⟩,fun g hg x => ?_⟩
    have d := hg (g.symm x)
    rw [g.apply_symm_apply,dist_comm] at d
    exact d
  conj' := by
    rintro g _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,bd⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) _ ha
    refine ⟨_,⟨b,hb,rfl⟩,fun h hh x => ?_⟩
    have d := bd (hh (g.symm x))
    rw [g.apply_symm_apply] at d
    exact d

local instance : TopologicalSpace AutI := basis.topology
local instance : IsTopologicalGroup AutI := basis.isTopologicalGroup

theorem nhds_ball (ε : ℝ) (ep : 0 < ε) : ball ε ∈ 𝓝 (1 : AutI) :=
  basis.mem_nhds_one ⟨ε,ep,rfl⟩

theorem small_ball {U : Set AutI} (hu : U ∈ 𝓝 (1 : AutI)) :
    ∃ ε : ℝ, 0 < ε ∧ ball ε ⊆ U := by
  obtain ⟨_,⟨ε,ep,rfl⟩,sub⟩ := basis.nhds_one_hasBasis.mem_iff.mp hu
  exact ⟨ε,ep,sub⟩

theorem continuous_eval (x : I) : Continuous (fun g : AutI => g x) := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε ep => ?_
  have h : Tendsto (fun h : AutI => h * g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa using (continuous_id.mul (continuous_const (y := g⁻¹))).tendsto g
  filter_upwards [h (nhds_ball ε ep)] with f hf
  have d := (show f * g⁻¹ ∈ ball ε from hf) (g x)
  change dist (f (g.symm (g x))) (g x) < ε at d
  rwa [g.symm_apply_apply] at d

theorem hausdorff : T2Space AutI := by
  rw [t2Space_iff]
  intro f g ne
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! h
    exact ne (OrderIso.ext (funext h))
  obtain ⟨U,V,ou,ov,hu,hv,dis⟩ := t2_separation hx
  exact ⟨_,_,ou.preimage (continuous_eval x),ov.preimage (continuous_eval x),hu,hv,
    dis.preimage _⟩

/-- Produce an interval automorphism by the intermediate value theorem. -/
theorem make_aut (F : I → ℝ) (cont : Continuous F) (mono : StrictMono F)
    (lo : F ⊥ = 0) (hi : F ⊤ = 1) :
    ∃ g : AutI, ∀ x, (g x).val = F x := by
  let g : I → I := fun x => ⟨F x,lo ▸ mono.monotone bot_le,hi ▸ mono.monotone le_top⟩
  have sm : StrictMono g := fun _ _ h => mono h
  have sur : Function.Surjective g := by
    letI : ConnectedSpace I := isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
    intro y
    obtain ⟨x,_,e⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (⊥ : I)) (mem_univ (⊤ : I)) cont.continuousOn
      (show y.val ∈ Icc (F ⊥) (F ⊤) by rw [lo,hi]; exact y.property)
    exact ⟨x,Subtype.ext e⟩
  exact ⟨sm.orderIsoOfSurjective g sur,fun _ => rfl⟩

theorem midpoint (g h : AutI) : ∃ k : AutI, ∀ x, (k x).val = ((g x).val + (h x).val)/2 := by
  refine make_aut _ (((continuous_subtype_val.comp g.continuous).add
    (continuous_subtype_val.comp h.continuous)).div_const _) ?_ ?_ ?_
  · intro x y lt
    exact div_lt_div_of_pos_right (add_lt_add
      (show (g x).val < (g y).val from g.strictMono lt)
      (show (h x).val < (h y).val from h.strictMono lt)) (by norm_num)
  · change ((g ⊥).val + (h ⊥).val) / 2 = 0
    rw [g.map_bot,h.map_bot]
    change ((0 : ℝ) + 0)/2 = 0
    norm_num
  · change ((g ⊤).val + (h ⊤).val) / 2 = 1
    rw [g.map_top,h.map_top]
    change ((1 : ℝ) + 1)/2 = 1
    norm_num

theorem dyadic_bound (F : AutI → ℝ) (δ : ℝ)
    (close : ∀ g h : AutI, (∀ x, dist (g x) (h x) < δ) → |F g - F h| ≤ 1) (n : ℕ) :
    ∀ g h : AutI, (∀ x, dist (g x) (h x) < 2 ^ n * δ) → |F g - F h| ≤ 2 ^ n := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using close
  | succ n ih =>
    intro g h near
    obtain ⟨k,hk⟩ := midpoint g h
    have d : ∀ x, dist (g x) (k x) < 2 ^ n * δ ∧ dist (k x) (h x) < 2 ^ n * δ := by
      intro x
      have b := near x
      rw [Subtype.dist_eq,Real.dist_eq,abs_sub_lt_iff,pow_succ] at b
      rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_lt_iff,
        abs_sub_lt_iff,hk]
      constructor <;> constructor <;> linarith
    have u := ih g k (fun x => (d x).1)
    have v := ih k h (fun x => (d x).2)
    exact (abs_sub_le (F g) (F k) (F h)).trans
      ((add_le_add u v).trans_eq (by rw [pow_succ,mul_two]))

theorem bounded_aut : BoundedGroup AutI := by
  intro f hf
  obtain ⟨U,hu,bd⟩ := hf 1 one_pos
  obtain ⟨δ,dp,sub⟩ := small_ball hu
  let F : AutI → ℝ := fun g => f g⁻¹
  have close : ∀ g h : AutI, (∀ x, dist (g x) (h x) < δ) → |F g - F h| ≤ 1 := by
    intro g h d
    apply (bd g⁻¹ h⁻¹ (sub ?_)).le
    rw [inv_inv]
    intro x
    have m := d (h.symm x)
    rw [h.apply_symm_apply] at m
    exact m
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/δ) (show (1:ℝ) < 2 by norm_num)
  have up : 1 < 2 ^ n * δ := (div_lt_iff₀ dp).mp hn
  refine ⟨2 ^ n + |F 1|,fun g => ?_⟩
  have k := dyadic_bound F δ close n g⁻¹ 1 (by
    intro x
    apply lt_of_le_of_lt _ up
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_le_iff]
    exact ⟨sub_le_self _ (x.property.1) |>.trans ((g.symm x).property.2),
      sub_le_self _ ((g.symm x).property.1) |>.trans x.property.2⟩)
  have e : F g⁻¹ = f g := by simp [F]
  rw [e] at k
  have t := abs_sub_le (f g) (F 1) 0
  rw [sub_zero,sub_zero] at t
  exact t.trans (add_le_add_right k _)

def m : I := ⟨1/2, by norm_num, by norm_num⟩

/-- Small increasing perturbations of the identity moving the midpoint to the left. -/
theorem perturb (δ : ℝ) (dp : 0 < δ) : ∃ h ∈ ball δ, (h m).val < 1 / 2 := by
  let t := min δ 1 / 2
  have tp : 0 < t := half_pos (lt_min dp one_pos)
  have to' : t < 1 := (half_lt_self (lt_min dp one_pos)).trans_le (min_le_right _ _)
  have td : t < δ := (half_lt_self (lt_min dp one_pos)).trans_le (min_le_left _ _)
  let F : I → ℝ := fun x => (1-t) * x.val + t * (x.val * x.val)
  have c : Continuous F := (continuous_const.mul continuous_subtype_val).add
    (continuous_const.mul (continuous_subtype_val.mul continuous_subtype_val))
  have s : StrictMono F := by
    intro x y xy
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left xy (sub_pos.mpr to'))
      (mul_le_mul_of_nonneg_left (mul_self_le_mul_self x.property.1 xy.le) tp.le)
  obtain ⟨h,hh⟩ := make_aut F c s
    (by change (1-t)*0+t*(0*0)=0; ring)
    (by change (1-t)*1+t*(1*1)=1; ring)
  refine ⟨h,?_,?_⟩
  · intro x
    rw [Subtype.dist_eq,Real.dist_eq,hh,abs_sub_lt_iff]
    dsimp [F]
    have b : 0 ≤ x.val * x.val := mul_self_nonneg _
    have a : x.val * x.val ≤ x.val := mul_le_of_le_one_right x.property.1 x.property.2
    constructor
    · nlinarith
    · nlinarith [mul_nonneg tp.le b,mul_le_of_le_one_right tp.le x.property.2]
  · rw [hh]
    change (1-t)*(1/2)+t*((1/2)*(1/2))<1/2
    linarith

/-- Stretch any interval immediately to the left of the midpoint. -/
theorem stretch (p : I) (hp : p.val < 1/2) :
    ∃ g : AutI, 1/2 < (g m).val - (g p).val := by
  let d := 1/2 - p.val
  have dp : 0 < d := sub_pos.mpr hp
  let r : I → ℝ := fun x => min 1 (max 0 ((x.val-p.val)/d))
  have rc : Continuous r := continuous_const.min
    (continuous_const.max ((continuous_subtype_val.sub continuous_const).div_const _))
  have rm : Monotone r := fun x y h => min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right (show x.val ≤ y.val from h) _) dp.le))
  have low : r ⊥ = 0 := by
    change min 1 (max 0 ((0-p.val)/d)) = 0
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p.property.1) dp.le),
      min_eq_right zero_le_one]
  have high : r m = 1 := by
    change min 1 (max 0 (d/d)) = 1
    rw [div_self dp.ne',max_eq_right zero_le_one,min_self]
  have high' : r ⊤ = 1 := le_antisymm (min_le_left _ _) (high.symm.le.trans (rm le_top))
  have atp : r p = 0 := by simp [r]
  obtain ⟨g,hg⟩ := make_aut (fun x => (x.val + r x)/2)
    ((continuous_subtype_val.add rc).div_const _)
    (fun _ _ lt => div_lt_div_of_pos_right (add_lt_add_of_lt_of_le lt (rm lt.le))
      (by norm_num))
    (by dsimp only; rw [low]; change ((0:ℝ)+0)/2=0; norm_num)
    (by dsimp only; rw [high']; change ((1:ℝ)+1)/2=1; norm_num)
  refine ⟨g,?_⟩
  rw [hg,hg,high,atp]
  change 1/2 < ((1:ℝ)/2+1)/2-(p.val+0)/2
  linarith

def witness (g : AutI) : ℝ := (g.symm m).val

theorem witness_luc : LUC witness := by
  intro ε ep
  refine ⟨ball ε,nhds_ball _ ep,fun x y h => ?_⟩
  have d := h (y.symm m)
  change dist (x.symm (y (y.symm m))) (y.symm m) < ε at d
  rwa [y.apply_symm_apply,Subtype.dist_eq,Real.dist_eq] at d

theorem witness_not_ruc : ¬ RUC witness := by
  intro h
  obtain ⟨U,hu,b⟩ := h (1/2) (by norm_num)
  obtain ⟨δ,dp,sub⟩ := small_ball hu
  obtain ⟨a,ha,hm⟩ := perturb _ dp
  obtain ⟨g,hg⟩ := stretch _ hm
  have d := b g⁻¹ (g*a)⁻¹ (by rw [inv_inv,inv_mul_cancel_left]; exact sub ha)
  exact (not_lt_of_ge (hg.le.trans (le_abs_self _))) d

theorem not_fsin_aut : ¬ FSIN AutI := fun fs =>
  witness_not_ruc (fs witness (bounded_aut _ witness_luc) witness_luc)

/-- Chapter 38, Question 6(b) / margin 826. -/
theorem bounded_counterexample :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H), IsTopologicalGroup H ∧
      T2Space H ∧ BoundedGroup H ∧ ¬ FSIN H :=
  ⟨AutI,inferInstance,inferInstance,inferInstance,hausdorff,bounded_aut,not_fsin_aut⟩

/-- For Questions 4 and 7, a discrete family stays discrete under transfer.
Choosing singleton members yields the uniformly discrete subset case. -/
theorem SIN.discrete_family (hs : SIN G) {ι : Type*} (A : ι → Set G)
    (left : ∃ U ∈ 𝓝 (1 : G), ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, x⁻¹ * y ∈ U → i = j) :
    ∃ V ∈ 𝓝 (1 : G), ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, x * y⁻¹ ∈ V → i = j := by
  obtain ⟨U,hu,h⟩ := left
  obtain ⟨V,hv,d⟩ := hs U hu
  exact ⟨V,hv,fun i j x hx y hy k => h i j x hx y hy (d x y k)⟩

/-- Left-to-right transfer in the opposite direction follows by inversion. -/
theorem SIN.opposite (hs : SIN G) (U : Set G) (hu : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ x y, x⁻¹ * y ∈ V → x * y⁻¹ ∈ U := by
  obtain ⟨V,hv,d⟩ := hs U hu
  refine ⟨V,hv,fun x y h => ?_⟩
  simpa using d x⁻¹ y⁻¹ (by simpa)

/-- Question 8 under the SIN conclusion, using finite nets. -/
theorem SIN.precompact (hs : SIN G) (A : Set G)
    (left : ∀ U ∈ 𝓝 (1 : G), ∃ T : Set G, T.Finite ∧ ∀ x ∈ A, ∃ t ∈ T, t⁻¹ * x ∈ U)
    (U : Set G) (hu : U ∈ 𝓝 (1 : G)) :
    ∃ T : Set G, T.Finite ∧ ∀ x ∈ A, ∃ t ∈ T, t * x⁻¹ ∈ U := by
  obtain ⟨V,hv,d⟩ := hs.opposite U hu
  obtain ⟨T,fin,c⟩ := left V hv
  refine ⟨T,fin,fun x hx => ?_⟩
  obtain ⟨t,ht,tx⟩ := c x hx
  exact ⟨t,ht,d t x tx⟩

#print axioms SIN.strong
#print axioms SFSIN.weak
#print axioms BoundedGroup.equiv
#print axioms nhds_ball
#print axioms small_ball
#print axioms continuous_eval
#print axioms hausdorff
#print axioms make_aut
#print axioms midpoint
#print axioms dyadic_bound
#print axioms bounded_aut
#print axioms perturb
#print axioms stretch
#print axioms witness_luc
#print axioms witness_not_ruc
#print axioms not_fsin_aut
#print axioms bounded_counterexample
#print axioms SIN.discrete_family
#print axioms SIN.opposite
#print axioms SIN.precompact

end
end TopologyII.FunctionalBalance
