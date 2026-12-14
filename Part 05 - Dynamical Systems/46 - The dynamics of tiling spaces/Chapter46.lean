import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Chapter 46 — translation flows over Sturmian systems

The suspension is a quotient of the whole vertical line over each base
point. An affine roof cohomology gives a genuine homeomorphism of these
quotients. A circle factor obstructs topological mixing.
-/

open Set Topology

noncomputable section
namespace TilingFlows

variable {X : Type*}

inductive Seam (T : X → X) (r : X → ℝ) : X × ℝ → X × ℝ → Prop where
  | join (x : X) (t : ℝ) : Seam T r (x, t + r x) (T x, t)

abbrev Susp (T : X → X) (r : X → ℝ) := Quot (Seam T r)

variable {T : X → X} {r s : X → ℝ} {c : ℝ} {u : X → ℝ}

def flow (T : X → X) (r : X → ℝ) (a : ℝ) : Susp T r → Susp T r :=
  Quot.lift (fun z : X × ℝ => Quot.mk (Seam T r) (z.1, a + z.2)) (by
    rintro _ _ ⟨x, t⟩
    change Quot.mk _ (x, a + (t + r x)) = Quot.mk _ (T x, a + t)
    rw [← add_assoc]
    exact Quot.sound (.join _ _))

theorem flow_zero (x : Susp T r) : flow T r 0 x = x := by
  induction x using Quot.inductionOn with
  | h z => simp [flow]

theorem flow_add (a b : ℝ) (x : Susp T r) :
    flow T r (a + b) x = flow T r a (flow T r b x) := by
  induction x using Quot.inductionOn with
  | h z => simp [flow, add_assoc]

/-- Affine cohomology condition for a change of roof. -/
def RoofChange (T : X → X) (r s : X → ℝ) (c : ℝ) (u : X → ℝ) : Prop :=
  ∀ x, s x = c * r x + u x - u (T x)

def transfer (h : RoofChange T r s c u) : Susp T r → Susp T s :=
  Quot.lift (fun z : X × ℝ => Quot.mk (Seam T s) (z.1, c * z.2 + u z.1)) (by
    rintro _ _ ⟨x, t⟩
    change Quot.mk _ (x, c * (t + r x) + u x) = Quot.mk _ (T x, c*t + u (T x))
    rw [show c * (t + r x) + u x = (c*t + u (T x)) + s x by rw [h]; ring]
    exact Quot.sound (.join _ _))

theorem transfer_flow (h : RoofChange T r s c u) (a : ℝ) (z : Susp T r) :
    transfer h (flow T r a z) = flow T s (c*a) (transfer h z) := by
  induction z using Quot.inductionOn with
  | h z => simp [transfer, flow, mul_add, add_assoc]

theorem RoofChange.reverse (h : RoofChange T r s c u) (hc : c ≠ 0) :
    RoofChange T s r c⁻¹ (fun x => -c⁻¹ * u x) := by
  intro x
  rw [h]
  field_simp
  ring

variable [TopologicalSpace X]

theorem continuous_transfer (h : RoofChange T r s c u) (hu : Continuous u) :
    Continuous (transfer h) :=
  continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_fst.prodMk ((continuous_const.mul continuous_snd).add (hu.comp continuous_fst))))

def changeHomeo (h : RoofChange T r s c u) (hc : c ≠ 0) (hu : Continuous u) :
    Susp T r ≃ₜ Susp T s where
  toFun := transfer h
  invFun := transfer (h.reverse hc)
  left_inv := by
    intro z
    induction z using Quot.inductionOn with
    | h z =>
      change Quot.mk _ (z.1, c⁻¹ * (c*z.2 + u z.1) + -c⁻¹ * u z.1) = Quot.mk _ z
      rw [show c⁻¹ * (c*z.2 + u z.1) + -c⁻¹ * u z.1 = z.2 by field_simp; ring]
  right_inv := by
    intro z
    induction z using Quot.inductionOn with
    | h z =>
      change Quot.mk _ (z.1, c * (c⁻¹*z.2 + -c⁻¹ * u z.1) + u z.1) = Quot.mk _ z
      rw [show c * (c⁻¹*z.2 + -c⁻¹ * u z.1) + u z.1 = z.2 by field_simp; ring]
  continuous_toFun := continuous_transfer h hu
  continuous_invFun := continuous_transfer _ (continuous_const.mul hu)

def Equivalent (T : X → X) (r s : X → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ e : Susp T r ≃ₜ Susp T s,
    ∀ a z, e (flow T r a z) = flow T s (c*a) (e z)

theorem equivalent_of_change (h : RoofChange T r s c u) (hc : 0 < c) (hu : Continuous u) :
    Equivalent T r s :=
  ⟨c, hc, changeHomeo h hc.ne' hu, transfer_flow h⟩

/-- A normalized positive roof is a positive constant plus a continuous coboundary. -/
def Normalized (T : X → X) (r : X → ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ v : X → ℝ, Continuous v ∧ ∀ x, r x = m + v x - v (T x)

theorem equivalent_normalized (hr : Normalized T r) (hs : Normalized T s) :
    Equivalent T r s := by
  obtain ⟨m, hm, v, hv, hr⟩ := hr
  obtain ⟨n, hn, w, hw, hs⟩ := hs
  apply equivalent_of_change (c := n / m) (u := fun x => w x - (n/m)*v x)
    _ (div_pos hn hm) (hw.sub (continuous_const.mul hv))
  intro x
  rw [hs, hr]
  field_simp
  ring

/-- Real lift of the rotation phase on the split Sturmian coding. -/
structure Coding (T : X → X) (letter : X → ℝ) where
  slope : ℝ
  pos : 0 < slope
  small : slope < 1
  phase : X → ℝ
  continuous_phase : Continuous phase
  carry : ∀ x, letter x = slope + phase x - phase (T x)

/-- A zero tile has length a and a one tile has length b. -/
def tileRoof (letter : X → ℝ) (a b : ℝ) (x : X) : ℝ :=
  a + (b-a)*letter x

theorem normalized_tile {letter : X → ℝ} (C : Coding T letter)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Normalized T (tileRoof letter a b) := by
  refine ⟨(1-C.slope)*a + C.slope*b,
    add_pos (mul_pos (sub_pos.mpr C.small) ha) (mul_pos C.pos hb),
    fun x => (b-a)*C.phase x, continuous_const.mul C.continuous_phase, ?_⟩
  intro x
  rw [tileRoof, C.carry]
  ring

theorem q7 {letter : X → ℝ} (C : Coding T letter)
    {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    Equivalent T (tileRoof letter a b) (tileRoof letter a' b') :=
  equivalent_normalized (normalized_tile C ha hb) (normalized_tile C ha' hb')

abbrev Circle1 := AddCircle (1 : ℝ)

def phaseMap (T : X → X) : Susp T (fun _ => 1) → Circle1 :=
  Quot.lift (fun z : X × ℝ => (z.2 : Circle1)) (by
    rintro _ _ ⟨x, t⟩
    exact AddCircle.coe_add_period 1 t)

theorem phaseMap_continuous : Continuous (phaseMap T) :=
  continuous_quot_lift _ ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd)

omit [TopologicalSpace X] in
theorem phaseMap_onto [Nonempty X] : Function.Surjective (phaseMap T) := by
  intro y
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨t, _, ht⟩ := (show y ∈ (fun t : ℝ => (t : Circle1)) '' Ico (0 : ℝ) (0+1) by
    rw [AddCircle.coe_image_Ico_eq]; trivial)
  exact ⟨Quot.mk _ (x,t), ht⟩

omit [TopologicalSpace X] in
theorem phaseMap_flow (a : ℝ) (z : Susp T (fun _ => 1)) :
    phaseMap T (flow T _ a z) = (a : Circle1) + phaseMap T z := by
  induction z using Quot.inductionOn with
  | h z => exact AddCircle.coe_add _ _ _

def HasCircleFactor (F : ℝ → X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ p : X → Circle1, Continuous p ∧ Function.Surjective p ∧
    ∀ a x, p (F a x) = ((c*a : ℝ) : Circle1) + p x

theorem circle_factor [Nonempty X] (hr : Normalized T r) : HasCircleFactor (flow T r) := by
  have hn : Normalized T (fun _ => 1) :=
    ⟨1, one_pos, fun _ => 0, continuous_const, by simp⟩
  obtain ⟨c, hc, e, he⟩ := equivalent_normalized hr hn
  refine ⟨c, hc, phaseMap T ∘ e, phaseMap_continuous.comp e.continuous,
    phaseMap_onto.comp e.surjective, ?_⟩
  intro a x
  simp only [Function.comp_apply, he, phaseMap_flow]

theorem q10 [Nonempty X] {letter : X → ℝ} (C : Coding T letter)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasCircleFactor (flow T (tileRoof letter a b)) :=
  circle_factor (normalized_tile C ha hb)

/-- Topological mixing in the sense used in the chapter. -/
def Mixing (F : ℝ → X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ M : ℝ, ∀ t : ℝ, M < |t| → ∃ x ∈ U, F t x ∈ V

theorem factor_not_mixing {F : ℝ → X → X} (h : HasCircleFactor F) : ¬ Mixing F := by
  obtain ⟨c, hc, p, hp, hs, he⟩ := h
  have hn : ((0:ℝ) : Circle1) ≠ ((1/2:ℝ) : Circle1) := by
    rw [Ne, AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (by constructor <;> norm_num) (by constructor <;> norm_num)]
    norm_num
  obtain ⟨U, V, hu, hv, ha, hb, hd⟩ := t2_separation hn
  obtain ⟨x, hx⟩ := hs ((0:ℝ) : Circle1)
  obtain ⟨y, hy⟩ := hs ((1/2:ℝ) : Circle1)
  intro hm
  obtain ⟨M, hM⟩ := hm _ _ (hu.preimage hp) (hv.preimage hp)
    ⟨x, show p x ∈ U by rw [hx]; exact ha⟩ ⟨y, show p y ∈ V by rw [hy]; exact hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (M*c)
  obtain ⟨z, hz, hz'⟩ := hM (n/c) (lt_of_lt_of_le ((lt_div_iff₀ hc).mpr hn) (le_abs_self _))
  change p (F _ _) ∈ V at hz'
  have hn0 : ((n : ℝ) : Circle1) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨n, by simp⟩
  rw [he, mul_div_cancel₀ _ hc.ne', hn0, zero_add] at hz'
  exact disjoint_left.mp hd hz hz'

/-- The compact split phase model is the orbit closure of the lower
mechanical phases, allowing all intercepts. -/
def trajectory (a t : ℝ) : ℤ → ℝ := fun i => Int.fract (t + i*a)

def hull (a : ℝ) : Set (ℤ → ℝ) := closure (range (trajectory a))

def nextPhase (a : ℝ) : hull a → hull a := fun x => ⟨fun i => x.val (i+1), by
  let S := fun w : ℤ → ℝ => fun i : ℤ => w (i+1)
  have hc : Continuous S := continuous_pi fun i => continuous_apply (i+1)
  apply (closure_minimal (s := range (trajectory a)) (t := S ⁻¹' hull a)
    _ (isClosed_closure.preimage hc)) x.property
  rintro _ ⟨t, rfl⟩
  apply subset_closure
  refine ⟨t+a, ?_⟩
  funext i
  simp only [trajectory, S, Int.cast_add, Int.cast_one]
  congr 1
  ring⟩

instance hull_nonempty (a : ℝ) : Nonempty (hull a) :=
  ⟨⟨trajectory a 0, subset_closure (mem_range_self 0)⟩⟩

def symbol (a : ℝ) (x : hull a) : ℝ := a + x.val 0 - x.val 1

theorem binary_symbol {a : ℝ} (ha : 0 < a) (hb : a < 1) (x : hull a) :
    symbol a x = 0 ∨ symbol a x = 1 := by
  let f := fun w : ℤ → ℝ => a + w 0 - w 1
  have hf : Continuous f := (continuous_const.add (continuous_apply 0)).sub (continuous_apply 1)
  have hg : IsClosed {w | f w = 0 ∨ f w = 1} :=
    (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
  apply (closure_minimal (s := range (trajectory a)) _ hg) x.property
  rintro _ ⟨t, rfl⟩
  obtain ⟨k, hk⟩ := Int.fract_add t a
  rw [Int.fract_eq_self.mpr ⟨ha.le, hb⟩] at hk
  have h1 : (-2 : ℝ) < k := by
    linarith [Int.fract_nonneg (t+a), Int.fract_lt_one t]
  have h2 : (k : ℝ) < 1 := by
    linarith [Int.fract_nonneg t, Int.fract_lt_one (t+a)]
  have hl : -2 < k := by exact_mod_cast h1
  have hr : k < 1 := by exact_mod_cast h2
  simp only [mem_setOf, f, trajectory, Int.cast_zero, Int.cast_one, zero_mul,
    one_mul, add_zero]
  rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl
  · left
    simp only [Int.cast_zero] at hk
    linarith
  · right
    simp only [Int.cast_neg, Int.cast_one] at hk
    linarith

def mechanical {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    Coding (nextPhase a) (symbol a) where
  slope := a
  pos := ha
  small := hb
  phase := fun x => x.val 0
  continuous_phase := (continuous_apply 0).comp continuous_subtype_val
  carry := by intro x; rfl

theorem q7_mechanical {a l₀ l₁ m₀ m₁ : ℝ} (ha : 0 < a) (hb : a < 1)
    (h₀ : 0 < l₀) (h₁ : 0 < l₁) (k₀ : 0 < m₀) (k₁ : 0 < m₁) :
    Equivalent (nextPhase a) (tileRoof (symbol a) l₀ l₁) (tileRoof (symbol a) m₀ m₁) :=
  q7 (mechanical ha hb) h₀ h₁ k₀ k₁

theorem q10_mechanical {a l₀ l₁ : ℝ} (ha : 0 < a) (hb : a < 1)
    (h₀ : 0 < l₀) (h₁ : 0 < l₁) :
    HasCircleFactor (flow (nextPhase a) (tileRoof (symbol a) l₀ l₁)) ∧
    ¬ Mixing (flow (nextPhase a) (tileRoof (symbol a) l₀ l₁)) :=
  ⟨q10 (mechanical ha hb) h₀ h₁, factor_not_mixing (q10 (mechanical ha hb) h₀ h₁)⟩

theorem phase_bounds {a : ℝ} (x : hull a) (i : ℤ) : x.val i ∈ Icc (0:ℝ) 1 := by
  apply (closure_minimal (s := range (trajectory a)) _
    (isClosed_Icc.preimage (continuous_apply i))) x.property
  rintro _ ⟨t, rfl⟩
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

instance hull_compact (a : ℝ) : CompactSpace (hull a) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ_pi (fun i : ℤ => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    isClosed_closure
  exact fun z hz i _ => phase_bounds ⟨z,hz⟩ i

theorem continuous_next (a : ℝ) : Continuous (nextPhase a) :=
  continuous_induced_rng.mpr (continuous_pi fun i =>
    (continuous_apply (i+1)).comp continuous_subtype_val)

def readWord (a : ℝ) (x : hull a) (i : ℤ) := a + x.val i - x.val (i+1)

theorem read_continuous (a : ℝ) : Continuous (readWord a) :=
  continuous_pi fun i => (continuous_const.add
    ((continuous_apply i).comp continuous_subtype_val)).sub
    ((continuous_apply (i+1)).comp continuous_subtype_val)

theorem read_shift (a : ℝ) (x : hull a) (i : ℤ) :
    readWord a (nextPhase a x) i = readWord a x (i+1) := rfl

theorem read_mechanical (a t : ℝ) (i : ℤ) :
    readWord a ⟨trajectory a t, subset_closure (mem_range_self t)⟩ i =
      (⌊t+(i+1:ℤ)*a⌋ : ℝ) - (⌊t+i*a⌋ : ℝ) := by
  simp only [readWord, trajectory, Int.fract, Int.cast_add, Int.cast_one]
  ring

/-- It suffices that each phase trajectory comes arbitrarily close to
the lower endpoint. For irrational slope this follows by dense rotation. -/
theorem read_injective {a : ℝ} (hd : ∀ x : hull a, 0 ∈ closure (range x.val)) :
    Function.Injective (readWord a) := by
  have cmp : ∀ x y : hull a, readWord a x = readWord a y → ∀ i, y.val i ≤ x.val i := by
    intro x y he
    have hc : ∀ i : ℤ, y.val (i+1) - x.val (i+1) = y.val i - x.val i := by
      intro i
      have hh := congrFun he i
      unfold readWord at hh
      linarith
    have hk : ∀ i : ℤ, y.val i - x.val i = y.val 0 - x.val 0 := by
      intro i
      induction i using Int.induction_on with
      | zero => rfl
      | succ i ih => exact (hc _).trans ih
      | pred i ih =>
        rw [← hc, sub_add_cancel]
        exact ih
    have hs : range y.val ⊆ Ici (y.val 0 - x.val 0) := by
      rintro _ ⟨j,rfl⟩
      exact show y.val 0 - x.val 0 ≤ y.val j by rw [← hk j]; exact sub_le_self _ (phase_bounds x j).1
    have h0 : y.val 0 - x.val 0 ≤ 0 := closure_minimal hs isClosed_Ici (hd y)
    exact fun i => sub_nonpos.mp ((hk i).trans_le h0)
  intro x y he
  exact Subtype.ext (funext fun i => le_antisymm (cmp y x he.symm i) (cmp x y he i))

end TilingFlows
