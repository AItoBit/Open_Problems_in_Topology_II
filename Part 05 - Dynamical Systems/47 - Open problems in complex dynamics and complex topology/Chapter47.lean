import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential itineraries, cosine escape and rational dynamics
Robert L. Devaney, Chapter 47. See the accompanying notes for the
distinction between the checked algebra and the external rigidity theorem.
-/

open Filter Topology Function Set Complex
open scoped OnePoint ComplexConjugate

namespace TopologyII.Chapter47
noncomputable section

/-! ## Problems 4 and 5 -/

def exponential (c z : ℂ) := c * Complex.exp z

def strip (j : ℤ) := {z : ℂ |
  (2 * j - 1 : ℝ) * Real.pi < z.im ∧ z.im < (2 * j + 1 : ℝ) * Real.pi}

def itinerary (c : ℂ) (s : ℕ → ℤ) : Set ℂ :=
  {z | ∀ n : ℕ, (exponential c)^[n] z ∈ strip (s n)}

def majorant (c : ℂ) (t : ℝ) := ‖c‖ * Real.exp t

theorem iter_bound (c z : ℂ) (t : ℝ) (hz : ‖z‖ ≤ t) (n : ℕ) :
    ‖(exponential c)^[n] z‖ ≤ (majorant c)^[n] t := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply' (majorant c)]
    unfold exponential majorant
    rw [norm_mul, norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((re_le_norm _).trans ih))
      (norm_nonneg _)

/-- Some formal addresses have empty realization sets. -/
theorem unrealized (c : ℂ) : ∃ s : ℕ → ℤ, itinerary c s = ∅ := by
  have large (n : ℕ) : ∃ k : ℤ,
      (majorant c)^[n] (n : ℝ) < (2 * k - 1 : ℝ) * Real.pi := by
    obtain ⟨k, hk⟩ := exists_int_gt (((majorant c)^[n] (n : ℝ) / Real.pi + 1) / 2)
    exact ⟨k, (div_lt_iff₀ Real.pi_pos).mp (by linarith)⟩
  choose s hs using large
  refine ⟨s, eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
  exact (not_lt_of_ge ((im_le_norm _).trans (iter_bound c z n hn.le n)))
    ((hs n).trans (hz n).1)

/-! ## Problem 6 -/

def cosine (μ : ℝ) (z : ℂ) := (μ : ℂ) * I * Complex.cos z

def axis (μ y : ℝ) := μ * Real.cosh y

theorem axis_semiconj (μ : ℝ) :
    Semiconj (fun y : ℝ => (y : ℂ) * I) (axis μ) (cosine μ) := by
  intro y
  dsimp [cosine, axis]
  rw [Complex.cos_mul_I, Complex.ofReal_mul, Complex.ofReal_cosh]
  ring

theorem cosh_bound {x : ℝ} (hx : 0 ≤ x) :
    1 + x^2/2 + 5*x^4/128 ≤ Real.cosh x := by
  have double (y : ℝ) : Real.cosh y = 2 * Real.cosh (y/2)^2 - 1 := by
    have hh := Real.cosh_two_mul (y/2)
    rw [show 2 * (y/2) = y by ring] at hh
    linarith [Real.cosh_sq_sub_sinh_sq (y/2)]
  have hs : x/4 ≤ Real.sinh (x/4) := Real.self_le_sinh_iff.mpr (by linarith)
  have h1 : 1 + (x/4)^2 * 2 ≤ Real.cosh (x/2) := by
    have hh := Real.cosh_two_mul (x/4)
    rw [show 2 * (x/4) = x/2 by ring] at hh
    nlinarith [Real.cosh_sq_sub_sinh_sq (x/4)]
  have h3 : 1 + (x/2)^2/2 + (x/2)^4/32 ≤ Real.cosh (x/2) := by
    have he := Real.cosh_two_mul (x/8)
    rw [show 2 * (x/8) = x/4 by ring] at he
    have h4 : 1 + (x/8)^2 * 2 ≤ Real.cosh (x/4) := by
      have hh : x/8 ≤ Real.sinh (x/8) := Real.self_le_sinh_iff.mpr (by linarith)
      nlinarith [Real.cosh_sq_sub_sinh_sq (x/8)]
    rw [double (x/2), show x/2/2=x/4 by ring]
    nlinarith [sq_nonneg x]
  rw [double x]
  nlinarith [sq_nonneg (Real.cosh (x/2) - 1 - x^2/8),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]

/-- A rational certificate that 0.67 lies strictly on the escape side. -/
theorem axis_increase {μ x : ℝ} (hμ : 67/100 ≤ μ) (hx : 0 ≤ x) :
    x + 1/1000 ≤ axis μ x := by
  unfold axis
  apply le_trans _ (mul_le_mul_of_nonneg_right hμ (Real.cosh_pos x).le)
  nlinarith [cosh_bound hx, sq_nonneg (x^2-36/25), sq_nonneg (x-20000/16415)]

theorem cosine_escape {μ : ℝ} (hμ : 67/100 ≤ μ) :
    Tendsto (fun n : ℕ => ((cosine μ)^[n] 0).im) atTop atTop := by
  have h (n : ℕ) : (n : ℝ) * (1/1000) ≤ (axis μ)^[n] 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', Nat.cast_succ]
      have h0 : 0 ≤ (axis μ)^[n] 0 := le_trans (by positivity) ih
      linarith [axis_increase hμ h0]
  have he (n : ℕ) : ((cosine μ)^[n] 0).im = (axis μ)^[n] 0 := by
    have h' := (axis_semiconj μ).iterate_right n 0
    simpa using (congrArg Complex.im h').symm
  exact tendsto_atTop_mono (fun n => (h n).trans_eq (he n).symm)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num))

/-! ## Problems 7 and 8 -/

abbrev Sphere := OnePoint ℂ

/-- 0 is a pole. The intended application has n ≥ 2 and c ≠ 0. -/
def rational (n : ℕ) (c : ℂ) : Sphere → Sphere :=
  OnePoint.rec ∞ fun z => if z = 0 then ∞ else ↑(z^n + c / z^n)

def escaping (F : Sphere → Sphere) :=
  {z | Tendsto (fun n : ℕ => F^[n] z) atTop (𝓝 ∞)}

/-- The boundary definition from p. 474. -/
def julia (F : Sphere → Sphere) := frontier (escaping F)

theorem julia_image {F G : Sphere → Sphere} {e : Sphere ≃ₜ Sphere}
    (hi : e ∞ = ∞) (h : Semiconj e F G) : e '' julia F = julia G := by
  have he (z : Sphere) : z ∈ escaping F ↔ e z ∈ escaping G := by
    constructor
    · intro hz
      have ht := (e.continuous.tendsto ∞).comp hz
      rw [hi] at ht
      have heq : e ∘ (fun n : ℕ => F^[n] z) = fun n : ℕ => G^[n] (e z) :=
        funext fun n => h.iterate_right n z
      rw [heq] at ht
      exact ht
    · intro hz
      have ht := (e.symm.continuous.tendsto ∞).comp hz
      have hinv : e.symm ∞ = ∞ := e.symm_apply_eq.mpr hi.symm
      rw [hinv] at ht
      have heq : e.symm ∘ (fun n : ℕ => G^[n] (e z)) = fun n : ℕ => F^[n] z :=
        funext fun n => e.symm_apply_eq.mpr (h.iterate_right n z).symm
      rw [heq] at ht
      exact ht
  have him : e '' escaping F = escaping G := by
    ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    constructor
    · rintro ⟨y, hy, heq⟩
      exact (he x).mp (e.injective heq ▸ hy)
    · exact fun hz => ⟨x, (he x).mpr hz, rfl⟩
  unfold julia
  rw [e.image_frontier, him]

def rotation (a : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (Homeomorph.mulLeft₀ a ha).onePointCongr

def reflection : Sphere ≃ₜ Sphere :=
  (show ℂ ≃ₜ ℂ from
    { toFun := conj
      invFun := conj
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := Complex.continuous_conj
      continuous_invFun := Complex.continuous_conj }).onePointCongr

theorem rotation_conj {n : ℕ} (c a : ℂ) (ha : a ≠ 0) (hn : a^n = a) :
    Semiconj (rotation a ha) (rational n c) (rational n (a^2*c)) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OnePoint.map (fun x => a * x)
      (if z = 0 then ∞ else ↑(z^n+c/z^n)) =
        if a*z = 0 then ∞ else ↑((a*z)^n+(a^2*c)/(a*z)^n)
    by_cases hz : z = 0
    · simp [hz]
    rw [if_neg hz, if_neg (mul_ne_zero ha hz), OnePoint.map_some, mul_pow, hn]
    congr 1
    have hz' := pow_ne_zero n hz
    field_simp

theorem reflection_conj (n : ℕ) (c : ℂ) :
    Semiconj reflection (rational n c) (rational n (conj c)) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change OnePoint.map (fun x : ℂ => conj x)
      (if z = 0 then ∞ else ↑(z^n+c/z^n)) =
        if conj z = 0 then ∞ else OnePoint.some ((conj z)^n+(conj c)/(conj z)^n)
    by_cases hz : z = 0 <;> simp [hz]

/-- The sufficient center symmetries in the Escape Time Conjugacy
Theorem. In fact they conjugate the maps on the full sphere. -/
theorem center_symmetry {n : ℕ} (hn : 2 ≤ n) (c a : ℂ) (ha : a^(n-1) = 1)
    {d : ℂ} (hd : d = a^2*c ∨ d = a^2*conj c) :
    ∃ e : Sphere ≃ₜ Sphere, e ∞ = ∞ ∧ Semiconj e (rational n c) (rational n d) ∧
      e '' julia (rational n c) = julia (rational n d) := by
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_pow (show n-1 ≠ 0 by omega)] at ha
    exact zero_ne_one ha
  have hpow : a^n = a := by
    calc
      _ = a^(n-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = a := by rw [pow_succ, ha, one_mul]
  rcases hd with rfl | rfl
  · have h := rotation_conj c a ha0 hpow
    exact ⟨rotation a ha0, rfl, h, julia_image rfl h⟩
  · let e := reflection.trans (rotation a ha0)
    have h : Semiconj e (rational n c) (rational n (a^2*conj c)) := by
      intro z
      exact (congrArg (rotation a ha0) (reflection_conj n c z)).trans
        (rotation_conj (conj c) a ha0 hpow (reflection z))
    exact ⟨e, rfl, h, julia_image rfl h⟩

#print axioms unrealized
#print axioms cosine_escape
#print axioms center_symmetry

end
end TopologyII.Chapter47
