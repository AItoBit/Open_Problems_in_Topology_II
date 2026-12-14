import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Chapter 48, Question 5. The integral pullback and the elementary
lifts used in the decision procedure. -/
noncomputable section
namespace Twist
open Matrix

def R : Subring (ℤ × ℤ) where
  carrier := {x | (x.1 : ZMod 2) = x.2}
  zero_mem' := by rfl
  one_mem' := by rfl
  add_mem' := by
    intro x y hx hy
    change ((x.1 + y.1 : ℤ) : ZMod 2) = ((x.2 + y.2 : ℤ) : ZMod 2)
    rw [Int.cast_add,Int.cast_add]
    exact congrArg₂ (· + ·) hx hy
  mul_mem' := by
    intro x y hx hy
    change ((x.1 * y.1 : ℤ) : ZMod 2) = ((x.2 * y.2 : ℤ) : ZMod 2)
    rw [Int.cast_mul,Int.cast_mul]
    exact congrArg₂ (· * ·) hx hy
  neg_mem' := by
    intro x hx
    change ((-x.1 : ℤ) : ZMod 2) = ((-x.2 : ℤ) : ZMod 2)
    rw [Int.cast_neg,Int.cast_neg]
    exact congrArg Neg.neg hx

def plus : R →+* ℤ := (RingHom.fst ℤ ℤ).comp R.subtype
def minus : R →+* ℤ := (RingHom.snd ℤ ℤ).comp R.subtype

/-- The images of t and 1 satisfy t² = 1. -/
def t : R := ⟨(1,-1),by
  change ((1 : ℤ) : ZMod 2) = ((-1 : ℤ) : ZMod 2)
  decide⟩

theorem t_sq : t * t = 1 := by
  apply Subtype.ext
  exact Prod.ext (one_mul (1 : ℤ)) (neg_one_mul (-1 : ℤ) |>.trans (neg_neg _))

/-- The standard basis of the integral group ring of order two. -/
theorem coordinates (x : R) : ∃! ab : ℤ × ℤ, x = ab.1 + ab.2 * t := by
  have he : ((x.val.1 : ℤ) : ZMod 2) = (x.val.2 : ZMod 2) := x.property
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp he)
  change x.val.2 - x.val.1 = 2 * k at hk
  refine ⟨(x.val.1 + k,-k),?_,?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · change x.val.1 = x.val.1 + k + -k * 1
      ring
    · change x.val.2 = x.val.1 + k + -k * -1
      omega
  · rintro ⟨a,b⟩ h
    have hu := congrArg plus h
    have hv := congrArg minus h
    simp only [map_add,map_mul,map_intCast] at hu hv
    change x.val.1 = a + b * 1 at hu
    change x.val.2 = a + b * -1 at hv
    apply Prod.ext <;> dsimp <;> omega

variable {n : Type} [Fintype n] [DecidableEq n]
abbrev Mat (n S : Type) := Matrix n n S

def SLMove {S : Type} [CommRing S] (A B P Q : Mat n S) : Prop :=
  P.det = 1 ∧ Q.det = 1 ∧ P * A = B * Q

def Compatible (A B : Mat n ℤ) : Prop := ∀ i j, (A i j : ZMod 2) = B i j

def glue (A B : Mat n ℤ) (h : Compatible A B) : Mat n R :=
  Matrix.of fun i j => ⟨(A i j,B i j),h i j⟩

theorem component (u : R →+* ℤ) {A B P Q : Mat n R} (h : SLMove A B P Q) :
    SLMove (u.mapMatrix A) (u.mapMatrix B) (u.mapMatrix P) (u.mapMatrix Q) := by
  unfold SLMove
  rw [← u.map_det,← u.map_det,h.1,h.2.1,map_one,← map_mul,← map_mul,h.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem glue_move {A B P Q : Mat n R}
    (hu : SLMove (plus.mapMatrix A) (plus.mapMatrix B) (plus.mapMatrix P) (plus.mapMatrix Q))
    (hv : SLMove (minus.mapMatrix A) (minus.mapMatrix B) (minus.mapMatrix P) (minus.mapMatrix Q)) :
    SLMove A B P Q := by
  unfold SLMove at *
  rw [← plus.map_det,← plus.map_det,← map_mul,← map_mul] at hu
  rw [← minus.map_det,← minus.map_det,← map_mul,← map_mul] at hv
  refine ⟨Subtype.ext (Prod.ext hu.1 hv.1),Subtype.ext (Prod.ext hu.2.1 hv.2.1),?_⟩
  exact Matrix.ext fun i j => Subtype.ext (Prod.ext (congrFun (congrFun hu.2.2 i) j)
    (congrFun (congrFun hv.2.2 i) j))

/-- Exact reduction to two integral problems coupled only by parity. -/
theorem parity_reduction (A B : Mat n R) :
    (∃ P Q, SLMove A B P Q) ↔
      ∃ U V W Z : Mat n ℤ, Compatible U W ∧ Compatible V Z ∧
        SLMove (plus.mapMatrix A) (plus.mapMatrix B) U V ∧
        SLMove (minus.mapMatrix A) (minus.mapMatrix B) W Z := by
  constructor
  · rintro ⟨P,Q,h⟩
    exact ⟨_,_,_,_,fun i j => (P i j).property,fun i j => (Q i j).property,
      component plus h,component minus h⟩
  · rintro ⟨U,V,W,Z,hu,hv,h,k⟩
    exact ⟨glue U W hu,glue V Z hv,glue_move h k⟩

theorem entry_condition (d : n → ℤ) (P Q : Mat n ℤ) :
    P * diagonal d = diagonal d * Q ↔ ∀ i j, P i j * d j = d i * Q i j := by
  constructor
  · intro h i j
    rw [← mul_diagonal,← diagonal_mul,h]
  · intro h
    ext i j
    rw [mul_diagonal,diagonal_mul,h]

/-- Every admissible pair of elementary shears lifts with determinant one. -/
theorem lift_shear (d : n → ℤ) (i j : n) (h : i ≠ j) (a b : ℤ)
    (he : a * d j = d i * b) :
    SLMove (diagonal d) (diagonal d) (transvection i j a) (transvection i j b) := by
  refine ⟨det_transvection_of_ne _ _ h _,det_transvection_of_ne _ _ h _,?_⟩
  rw [entry_condition]
  intro k l
  by_cases hk : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := hk
    simpa [transvection,Matrix.one_apply,h] using he
  · by_cases hkl : k = l
    · subst l
      simp [transvection,Matrix.single_apply_of_ne _ _ _ _ _ hk]
    · simp [transvection,hkl,Matrix.single_apply_of_ne _ _ _ _ _ hk]

theorem compose {S : Type} [CommRing S] {A B C P Q U V : Mat n S}
    (h : SLMove A B P Q) (k : SLMove B C U V) : SLMove A C (U * P) (V * Q) := by
  unfold SLMove
  rw [det_mul,det_mul,h.1,h.2.1,k.1,k.2.1,one_mul,mul_assoc,h.2.2,
    ← mul_assoc,k.2.2,mul_assoc]
  exact ⟨rfl,rfl,rfl⟩

#print axioms coordinates
#print axioms parity_reduction
#print axioms lift_shear
#print axioms compose
end Twist
