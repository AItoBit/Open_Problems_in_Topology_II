import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic

/-!
# A concrete model for U_{0,1,2,3} (Pestov, Chapter 44, Question 30)

At each natural number read a coded finite list of proposed distances to
earlier vertices. Missing entries get the neutral value 2. Accept this row
if it passes the triangle tests, and otherwise use the constant row 2.
-/

open Set

namespace TopologyII.Pestov

noncomputable section
open Classical

/-- Conditions for distances from a new point. -/
def Valid (d : ℕ → ℕ → ℕ) (S : Set ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i ∈ S, 1 ≤ f i ∧ f i ≤ 3 ∧ ∀ j ∈ S,
    f i ≤ f j + d i j ∧ d i j ≤ f i + f j

def request (n i : ℕ) : ℕ :=
  let L := (Encodable.decode (α := List ℕ) (Nat.unpair n).2).getD []
  (L[i]?).getD 2

def sym (R : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i = j then 0 else R (max i j) (min i j)

/-- Recursion only uses the principal submatrix on the earlier points. -/
def row (n : ℕ) : ℕ → ℕ :=
  if Valid (sym (fun k => if _h : k < n then row k else fun _ => 0))
    (Iio n) (request n) then request n else fun _ => 2
termination_by n

def d : ℕ → ℕ → ℕ := sym row

theorem row_rule (n : ℕ) :
    row n = if Valid d (Iio n) (request n) then request n else fun _ => 2 := by
  let R := fun k => if k < n then row k else fun _ => 0
  have eq : ∀ i ∈ Iio n, ∀ j ∈ Iio n, sym R i j = d i j := by
    intro i hi j hj
    have lt : max i j < n := max_lt hi hj
    simp [sym,d,R,lt]
  have iff : Valid (sym R) (Iio n) (request n) ↔ Valid d (Iio n) (request n) := by
    constructor <;> intro H i hi <;>
      refine ⟨(H i hi).1,(H i hi).2.1,fun j hj => ?_⟩ <;>
      simpa only [eq i hi j hj] using (H i hi).2.2 j hj
  rw [row]
  change (if Valid (sym R) (Iio n) (request n) then request n else fun _ => 2) = _
  rw [iff]

theorem d_self (i : ℕ) : d i i = 0 := by simp [d,sym]

theorem d_comm (i j : ℕ) : d i j = d j i := by
  simp [d,sym,eq_comm,max_comm,min_comm]

theorem d_row {i n : ℕ} (h : i < n) : d n i = row n i := by
  simp [d,sym,h.ne',max_eq_left h.le,min_eq_right h.le]

theorem row_bounds {i n : ℕ} (h : i < n) : 1 ≤ row n i ∧ row n i ≤ 3 := by
  rw [row_rule]
  split
  · next ok => exact ⟨(ok i h).1,(ok i h).2.1⟩
  · simp

theorem bounds {i j : ℕ} (h : i ≠ j) : 1 ≤ d i j ∧ d i j ≤ 3 := by
  rcases lt_or_gt_of_ne h with lt|gt
  · rw [d_comm,d_row lt]; exact row_bounds lt
  · rw [d_row gt]; exact row_bounds gt

theorem d_zero {i j : ℕ} : d i j = 0 ↔ i = j := by
  constructor
  · intro eq
    by_contra hn
    have b := bounds hn
    omega
  · rintro rfl; exact d_self _

theorem d_le (i j : ℕ) : d i j ≤ 3 := by
  by_cases h : i = j
  · subst j; rw [d_self]; decide
  · exact (bounds h).2

theorem row_valid (n : ℕ) : Valid d (Iio n) (row n) := by
  rw [row_rule]
  split
  · assumption
  · intro i _; refine ⟨by simp,by simp,fun j _ => ?_⟩
    have b := d_le i j
    dsimp only; omega

theorem triangle (i j k : ℕ) : d i k ≤ d i j + d j k := by
  by_cases ij : i = j
  · subst j; simp [d_self]
  by_cases ik : i = k
  · subst k; simp [d_self]
  by_cases jk : j = k
  · subst k; simp [d_self]
  rcases lt_or_gt_of_ne ij with hi|hj
  · rcases lt_or_gt_of_ne jk with hj|hk
    · have h := ((row_valid k i (hi.trans hj)).2.2 j hj).1
      rw [d_comm i k,d_row (hi.trans hj),d_comm j k,d_row hj]
      omega
    · have h := ((row_valid j i hi).2.2 k hk).2
      rw [d_comm i j,d_row hi,d_row hk]
      exact h
  · rcases lt_or_gt_of_ne ik with l|g
    · have h := ((row_valid k i l).2.2 j (hj.trans l)).1
      rw [d_comm i k,d_row l,d_comm j k,d_row (hj.trans l)]
      omega
    · have h := ((row_valid i k g).2.2 j hj).1
      rw [d_row g,d_row hj,d_comm j k]
      exact h

def model : MetricSpace ℕ where
  dist i j := d i j
  dist_self i := by simp [d_self]
  dist_comm i j := by rw [d_comm]
  dist_triangle i j k := by rw [← Nat.cast_add]; exact Nat.cast_le.mpr (triangle i j k)
  eq_of_dist_eq_zero := fun eq => d_zero.mp (Nat.cast_eq_zero.mp eq)

/-- The only forbidden triangle on three different points has side lengths
1,1,3. Filling unspecified entries by 2 is consequently always safe. -/
theorem fill (S : Set ℕ) (f : ℕ → ℕ) (ok : Valid d S f) :
    Valid d univ (fun i => if i ∈ S then f i else 2) := by
  let a := fun i => if i ∈ S then f i else 2
  have b : ∀ i, 1 ≤ a i ∧ a i ≤ 3 := by
    intro i
    by_cases h : i ∈ S
    · simp only [a,if_pos h]; exact ⟨(ok i h).1,(ok i h).2.1⟩
    · simp [a,h]
  change Valid d univ a
  intro i _
  refine ⟨(b i).1,(b i).2,fun j _ => ?_⟩
  by_cases e : i = j
  · subst j; simp [d_self]
  have bd := bounds e
  have bi := b i
  have bj := b j
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · simp only [a,if_pos hi,if_pos hj]; exact (ok i hi).2.2 j hj
    · have e : a j = 2 := if_neg hj
      omega
  · have e : a i = 2 := if_neg hi
    omega

/-- Every admissible finite assignment is realized arbitrarily far out. -/
theorem extension (S : Set ℕ) (fin : S.Finite) (f : ℕ → ℕ) (ok : Valid d S f) (N : ℕ) :
    ∃ n > N, n ∉ S ∧ ∀ i ∈ S, d n i = f i := by
  obtain ⟨b,hb⟩ := fin.bddAbove
  let a := fun i => if i ∈ S then f i else 2
  let L := List.ofFn (fun i : Fin (b+1) => a i.val)
  let n := Nat.pair (max N b + 1) (Encodable.encode L)
  have above : max N b + 1 ≤ n := Nat.left_le_pair _ _
  have req : request n = a := by
    funext i
    simp only [request,n,Nat.unpair_pair,Encodable.encodek,Option.getD_some,L,
      List.getElem?_ofFn]
    split
    · rfl
    · next hi =>
      have hn : i ∉ S := fun h => hi (Nat.lt_succ_of_le (hb h))
      exact (if_neg hn).symm
  have valid : Valid d (Iio n) (request n) := by
    rw [req]
    exact fun i _ => ⟨(fill S f ok i trivial).1,(fill S f ok i trivial).2.1,
      fun j _ => (fill S f ok i trivial).2.2 j trivial⟩
  refine ⟨n,by omega,fun hn => ?_,fun i hi => ?_⟩
  · have u : n ≤ b := hb hn
    omega
  · have u : i ≤ b := hb hi
    rw [d_row (show i < n by omega),row_rule,if_pos valid,req]
    exact if_pos hi

/-- A finite partial isometry, represented by its graph. -/
def PartialIso (P : Set (ℕ × ℕ)) : Prop :=
  P.Finite ∧ ∀ a ∈ P, ∀ b ∈ P, d a.1 b.1 = d a.2 b.2

theorem add_left {P : Set (ℕ × ℕ)} (h : PartialIso P) (x : ℕ) :
    ∃ Q, PartialIso Q ∧ P ⊆ Q ∧ ∃ y, (x,y) ∈ Q := by
  by_cases done : ∃ y, (x,y) ∈ P
  · exact ⟨P,h,Subset.rfl,done⟩
  let S := Prod.snd '' P
  choose a ha using fun i : S => i.property
  let f := fun i : ℕ => if e : i ∈ S then d x (a ⟨i,e⟩).1 else 2
  have formula : ∀ p ∈ P, f p.2 = d x p.1 := by
    intro p hp
    have ep : p.2 ∈ S := mem_image_of_mem _ hp
    have eq := h.2 (a ⟨p.2,ep⟩) (ha _).1 p hp
    rw [(ha ⟨p.2,ep⟩).2] at eq
    have e : (a ⟨p.2,ep⟩).1 = p.1 := d_zero.mp (eq.trans (d_self _))
    dsimp only [f]
    rw [dif_pos ep,e]
  have ok : Valid d S f := by
    rintro _ ⟨p,hp,rfl⟩
    have ne : x ≠ p.1 := fun e => done ⟨p.2,e.symm ▸ hp⟩
    rw [formula p hp]
    refine ⟨(bounds ne).1,(bounds ne).2,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [formula q hq,← h.2 p hp q hq]
    exact ⟨by rw [d_comm p.1 q.1]; exact triangle _ _ _,
      by rw [d_comm x p.1]; exact triangle _ _ _⟩
  obtain ⟨y,_,_,hy⟩ := extension S (h.1.image _) f ok 0
  have iso : ∀ p ∈ P, d x p.1 = d y p.2 := fun p hp =>
    (formula p hp).symm.trans (hy p.2 (mem_image_of_mem _ hp)).symm
  refine ⟨insert (x,y) P,⟨h.1.insert _,?_⟩,subset_insert _ _,y,mem_insert _ _⟩
  rintro a (rfl|ha) b (rfl|hb)
  · simp [d_self]
  · exact iso b hb
  · rw [d_comm,d_comm a.2]; exact iso a ha
  · exact h.2 a ha b hb

theorem PartialIso.swap {P : Set (ℕ × ℕ)} (h : PartialIso P) :
    PartialIso (Prod.swap '' P) := by
  refine ⟨h.1.image _,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact (h.2 a ha b hb).symm

theorem step (P : {P // PartialIso P}) (x : ℕ) :
    ∃ Q : {Q // PartialIso Q}, P.val ⊆ Q.val ∧ (∃ y, (x,y) ∈ Q.val) ∧
        ∃ y, (y,x) ∈ Q.val := by
  obtain ⟨A,hA,pa,y,xy⟩ := add_left P.property x
  obtain ⟨B,hB,ab,z,xz⟩ := add_left hA.swap x
  have sub : A ⊆ Prod.swap '' B := fun p hp =>
    ⟨p.swap,ab (mem_image_of_mem _ hp),rfl⟩
  exact ⟨⟨_,hB.swap⟩,pa.trans sub,⟨y,sub xy⟩,z,⟨(x,z),xz,rfl⟩⟩

/-- Every finite partial isometry of this concrete model extends to a
surjective isometry. The graph at stage n+1 covers n on both sides. -/
theorem ultrahomogeneous {P : Set (ℕ × ℕ)} (h : PartialIso P) :
    ∃ e : ℕ ≃ ℕ, (∀ a ∈ P, e a.1 = a.2) ∧ ∀ i j, d (e i) (e j) = d i j := by
  choose extend he using step
  let chain : ℕ → {P // PartialIso P} := Nat.rec ⟨P,h⟩ fun n Q => extend Q n
  have inc : Monotone (fun n => (chain n).val) :=
    monotone_nat_of_le_succ (fun n => (he (chain n) n).1)
  let R := ⋃ n : ℕ, (chain n).val
  have iso : ∀ a ∈ R, ∀ b ∈ R, d a.1 b.1 = d a.2 b.2 := by
    intro a ha b hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (chain (max i j)).property.2 a (inc (le_max_left _ _) hi)
      b (inc (le_max_right _ _) hj)
  have dom : ∀ i, ∃ j, (i,j) ∈ R := by
    intro i
    obtain ⟨j,hj⟩ := (he (chain i) i).2.1
    exact ⟨j,mem_iUnion.mpr ⟨i+1,hj⟩⟩
  choose f hf using dom
  have eq : ∀ a ∈ R, f a.1 = a.2 := fun a ha =>
    d_zero.mp ((iso _ (hf a.1) a ha).symm.trans (d_self _))
  have preserve : ∀ i j, d (f i) (f j) = d i j := fun i j =>
    (iso _ (hf i) _ (hf j)).symm
  have inj : Function.Injective f := by
    intro i j e
    exact d_zero.mp ((preserve i j).symm.trans (d_zero.mpr e))
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := (he (chain j) j).2.2
    exact ⟨i,eq (i,j) (mem_iUnion.mpr ⟨j+1,hi⟩)⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,fun a ha =>
    eq a (mem_iUnion.mpr ⟨0,ha⟩),preserve⟩

section Universal

variable {X : Type*}

/-- Any integer-valued metric taking values in {0,1,2,3}. -/
structure Spectrum (D : X → X → ℕ) : Prop where
  zero : ∀ i j, D i j = 0 ↔ i = j
  comm : ∀ i j, D i j = D j i
  triangle : ∀ i j k, D i k ≤ D i j + D j k
  bound : ∀ i j, D i j ≤ 3

variable {D : X → X → ℕ}

def PartialMap (D : X → X → ℕ) (P : Set (X × ℕ)) : Prop :=
  P.Finite ∧ ∀ a ∈ P, ∀ b ∈ P, D a.1 b.1 = d a.2 b.2

theorem advance (met : Spectrum D) (P : {P // PartialMap D P}) (x : X) :
    ∃ Q : {Q // PartialMap D Q}, P.val ⊆ Q.val ∧ ∃ y, (x,y) ∈ Q.val := by
  by_cases done : ∃ y, (x,y) ∈ P.val
  · exact ⟨P,Subset.rfl,done⟩
  let S := Prod.snd '' P.val
  choose a ha using fun i : S => i.property
  let f := fun i : ℕ => if e : i ∈ S then D x (a ⟨i,e⟩).1 else 2
  have formula : ∀ p ∈ P.val, f p.2 = D x p.1 := by
    intro p hp
    have ep : p.2 ∈ S := mem_image_of_mem _ hp
    have eq := P.property.2 (a ⟨p.2,ep⟩) (ha _).1 p hp
    rw [(ha ⟨p.2,ep⟩).2] at eq
    have e : (a ⟨p.2,ep⟩).1 = p.1 := (met.zero _ _).mp (eq.trans (d_self _))
    dsimp only [f]
    rw [dif_pos ep,e]
  have ok : Valid d S f := by
    rintro _ ⟨p,hp,rfl⟩
    have ne : x ≠ p.1 := fun e => done ⟨p.2,e.symm ▸ hp⟩
    rw [formula p hp]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (mt (met.zero _ _).mp ne),met.bound _ _,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [formula q hq,← P.property.2 p hp q hq]
    exact ⟨by rw [met.comm p.1 q.1]; exact met.triangle _ _ _,
      by rw [met.comm x p.1]; exact met.triangle _ _ _⟩
  obtain ⟨y,_,_,hy⟩ := extension S (P.property.1.image _) f ok 0
  have iso : ∀ p ∈ P.val, D x p.1 = d y p.2 := fun p hp =>
    (formula p hp).symm.trans (hy p.2 (mem_image_of_mem _ hp)).symm
  refine ⟨⟨insert (x,y) P.val,⟨P.property.1.insert _,?_⟩⟩,subset_insert _ _,y,mem_insert _ _⟩
  rintro a (rfl|ha) b (rfl|hb)
  · exact ((met.zero x x).mpr rfl).trans (d_self y).symm
  · exact iso b hb
  · rw [met.comm,d_comm]; exact iso a ha
  · exact P.property.2 a ha b hb

/-- All countable spaces with the indicated distance set embed in the model. -/
theorem universal [Countable X] (met : Spectrum D) :
    ∃ f : X → ℕ, Function.Injective f ∧ ∀ i j, D i j = d (f i) (f j) := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact ⟨fun _ => 0,fun {i} => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨z,hz⟩ := exists_surjective_nat X
    choose extend he using advance met
    let chain : ℕ → {P // PartialMap D P} := Nat.rec
      ⟨∅,finite_empty,by simp⟩ fun n Q => extend Q (z n)
    have inc : Monotone (fun n => (chain n).val) :=
      monotone_nat_of_le_succ (fun n => (he (chain n) (z n)).1)
    let R := ⋃ n : ℕ, (chain n).val
    have iso : ∀ a ∈ R, ∀ b ∈ R, D a.1 b.1 = d a.2 b.2 := by
      intro a ha b hb
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      obtain ⟨j,hj⟩ := mem_iUnion.mp hb
      exact (chain (max i j)).property.2 a (inc (le_max_left _ _) hi)
        b (inc (le_max_right _ _) hj)
    have dom : ∀ i, ∃ j, (i,j) ∈ R := by
      intro i
      obtain ⟨k,rfl⟩ := hz i
      obtain ⟨j,hj⟩ := (he (chain k) (z k)).2
      exact ⟨j,mem_iUnion.mpr ⟨k+1,hj⟩⟩
    choose f hf using dom
    have preserve : ∀ i j, D i j = d (f i) (f j) := fun i j => iso _ (hf i) _ (hf j)
    exact ⟨f,fun {i j} e => (met.zero i j).mp ((preserve i j).trans (d_zero.mpr e)),preserve⟩

end Universal

#print axioms row_rule
#print axioms d_self
#print axioms d_comm
#print axioms d_row
#print axioms row_bounds
#print axioms bounds
#print axioms d_zero
#print axioms d_le
#print axioms row_valid
#print axioms triangle
#print axioms fill
#print axioms extension
#print axioms add_left
#print axioms PartialIso.swap
#print axioms step
#print axioms ultrahomogeneous
#print axioms advance
#print axioms universal

end
end TopologyII.Pestov
