import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Set.Finite.Lattice

/-! Chapter 60, Questions 1.3 and 1.4. Covers, products and ordinal bounds. -/
noncomputable section
namespace Lviv
open Set
open scoped Classical
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- Every layer is uniformly bounded and separated at the requested scale.
The positive gap is common to all distinct members of the layer. -/
def Layer (r : ℕ) (F : Set (Set X)) : Prop :=
  (∃ M : ℝ, ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M) ∧
  ∃ d : ℝ, (r : ℝ) < d ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B →
    ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y

def rectangles (F : Set (Set X)) (G : Set (Set Y)) : Set (Set (X × Y)) :=
  {C | ∃ A ∈ F, ∃ B ∈ G, A ×ˢ B = C}

theorem layer_prod {r s : ℕ} {F : Set (Set X)} {G : Set (Set Y)}
    (hf : Layer r F) (hg : Layer s G) (h : s ≤ r) :
    Layer s (rectangles F G) := by
  obtain ⟨⟨M,hm⟩,d,hd,hs⟩ := hf
  obtain ⟨⟨N,hn⟩,e,he,ht⟩ := hg
  constructor
  · refine ⟨max M N,?_⟩
    rintro _ ⟨A,ha,B,hb,rfl⟩ x hx y hy
    rw [Prod.dist_eq]
    exact max_le_max (hm _ ha _ hx.1 _ hy.1) (hn _ hb _ hx.2 _ hy.2)
  · refine ⟨min d e,lt_min (lt_of_le_of_lt (Nat.cast_le.mpr h) hd) he,?_⟩
    rintro _ ⟨A,ha,B,hb,rfl⟩ _ ⟨C,hc,D,hD,rfl⟩ hne x hx y hy
    rw [Prod.dist_eq]
    by_cases hAC : A = C
    · have hBD : B ≠ D := fun heq => hne (by rw [hAC,heq])
      exact (min_le_right _ _).trans ((ht B hb D hD hBD _ hx.2 _ hy.2).trans (le_max_right _ _))
    · exact (min_le_left _ _).trans ((hs A ha C hc hAC _ hx.1 _ hy.1).trans (le_max_left _ _))

omit [MetricSpace X] [MetricSpace Y] in
theorem rect_union (F : Set (Set X)) (G : Set (Set Y)) :
    ⋃₀ rectangles F G = (⋃₀ F) ×ˢ (⋃₀ G) := by
  ext x
  constructor
  · rintro ⟨_,⟨A,ha,B,hb,rfl⟩,hx⟩
    exact ⟨⟨A,ha,hx.1⟩,⟨B,hb,hx.2⟩⟩
  · rintro ⟨⟨A,ha,hx⟩,⟨B,hb,hy⟩⟩
    exact ⟨_,⟨A,ha,B,hb,rfl⟩,hx,hy⟩

/-- Finite indices need not be consecutive, as gaps may carry empty layers. -/
def APC (X : Type) [MetricSpace X] : Prop :=
  ∀ r : ℕ → ℕ, ∃ (I : Finset ℕ) (F : ℕ → Set (Set X)),
    (∀ i ∈ I, Layer (r i) (F i)) ∧ ∀ x : X, ∃ i ∈ I, x ∈ ⋃₀ F i

theorem question13 (hx : APC X) (hy : APC Y) : APC (X × Y) := by
  intro r
  choose J G hG hY using fun i => hy (fun j => r (Nat.pair i j))
  let s (i : ℕ) := (J i).sup (fun j => r (Nat.pair i j))
  obtain ⟨I,F,hF,hX⟩ := hx s
  refine ⟨I.biUnion (fun i => (J i).image (Nat.pair i)),
    fun n => rectangles (F (Nat.unpair n).1) (G (Nat.unpair n).1 (Nat.unpair n).2),?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,hmem⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hmem
    simp only [Nat.unpair_pair]
    exact layer_prod (hF i hi) (hG i j hj)
      (Finset.le_sup (f := fun j => r (Nat.pair i j)) hj)
  · intro x
    obtain ⟨i,hi,ha⟩ := hX x.1
    obtain ⟨j,hj,hb⟩ := hY i x.2
    exact ⟨Nat.pair i j,Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hj⟩,
      by simp only [Nat.unpair_pair,rect_union]; exact ⟨ha,hb⟩⟩

/-- Histories are written newest first. -/
inductive Layers (X : Type) [MetricSpace X] : List ℕ → Set X → Prop where
  | nil : Layers X [] ∅
  | cons {r rs A F} (h : Layer r F) (t : Layers X rs A) :
      Layers X (r :: rs) ((⋃₀ F) ∪ A)

theorem prepend {rs : List ℕ} {A : Set X} (h : Layers X rs A) (ts : List ℕ) :
    Layers X (ts ++ rs) A := by
  induction ts with
  | nil => exact h
  | cons r ts ih =>
    have he : Layer r (∅ : Set (Set X)) :=
      ⟨⟨0,fun _ ha => ha.elim⟩,r+1,lt_add_one _,fun _ ha => ha.elim⟩
    simpa using Layers.cons he ih

theorem join_block {m : ℕ} {F : Set (Set X)} (hF : Layer m F)
    {rs : List ℕ} {B : Set Y} (hb : Layers Y rs B) (hm : ∀ i ∈ rs, i ≤ m)
    {ts : List ℕ} {C : Set (X × Y)} (hc : Layers (X × Y) ts C) :
    Layers (X × Y) (rs ++ ts) (((⋃₀ F) ×ˢ B) ∪ C) := by
  induction hb with
  | nil => simpa
  | @cons r rs A G hG t ih =>
    have hh := Layers.cons (layer_prod hF hG (hm r (by simp)))
      (ih (fun i hi => hm i (by simp [hi])))
    rw [rect_union] at hh
    simpa only [List.cons_append,prod_union,union_assoc] using hh

def topScale : List ℕ → ℕ
  | [] => 0
  | r :: rs => max r (topScale rs)

theorem topScale_bound (rs : List ℕ) : ∀ i ∈ rs, i ≤ topScale rs := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro i hi
    rw [topScale]
    rcases List.mem_cons.mp hi with rfl|ht
    · exact le_max_left _ _
    · exact (ih i ht).trans (le_max_right _ _)

structure State where
  pending : List ℕ
  used : List ℕ
  levels : List ℕ

def step (Y : Type) [MetricSpace Y] (s : State) (r : ℕ) : State :=
  let B := r :: s.pending
  if Layers Y B univ then ⟨[], B ++ s.used, topScale B :: s.levels⟩
  else ⟨B, s.used, s.levels⟩

def parse (Y : Type) [MetricSpace Y] : List ℕ → State
  | [] => ⟨[],[],[]⟩
  | r :: rs => step Y (parse Y rs) r

theorem assembly (X Y : Type) [MetricSpace X] [MetricSpace Y] (rs : List ℕ) :
    (parse Y rs).pending ++ (parse Y rs).used = rs ∧
    ∀ A, Layers X (parse Y rs).levels A →
      Layers (X × Y) (parse Y rs).used (A ×ˢ univ) := by
  induction rs with
  | nil =>
    refine ⟨rfl,?_⟩
    intro A h
    change Layers X [] A at h
    cases h
    rw [empty_prod]
    exact Layers.nil
  | cons r rs ih =>
    rw [parse,step]
    split
    · rename_i h
      constructor
      · simp [ih.1]
      · intro A hA
        cases hA with
        | cons hF t =>
          rw [union_prod]
          exact join_block hF h (topScale_bound _) (ih.2 _ t)
    · exact ⟨by simp [ih.1],ih.2⟩

theorem parse_good {rs : List ℕ} (h : Layers X (parse Y rs).levels univ) :
    Layers (X × Y) rs univ := by
  obtain ⟨he,ha⟩ := assembly X Y rs
  have hh := prepend (ha _ h) (parse Y rs).pending
  rwa [he,univ_prod_univ] at hh

def RankBound (X : Type) [MetricSpace X] (ξ : Ordinal.{0}) : Prop :=
  ∃ ρ : List ℕ → Ordinal.{0}, (∀ rs, ρ rs ≤ ξ) ∧
    ∀ rs r, ¬Layers X (r :: rs) univ → ρ (r :: rs) < ρ rs

/-- Lexicographic block rank for Question 1.4. -/
theorem question14 {α β : Ordinal.{0}} (hx : RankBound X α) (hy : RankBound Y β) :
    RankBound (X × Y) (Order.succ β * α + β) := by
  obtain ⟨p,hp,x⟩ := hx
  obtain ⟨q,hq,y⟩ := hy
  let d := Order.succ β
  have hd : 0 < d := lt_of_le_of_lt (zero_le _) (Order.lt_succ β)
  let score (s : State) := d * p s.levels + q s.pending
  refine ⟨fun rs => score (parse Y rs),?_,?_⟩
  · exact fun _ => add_le_add ((mul_le_mul_iff_right₀ hd).mpr (hp _)) (hq _)
  · intro rs r h
    have hn : ¬ Layers X (parse Y (r::rs)).levels univ := fun hg => h (parse_good hg)
    simp only [parse,step] at hn ⊢
    split
    · rename_i he
      rw [if_pos he] at hn
      have drop := x _ _ hn
      unfold score
      simp only
      calc
        _ < d * p (topScale (r :: (parse Y rs).pending) :: (parse Y rs).levels) + d :=
          add_lt_add_left (lt_of_le_of_lt (hq []) (Order.lt_succ β)) _
        _ = d * Order.succ (p (topScale (r :: (parse Y rs).pending) :: (parse Y rs).levels)) :=
          (Ordinal.mul_succ _ _).symm
        _ ≤ d * p (parse Y rs).levels :=
          (mul_le_mul_iff_right₀ hd).mpr (Order.succ_le_of_lt drop)
        _ ≤ _ := le_self_add
    · rename_i he
      exact add_lt_add_left (y _ _ he) _

#print axioms question13
#print axioms question14
end Lviv
