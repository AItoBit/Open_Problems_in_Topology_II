import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Countable
import Mathlib.Data.List.OfFn

/-!
Chapter 8, Problem 9. Countable tree tests for the compact-avoiding game.
Histories are written with the most recent response at the head.
-/
open Set

namespace Scheepers
variable {A : Type*}

def hist (p : ℕ → A) : ℕ → List A
  | 0 => []
  | n+1 => p n :: hist p n

@[simp] theorem hist_length (p : ℕ → A) (n : ℕ) : (hist p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist,ih]

/-- Every legal ONE strategy has a counterplay. This does not assume determinacy. -/
def NoWin (P : Set A → Prop) : Prop :=
  ∀ σ : List A → Set A, (∀ l, P (σ l)) →
    ∃ p : ℕ → A, (∀ n, p n ∈ σ (hist p n)) ∧ P (range p)

def Sone (P : Set A → Prop) : Prop :=
  ∀ U : ℕ → Set A, (∀ n, P (U n)) → ∃ p : ℕ → A, (∀ n, p n ∈ U n) ∧ P (range p)

theorem noWin_sone {P : Set A → Prop} (h : NoWin P) : Sone P := by
  intro U hU
  obtain ⟨p,hp,H⟩ := h (fun l => U l.length) (fun l => hU _)
  exact ⟨p,fun n => by simpa using hp n,H⟩

def Extracts (P : Set A → Prop) : Prop :=
  ∀ S, P S → ∃ D ⊆ S, D.Countable ∧ P D

def children (T : Set (List A)) (l : List A) : Set A :=
  {a | a :: l ∈ T}

def Rooted (T : Set (List A)) : Prop :=
  [] ∈ T ∧ ∀ a l, a :: l ∈ T → l ∈ T

/-- Only countable labelled trees occur in this test. -/
def BranchTest (P : Set A → Prop) : Prop :=
  ∀ T : Set (List A), T.Countable → Rooted T → (∀ l ∈ T, P (children T l)) →
    ∃ p : ℕ → A, (∀ n, hist p n ∈ T) ∧ P (range p)

def levels (W : List A → Set A) : ℕ → Set (List A)
  | 0 => {[]}
  | n+1 => ⋃ l ∈ levels W n, (fun a => a :: l) '' W l

def paths (W : List A → Set A) : Set (List A) := ⋃ n, levels W n

theorem paths_countable {W : List A → Set A} (h : ∀ l, (W l).Countable) :
    (paths W).Countable := by
  apply countable_iUnion
  intro n
  induction n with
  | zero => exact countable_singleton _
  | succ n ih => exact ih.biUnion fun l _ => (h l).image _

theorem cons_paths (W : List A → Set A) (l : List A) (a : A) :
    a :: l ∈ paths W ↔ l ∈ paths W ∧ a ∈ W l := by
  constructor
  · intro hm
    obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    cases n with
    | zero => simp [levels] at hn
    | succ n =>
      obtain ⟨k,hk,b,hb,eq⟩ := mem_iUnion₂.mp hn
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨mem_iUnion.mpr ⟨n,hk⟩,hb⟩
  · rintro ⟨hl,ha⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hl
    exact mem_iUnion.mpr ⟨n+1,mem_iUnion₂.mpr ⟨l,hn,a,ha,rfl⟩⟩

theorem noWin_iff (P : Set A → Prop) : NoWin P ↔ Extracts P ∧ BranchTest P := by
  classical
  constructor
  · intro H
    constructor
    · intro S hS
      obtain ⟨p,hp,h⟩ := noWin_sone H (fun _ => S) (fun _ => hS)
      exact ⟨range p,range_subset_iff.mpr hp,countable_range _,h⟩
    · intro T _ ht h
      let σ (l : List A) := if l ∈ T then children T l else children T []
      have legal : ∀ l, P (σ l) := by
        intro l
        by_cases hl : l ∈ T
        · simpa [σ,hl] using h l hl
        · simpa [σ,hl] using h [] ht.1
      obtain ⟨p,hp,hp'⟩ := H σ legal
      refine ⟨p,?_,hp'⟩
      intro n
      induction n with
      | zero => exact ht.1
      | succ n ih =>
        have step := hp n
        simp only [σ,if_pos ih] at step
        exact step
  · rintro ⟨h,t⟩ σ hσ
    choose W hw using fun l => h (σ l) (hσ l)
    have root : Rooted (paths W) :=
      ⟨mem_iUnion.mpr ⟨0,rfl⟩,fun a l ha => ((cons_paths W l a).mp ha).1⟩
    have branch : ∀ l ∈ paths W, P (children (paths W) l) := by
      intro l hl
      have he : children (paths W) l = W l := by
        ext a
        exact (cons_paths W l a).trans (and_iff_right hl)
      rw [he]
      exact (hw l).2.2
    obtain ⟨p,hp,hp'⟩ := t _ (paths_countable fun l => (hw l).2.1) root branch
    exact ⟨p,fun n => (hw _).1 ((cons_paths W _ _).mp (hp (n+1))).2,hp'⟩

variable (X : Type*) [TopologicalSpace X]

abbrev Move := {K : Set X // K.Nonempty ∧ IsCompact K}

def Avoids (S : Set (Move X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ a ∈ S, Disjoint K a.val

/-- A compact transversal is an obstruction for a whole family. -/
def Blocked (S : Set (Move X)) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ a ∈ S, (K ∩ a.val).Nonempty

theorem avoidance (S : Set (Move X)) : Avoids X S ↔ ¬ Blocked X S := by
  simp only [Avoids, Blocked, ← not_disjoint_iff_nonempty_inter]
  push Not
  rfl

theorem problem9 : NoWin (Avoids X) ↔
    (∀ S : Set (Move X), (∀ D ⊆ S, D.Countable → Blocked X D) → Blocked X S) ∧
    (∀ T : Set (List (Move X)), T.Countable → Rooted T →
      (∀ l ∈ T, ¬ Blocked X (children T l)) →
      ∃ p : ℕ → Move X, (∀ n, hist p n ∈ T) ∧ ¬ Blocked X (range p)) := by
  rw [noWin_iff]
  apply and_congr
  · constructor
    · intro h S ht
      by_contra hb
      obtain ⟨D,hd,hc,ha⟩ := h S ((avoidance X S).mpr hb)
      exact (avoidance X D).mp ha (ht D hd hc)
    · intro h S hs
      by_contra! hno
      apply (avoidance X S).mp hs
      apply h S
      intro D hd hc
      exact Classical.byContradiction fun H => hno D hd hc ((avoidance X D).mpr H)
  · simp only [BranchTest,avoidance]

/-- The diagonal play against any strategy under a cofinal compact exhaustion. -/
theorem hemicompact_noWin (K : ℕ → Set X) (hk : ∀ n, IsCompact (K n))
    (hcof : ∀ C : Set X, IsCompact C → ∃ n, C ⊆ K n) : NoWin (Avoids X) := by
  intro σ hσ
  choose pick hmem hd using fun (l : List (Move X)) (n : ℕ) => hσ l (K n) (hk n)
  let L : ℕ → List (Move X) := Nat.rec [] (fun n l => pick l n :: l)
  let p n := pick (L n) n
  have eq (n : ℕ) : hist p n = L n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist,ih]
  refine ⟨p,fun n => by rw [eq]; exact hmem _ _,?_⟩
  intro C hc
  obtain ⟨n,hn⟩ := hcof C hc
  exact ⟨p n,mem_range_self _,(hd (L n) n).mono_left hn⟩

#print axioms problem9
#print axioms hemicompact_noWin
end Scheepers
