import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Data.Nat.Pairing

/-!
Chapter 7, Questions 23 and 24, countable Hausdorff case.
A triangular version of the rank argument from A. Lipin,
"Resolvability in products and squares", Theorem 2.1.
-/

open Set

namespace Pavlov

def Crowded (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ¬ IsOpen ({x} : Set X)

def Resolvable (X : Type*) [TopologicalSpace X] (ι : Type*) : Prop :=
  ∃ D : ι → Set X, (∀ i, Dense (D i)) ∧ Pairwise (fun i j => Disjoint (D i) (D j))

/-- A single-valued parent relation that decreases a natural measure defines a rank. -/
theorem rank_exists {A : Type*} (P : A → A → Prop) (m : A → ℕ)
    (dec : ∀ a b, P a b → m a < m b)
    (uniq : ∀ a b c, P a c → P b c → a = b) :
    ∃ r : A → ℕ, ∀ a b, P a b → r b = r a + 1 := by
  classical
  let step (b : A) (recall : ∀ a, m a < m b → ℕ) : ℕ :=
    if h : ∃ a, P a b then recall h.choose (dec _ _ h.choose_spec) + 1 else 0
  let r := (measure m).wf.fix (C := fun _ => ℕ) step
  refine ⟨r, ?_⟩
  intro a b hab
  have h : ∃ a, P a b := ⟨a, hab⟩
  have hrec : r b = step b (fun a _ => r a) := WellFounded.fix_eq _ _ _
  rw [hrec]
  unfold step
  rw [dif_pos h]
  exact congrArg (fun x => r x + 1) (uniq _ _ b h.choose_spec hab)

theorem color_by_rank {Z : Type*} [TopologicalSpace Z] (r : Z → ℕ)
    (grow : ∀ W : Set Z, IsOpen W → ∀ p ∈ W, ∃ q ∈ W, r q = r p + 1) :
    Resolvable Z ℕ := by
  let col (x : Z) := (Nat.unpair (r x)).1
  refine ⟨fun i => {x | col x = i}, ?_, ?_⟩
  · intro i
    apply dense_iff_inter_open.mpr
    rintro W hW ⟨p,hp⟩
    have tail (k : ℕ) (hk : r p ≤ k) : ∃ q ∈ W, r q = k := by
      induction k, hk using Nat.le_induction with
      | base => exact ⟨p,hp,rfl⟩
      | succ k _ ih =>
        obtain ⟨x,hx,rfl⟩ := ih
        exact grow W hW x hx
    obtain ⟨q,hq,eq⟩ := tail _ (Nat.right_le_pair i (r p))
    refine ⟨q,hq,show (Nat.unpair (r q)).1 = i from ?_⟩
    rw [eq,Nat.unpair_pair]
  · intro i j h
    exact disjoint_left.mpr fun _ hi hj => h (Eq.trans (Eq.symm hi) hj)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem finite_cells [T2Space X] (e : X → ℕ) (he : Function.Injective e) (n : ℕ) :
    ∃ U : X → Set X, (∀ x, x ∈ U x ∧ IsOpen (U x)) ∧
      ∀ x y, e x ≤ n → e y ≤ n → ∀ z, z ∈ U x → z ∈ U y → x = y := by
  have hf : {x | e x ≤ n}.Finite := by
    have h : (e ⁻¹' (↑(Finset.range (n+1)) : Set ℕ)).Finite :=
      (Finset.range (n+1)).finite_toSet.preimage he.injOn
    exact h.subset fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le hx)
  obtain ⟨U,hu,h⟩ := hf.t2_separation
  refine ⟨U,hu,?_⟩
  intro x y hx hy z hz hz'
  by_contra hne
  exact disjoint_left.mp (h hx hy hne) hz hz'

theorem new_in_cell (hX : Crowded X) (x : X) (W : Set X) (o : IsOpen W)
    (hw : x ∈ W) : ∃ z ∈ W, x ≠ z := by
  by_contra! h
  have he : W = {x} := Subset.antisymm (fun z hz => (h z hz).symm) (singleton_subset_iff.mpr hw)
  exact hX x (he ▸ o)

/-- Each open rectangle realizes a rank tail. The smaller index may move
into an arbitrarily high cell while keeping the other coordinate fixed. -/
theorem countable_product [T2Space X] [T2Space Y] [Countable X] [Countable Y]
    (hX : Crowded X) (hY : Crowded Y) : Resolvable (X × Y) ℕ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat Y
  choose U hu du using finite_cells e he
  choose V hv dv using finite_cells f hf
  let P (p q : X × Y) : Prop :=
    (p.2 = q.2 ∧ e p.1 ≤ f p.2 ∧ f p.2 < e q.1 ∧ q.1 ∈ U (f p.2) p.1) ∨
    (p.1 = q.1 ∧ f p.2 ≤ e p.1 ∧ e p.1 < f q.2 ∧ q.2 ∈ V (e p.1) p.2)
  let m (p : X × Y) := max (e p.1) (f p.2)
  have dec : ∀ p q, P p q → m p < m q := by
    rintro p q (⟨h,a,b,_⟩|⟨h,a,b,_⟩)
    · exact lt_of_le_of_lt (max_le a le_rfl) (lt_of_lt_of_le b (le_max_left _ _))
    · exact lt_of_le_of_lt (max_le le_rfl a) (lt_of_lt_of_le b (le_max_right _ _))
  have uniq : ∀ p q z, P p z → P q z → p = q := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩
    simp only [P]
    rintro (⟨rfl,h1,h2,h3⟩ | ⟨rfl,h1,h2,h3⟩) (⟨rfl,k1,k2,k3⟩ | ⟨rfl,k1,k2,k3⟩)
    · exact Prod.ext (du _ _ _ h1 k1 _ h3 k3) rfl
    · exact (lt_asymm h2 k2).elim
    · exact (lt_asymm h2 k2).elim
    · exact Prod.ext rfl (dv _ _ _ h1 k1 _ h3 k3)
  obtain ⟨r,hr⟩ := rank_exists P m dec uniq
  apply color_by_rank r
  rintro W ow ⟨x,y⟩ hxy
  obtain ⟨A,B,oA,oB,xa,yb,sub⟩ := isOpen_prod_iff.mp ow _ _ hxy
  rcases le_total (e x) (f y) with l | l
  · obtain ⟨u,⟨uA,hu'⟩,hne⟩ := new_in_cell hX x _ (oA.inter (hu (f y) x).2)
      ⟨xa,(hu (f y) x).1⟩
    have hgt : f y < e u := lt_of_not_ge fun h => hne (du _ _ _ l h _ hu' (hu _ u).1)
    exact ⟨(u,y),sub ⟨uA,yb⟩,hr (x,y) (u,y) (.inl ⟨rfl,l,hgt,hu'⟩)⟩
  · obtain ⟨v,⟨vB,hv'⟩,hne⟩ := new_in_cell hY y _ (oB.inter (hv (e x) y).2)
      ⟨yb,(hv (e x) y).1⟩
    have hgt : e x < f v := lt_of_not_ge fun h => hne (dv _ _ _ l h _ hv' (hv _ v).1)
    exact ⟨(x,v),sub ⟨xa,vB⟩,hr (x,y) (x,v) (.inr ⟨rfl,l,hgt,hv'⟩)⟩

theorem question23_countable [T2Space X] [Countable X] (h : Crowded X) :
    Resolvable (X × X) ℕ := countable_product h h

theorem question24_countable_hausdorff [T2Space X] [Countable X] (h : Crowded X) :
    Resolvable (X × X) (Fin 3) := by
  obtain ⟨D,hD,hd⟩ := question23_countable h
  exact ⟨fun i => D i.val, fun _ => hD _, fun _ _ hne => hd (fun he => hne (Fin.ext he))⟩

#print axioms question23_countable
#print axioms question24_countable_hausdorff
end Pavlov
