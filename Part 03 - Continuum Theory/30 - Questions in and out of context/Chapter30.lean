import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Bellamy, Chapter 30. A double with dense tendril classes (Problem 25). -/
noncomputable section
namespace Bellamy
open Set Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compact subsets of Hausdorff spaces are closed, so here empty
interior is equivalent to nowhere density. -/
def Tendril (x y : X) : Prop :=
  ∃ A : Set X, IsCompact A ∧ IsConnected A ∧ interior A = ∅ ∧ x ∈ A ∧ y ∈ A

def ManyDense (X : Type) [TopologicalSpace X] : Prop :=
  (∀ x : X, Dense {y | Tendril x y}) ∧ ∃ x y : X, ¬ Tendril x y

def Decomposable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ A B : Set X, IsCompact A ∧ IsConnected A ∧ A ≠ univ ∧
    IsCompact B ∧ IsConnected B ∧ B ≠ univ ∧ A ∪ B = univ

private theorem avoid {A U : Set X} (hn : interior A = ∅) (ho : IsOpen U)
    (hu : U.Nonempty) : (U \ A).Nonempty := by
  by_contra he
  have hsub : U ⊆ A := fun _ h => by_contra fun hh => he ⟨_,h,hh⟩
  have h := hu.mono (interior_maximal hsub ho)
  exact h.ne_empty hn

private theorem union_empty {A B : Set X} (hc : IsClosed A) (ha : interior A = ∅)
    (hb : interior B = ∅) : interior (A ∪ B) = ∅ := by
  by_contra hn
  obtain ⟨x,⟨hx,hxa⟩,hxb⟩ := avoid hb (isOpen_interior.sdiff hc)
    (avoid ha isOpen_interior (nonempty_iff_ne_empty.mpr hn))
  exact (interior_subset hx).elim hxa hxb

theorem Tendril.trans [T2Space X] {x y z : X} (h : Tendril x y) (k : Tendril y z) :
    Tendril x z := by
  obtain ⟨A,ha,ca,na,hx,hy⟩ := h
  obtain ⟨B,hb,cb,nb,hy',hz⟩ := k
  exact ⟨A ∪ B,ha.union hb,ca.union ⟨y,hy,hy'⟩ cb,union_empty ha.isClosed na nb,
    Or.inl hx,Or.inr hz⟩

theorem Tendril.symm {x y : X} (h : Tendril x y) : Tendril y x := by
  obtain ⟨A,ha,ca,na,hx,hy⟩ := h
  exact ⟨A,ha,ca,na,hy,hx⟩

theorem Tendril.lift {x y : X} (h : Tendril x y) (s : X → Y) (hs : Continuous s)
    (hi : Function.Injective s) : Tendril (s x) (s y) := by
  obtain ⟨A,ha,ca,na,hx,hy⟩ := h
  refine ⟨s '' A,ha.image hs,ca.image s hs.continuousOn,?_,mem_image_of_mem s hx,
    mem_image_of_mem s hy⟩
  by_contra hn
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨x,_,rfl⟩ := interior_subset hy
  obtain ⟨z,hz,hza⟩ := avoid na (isOpen_interior.preimage hs)
    (show (s ⁻¹' interior (s '' A)).Nonempty from ⟨x,hy⟩)
  obtain ⟨t,ht,he⟩ := interior_subset hz
  exact hza ((hi he) ▸ ht)

/-- Two continuous sections covering a space, agreeing on a nonempty
open patch and differing somewhere else. -/
structure Fold (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  p : Y → X
  s : Bool → X → Y
  cp : Continuous p
  cs : ∀ i, Continuous (s i)
  left : ∀ i x, p (s i x) = x
  cover : ∀ y : Y, ∃ i, s i (p y) = y
  agree : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, s false x = s true x
  apart : ∃ x, s false x ≠ s true x

namespace Fold
variable (F : Fold X Y)

theorem inj (i : Bool) : Function.Injective (F.s i) :=
  Function.LeftInverse.injective (F.left i)

theorem union_range : range (F.s false) ∪ range (F.s true) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨i,hi⟩ := F.cover y
  cases i
  · exact Or.inl ⟨_,hi⟩
  · exact Or.inr ⟨_,hi⟩

include F in
theorem structure_of_double [CompactSpace X] [ConnectedSpace X] :
    CompactSpace Y ∧ ConnectedSpace Y ∧ Decomposable Y := by
  have ka := isCompact_range (F.cs false)
  have kb := isCompact_range (F.cs true)
  have ca := isConnected_range (F.cs false)
  have cb := isConnected_range (F.cs true)
  obtain ⟨U,_,⟨x,hx⟩,ha⟩ := F.agree
  have hne : (range (F.s false) ∩ range (F.s true)).Nonempty :=
    ⟨_,mem_range_self x,⟨x,(ha x hx).symm⟩⟩
  obtain ⟨y,hy⟩ := F.apart
  refine ⟨isCompact_univ_iff.mp (F.union_range ▸ ka.union kb),
    connectedSpace_iff_univ.mpr (F.union_range ▸ ca.union hne cb),
    _,_,ka,ca,?_,kb,cb,?_,F.union_range⟩
  · intro he
    obtain ⟨z,hz⟩ := show F.s true y ∈ range (F.s false) by rw [he]; trivial
    have := congrArg F.p hz
    rw [F.left,F.left] at this
    exact hy (this ▸ hz)
  · intro he
    obtain ⟨z,hz⟩ := show F.s false y ∈ range (F.s true) by rw [he]; trivial
    have := congrArg F.p hz
    rw [F.left,F.left] at this
    exact hy (this ▸ hz.symm)

/-- Each open patch of a sheet contains a nonempty open patch of the double.
The second case handles patches contained entirely in the gluing locus. -/
theorem inverse_empty [T2Space Y] {T : Set Y} (ht : interior T = ∅) (i : Bool) :
    interior (F.s i ⁻¹' T) = ∅ := by
  let U := interior (F.s i ⁻¹' T)
  have hu : IsOpen U := isOpen_interior
  have hs : ∀ x ∈ U, F.s i x ∈ T := fun _ hx => interior_subset (s := F.s i ⁻¹' T) hx
  by_contra hn
  have hne : U.Nonempty := nonempty_iff_ne_empty.mpr hn
  by_cases h : ∀ x ∈ U, F.s i x = F.s (!i) x
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hyt⟩ := avoid ht (hu.preimage F.cp)
      ⟨F.s i x,show F.p (F.s i x) ∈ U by rw [F.left]; exact hx⟩
    obtain ⟨j,hj⟩ := F.cover y
    have e : F.s i (F.p y) = y := by
      by_cases he : j = i
      · rwa [← he]
      · have : j = !i := by cases i <;> cases j <;> simp_all
        rw [h _ hy,← this,hj]
    exact hyt (e ▸ hs _ hy)
  · push_neg at h
    obtain ⟨x,hx,he⟩ := h
    have ho := (hu.preimage F.cp).inter
      (isOpen_ne_fun continuous_id ((F.cs (!i)).comp F.cp))
    have mem : F.s i x ∈ F.p ⁻¹' U ∩ {y | id y ≠ (F.s (!i) ∘ F.p) y} := by
      change F.p (F.s i x) ∈ U ∧ F.s i x ≠ F.s (!i) (F.p (F.s i x))
      rw [F.left]
      exact ⟨hx,he⟩
    obtain ⟨y,⟨hy,hj⟩,hyt⟩ := avoid ht ho ⟨_,mem⟩
    obtain ⟨j,hj'⟩ := F.cover y
    have hji : j = i := by
      by_contra hji
      have : j = !i := by cases i <;> cases j <;> simp_all
      exact hj (by rw [this] at hj'; exact hj'.symm)
    rw [hji] at hj'
    exact hyt (hj' ▸ hs _ hy)

theorem project [T2Space Y] {x y : Y} (h : Tendril x y) : Tendril (F.p x) (F.p y) := by
  obtain ⟨A,ha,ca,na,hx,hy⟩ := h
  refine ⟨F.p '' A,ha.image F.cp,ca.image F.p F.cp.continuousOn,?_,
    mem_image_of_mem F.p hx,mem_image_of_mem F.p hy⟩
  have he : F.p '' A = (F.s false ⁻¹' A) ∪ (F.s true ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := F.cover x
      cases i
      · exact Or.inl (show F.s false (F.p x) ∈ A by rw [hi]; exact hx)
      · exact Or.inr (show F.s true (F.p x) ∈ A by rw [hi]; exact hx)
    · rintro (h|h)
      · exact ⟨_,h,F.left false z⟩
      · exact ⟨_,h,F.left true z⟩
  rw [he]
  exact union_empty (ha.isClosed.preimage (F.cs false)) (F.inverse_empty na false)
    (F.inverse_empty na true)

include F in
theorem transfer [T2Space Y] (h : ManyDense X) : ManyDense Y := by
  obtain ⟨hd,a,b,hab⟩ := h
  constructor
  · intro y
    obtain ⟨i,hi⟩ := F.cover y
    obtain ⟨U,hu,hne,hU⟩ := F.agree
    obtain ⟨x,hx,hxu⟩ := (hd (F.p y)).exists_mem_open hu hne
    have link (j : Bool) : Tendril y (F.s j x) := by
      have hh := Tendril.lift hx _ (F.cs i) (F.inj i)
      rw [hi] at hh
      cases i <;> cases j <;> first | exact hh | rw [hU _ hxu] at *; exact hh
    apply dense_iff_inter_open.mpr
    rintro V hv ⟨z,hz⟩
    obtain ⟨j,hj⟩ := F.cover z
    obtain ⟨w,hw,hv'⟩ := (hd x).exists_mem_open (hv.preimage (F.cs j))
      ⟨F.p z,show F.s j (F.p z) ∈ V by rw [hj]; exact hz⟩
    exact ⟨_,hv',(link j).trans (Tendril.lift hw _ (F.cs j) (F.inj j))⟩
  · refine ⟨F.s false a,F.s false b,fun ht => hab ?_⟩
    have hh := F.project ht
    rwa [F.left,F.left] at hh
end Fold

section Construction
variable {K : Type} [MetricSpace K]

abbrev Double (g : K → ℝ) := {z : K × ℝ // z.2 = 0 ∨ z.2 = g z.1}

def graphFold (g : K → ℝ) (hg : Continuous g) (ho : (interior {x | g x = 0}).Nonempty)
    (hn : ∃ x, g x ≠ 0) : Fold K (Double g) where
  p z := z.val.1
  s i x := if i then ⟨(x,g x),Or.inr rfl⟩ else ⟨(x,0),Or.inl rfl⟩
  cp := continuous_fst.comp continuous_subtype_val
  cs := by
    intro i
    cases i
    · exact (continuous_id.prodMk continuous_const).subtype_mk _
    · exact (continuous_id.prodMk hg).subtype_mk _
  left := by intro i x; cases i <;> rfl
  cover := by
    rintro ⟨⟨x,y⟩,h⟩
    rcases h with h | h
    · exact ⟨false,Subtype.ext (Prod.ext rfl h.symm)⟩
    · exact ⟨true,Subtype.ext (Prod.ext rfl h.symm)⟩
  agree := by
    refine ⟨_,isOpen_interior,ho,?_⟩
    intro x hx
    have he : g x = 0 := interior_subset (s := {x | g x = 0}) hx
    exact Subtype.ext (Prod.ext rfl he.symm)
  apart := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,fun he => hx (congrArg (fun z : Double g => z.val.2) he.symm)⟩

/-- A compact metric continuum with multiple dense tendril classes yields a
decomposable example with the same property. The input may be indecomposable. -/
theorem problem25_double [CompactSpace K] [ConnectedSpace K] (h : ManyDense K) :
    ∃ g : K → ℝ, Continuous g ∧ CompactSpace (Double g) ∧ ConnectedSpace (Double g) ∧
      Decomposable (Double g) ∧ ManyDense (Double g) := by
  obtain ⟨a,b,hab⟩ := h.2
  have hen : a ≠ b := by
    rintro rfl
    obtain ⟨x,hx,_⟩ := (h.1 a).exists_mem_open isOpen_univ ⟨a,mem_univ _⟩
    exact hab (Tendril.trans hx (Tendril.symm hx))
  let r := dist a b / 2
  have hp := dist_pos.mpr hen
  let g (x : K) := max (r - dist a x) 0
  have hg : Continuous g := (continuous_const.sub (continuous_const.dist continuous_id)).max
    continuous_const
  have h0 : (interior {x | g x = 0}).Nonempty := by
    have hsub : {x | r < dist a x} ⊆ {x | g x = 0} :=
      fun x hx => max_eq_right (sub_nonpos.mpr (le_of_lt hx))
    refine ⟨b,interior_maximal hsub
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)) ?_⟩
    change dist a b / 2 < dist a b
    linarith
  have hn : g a ≠ 0 := by
    change max (dist a b / 2 - dist a a) 0 ≠ 0
    rw [dist_self,sub_zero,max_eq_left (by linarith)]
    linarith
  let F := graphFold g hg h0 ⟨a,hn⟩
  obtain ⟨hc,hd,he⟩ := F.structure_of_double
  exact ⟨g,hg,hc,hd,he,F.transfer h⟩
end Construction

#print axioms problem25_double

/- The missing input to the double construction. Use the inverse limit of
the full tent. Each coordinate admits a continuous section through any point. -/
namespace FullTent
open TopologicalSpace

abbrev I := Icc (0 : ℝ) 1

def tent (t : I) : I :=
  ⟨2 * min t.val (1 - t.val), by
    obtain ⟨h0,h1⟩ := t.property
    constructor
    · exact mul_nonneg (by norm_num) (le_min h0 (sub_nonneg.mpr h1))
    · linarith [min_le_left t.val (1-t.val),min_le_right t.val (1-t.val)]⟩

theorem ct : Continuous tent :=
  (continuous_const.mul (continuous_subtype_val.min
    (continuous_const.sub continuous_subtype_val))).subtype_mk _

def left (t : I) : I := ⟨t.val / 2, by
  obtain ⟨h0,h1⟩ := t.property
  constructor <;> linarith⟩

def right (t : I) : I := ⟨1 - t.val / 2, by
  obtain ⟨h0,h1⟩ := t.property
  constructor <;> linarith⟩

theorem tl (t : I) : tent (left t) = t := by
  apply Subtype.ext
  change 2 * min (t.val/2) (1-t.val/2) = t.val
  rw [min_eq_left (by linarith [t.property.2])]
  linarith

theorem tr (t : I) : tent (right t) = t := by
  apply Subtype.ext
  change 2 * min (1-t.val/2) (1-(1-t.val/2)) = t.val
  rw [min_eq_right (by linarith [t.property.2])]
  linarith

abbrev K := {x : ℕ → I // ∀ n, tent (x (n+1)) = x n}

def coord (n : ℕ) (x : K) : I := x.val n

theorem cc (n : ℕ) : Continuous (coord n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem compat (n : ℕ) (x : K) : tent (coord (n+1) x) = coord n x := x.property n

instance compactK : CompactSpace K := by
  apply isCompact_iff_compactSpace.mp
  have he : {x : ℕ → I | ∀ n, tent (x (n+1)) = x n} =
      ⋂ n : ℕ, {x : ℕ → I | tent (x (n+1)) = x n} := by ext x; simp
  change IsCompact {x : ℕ → I | ∀ n, tent (x (n+1)) = x n}
  rw [he]
  exact (isClosed_iInter fun n => isClosed_eq
    (ct.comp (continuous_apply (n+1))) (continuous_apply n)).isCompact

theorem same {x y : K} {i j : ℕ} (h : i ≤ j) (he : coord j x = coord j y) :
    coord i x = coord i y := by
  induction j, h using Nat.le_induction with
  | base => exact he
  | succ j _ ih =>
    apply ih
    rw [← compat j x, ← compat j y, he]

/-- Compactness turns agreement in a late coordinate into membership
in any prescribed neighborhood. -/
theorem cylinder {U : Set K} (ho : IsOpen U) {x : K} (hx : x ∈ U) :
    ∃ n : ℕ, ∀ y : K, coord n y = coord n x → y ∈ U := by
  let F (i : ℕ) := Uᶜ ∩ {y : K | coord i y = coord i x}
  have cl (i : ℕ) : IsClosed (F i) :=
    ho.isClosed_compl.inter (isClosed_eq (cc i) continuous_const)
  have dec (i : ℕ) : F (i+1) ⊆ F i :=
    fun _ hy => ⟨hy.1, same (Nat.le_succ i) hy.2⟩
  by_contra! h
  have ne (i : ℕ) : (F i).Nonempty := by
    obtain ⟨y,he,hn⟩ := h i
    exact ⟨y,hn,he⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F dec ne (cl 0).isCompact cl
  have he : y = x := Subtype.ext (funext fun i => (mem_iInter.mp hy i).2)
  exact (mem_iInter.mp hy 0).1 (he.symm ▸ hx)

def branch (a : I) : I → I := if a.val ≤ 1 - a.val then left else right

theorem cb (a : I) : Continuous (branch a) := by
  unfold branch
  split
  · exact (continuous_subtype_val.div_const (2:ℝ)).subtype_mk _
  · exact (continuous_const.sub (continuous_subtype_val.div_const (2:ℝ))).subtype_mk _

theorem tb (a t : I) : tent (branch a t) = t := by
  unfold branch
  split
  · exact tl t
  · exact tr t

theorem bt (a : I) : branch a (tent a) = a := by
  unfold branch
  split
  next h =>
    apply Subtype.ext
    change 2 * min a.val (1-a.val) / 2 = a.val
    rw [min_eq_left h]
    linarith
  next h =>
    apply Subtype.ext
    change 1 - 2 * min a.val (1-a.val) / 2 = a.val
    rw [min_eq_right (le_of_not_ge h)]
    linarith

def tailSeq (x : K) (m : ℕ) (t : I) : ℕ → I
  | 0 => t
  | k+1 => branch (coord (m+k+1) x) (tailSeq x m t k)

def entry (x : K) (m : ℕ) (t : I) (i : ℕ) : I :=
  if i < m then tent^[m-i] t else tailSeq x m t (i-m)

theorem at_m (x : K) (m : ℕ) (t : I) : entry x m t m = t := by
  simp [entry, tailSeq]

theorem link (x : K) (m : ℕ) (t : I) (i : ℕ) :
    tent (entry x m t (i+1)) = entry x m t i := by
  rcases lt_trichotomy (i+1) m with h|rfl|h
  · rw [entry, if_pos h, entry, if_pos (by omega : i < m),
      show m-i = (m-(i+1))+1 by omega, Function.iterate_succ_apply']
  · rw [at_m, entry, if_pos (by omega : i < i+1), Nat.add_sub_cancel_left]
    rfl
  · rw [entry, if_neg (by omega : ¬ i+1 < m), entry, if_neg (by omega : ¬ i < m),
      show i+1-m = (i-m)+1 by omega, tailSeq, tb]

def arc (x : K) (m : ℕ) (t : I) : K := ⟨entry x m t, link x m t⟩

theorem arc_coord (x : K) (m : ℕ) (t : I) : coord m (arc x m t) = t :=
  at_m x m t

theorem through (x : K) (m : ℕ) : arc x m (coord m x) = x := by
  have h (k : ℕ) : tailSeq x m (coord m x) k = coord (m+k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tailSeq, ih, ← compat (m+k) x, bt]
      rfl
  apply Subtype.ext
  funext i
  change coord i (arc x m (coord m x)) = coord i x
  rcases le_total i m with hi|hi
  · exact same hi (arc_coord x m _)
  · change entry x m (coord m x) i = coord i x
    rw [entry, if_neg (not_lt.mpr hi), h, Nat.add_sub_of_le hi]

theorem ca (x : K) (m : ℕ) : Continuous (arc x m) := by
  have c (k : ℕ) : Continuous (fun t => tailSeq x m t k) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih => exact (cb _).comp ih
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i < m
  · simp only [entry, if_pos hi]
    exact ct.iterate (m-i)
  · simp only [entry, if_neg hi]
    exact c _

/-- Two distinct continuations exist above every finite prefix, even if
the first step is the common vertex of the two branches. -/
theorem fork (n : ℕ) (x : K) :
    ∃ y z : K, coord n y = coord n x ∧ coord n z = coord n x ∧ y ≠ z := by
  let v := left (coord n x)
  let y := arc x (n+2) (left v)
  let z := arc x (n+2) (right v)
  refine ⟨y,z,?_,?_,?_⟩
  · rw [← compat n y, ← compat (n+1) y, show coord (n+2) y = left v from arc_coord ..,
      tl, show tent v = coord n x from tl _]
  · rw [← compat n z, ← compat (n+1) z, show coord (n+2) z = right v from arc_coord ..,
      tr, show tent v = coord n x from tl _]
  · intro h
    have e : left v = right v :=
      (arc_coord x (n+2) (left v)).symm.trans ((congrArg (coord (n+2)) h).trans (arc_coord ..))
    have ev := congrArg Subtype.val e
    change (coord n x).val / 2 / 2 = 1 - (coord n x).val / 2 / 2 at ev
    linarith [(coord n x).property.2]

theorem empty_arc (x : K) (m : ℕ) : interior (range (arc x m)) = ∅ := by
  by_contra hn
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hn
  obtain ⟨n,h⟩ := cylinder isOpen_interior hp
  obtain ⟨y,z,hy,hz,hne⟩ := fork (max m n) p
  obtain ⟨s,rfl⟩ := interior_subset (h y (same (le_max_right m n) hy))
  obtain ⟨t,rfl⟩ := interior_subset (h z (same (le_max_right m n) hz))
  have e := same (le_max_left m n) (hy.trans hz.symm)
  rw [arc_coord,arc_coord] at e
  exact hne (congrArg (arc x m) e)

theorem connected_arc (x : K) (m : ℕ) : IsConnected (range (arc x m)) := by
  haveI : ConnectedSpace I := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (show (0:ℝ) ≤ 1 from zero_le_one))
  exact isConnected_range (ca x m)

theorem classes_dense (x : K) : Dense {y | Tendril x y} := by
  intro p
  apply mem_closure_iff.mpr
  intro U hu hp
  obtain ⟨n,h⟩ := cylinder hu hp
  exact ⟨_,h (arc x n (coord n p)) (arc_coord ..),range (arc x n),
    isCompact_range (ca x n),connected_arc x n,empty_arc x n,
    ⟨_,through x n⟩,mem_range_self _⟩

def zeroPoint : K := ⟨fun _ => ⟨0,le_rfl,zero_le_one⟩, by
  intro n
  apply Subtype.ext
  simp [tent]⟩

def highPoint : K := ⟨fun _ => ⟨2/3, by constructor <;> norm_num⟩, by
  intro n
  apply Subtype.ext
  change 2 * min (2/3:ℝ) (1-2/3) = 2/3
  rw [min_eq_right (by norm_num)]
  norm_num⟩

/-- A compact connected set through the two fixed threads projects onto
every interval. The projection at level n+1 already contains [0,2/3]. -/
theorem separate : ¬ Tendril zeroPoint highPoint := by
  rintro ⟨A,hc,hconn,hn,hz,hh⟩
  have onto (n : ℕ) (t : I) : ∃ y ∈ A, coord n y = t := by
    have c := (hconn.image (coord (n+1)) (cc _).continuousOn).isPreconnected
    have h : left t ∈ Icc (coord (n+1) zeroPoint) (coord (n+1) highPoint) := by
      change 0 ≤ t.val/2 ∧ t.val/2 ≤ (2/3:ℝ)
      constructor <;> linarith [t.property.1, t.property.2]
    obtain ⟨y,hy,he⟩ := c.Icc_subset (mem_image_of_mem _ hz) (mem_image_of_mem _ hh) h
    refine ⟨y,hy,?_⟩
    rw [← compat n y, he, tl]
  have all : A = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra h
    obtain ⟨n,hl⟩ := cylinder hc.isClosed.isOpen_compl h
    obtain ⟨y,hy,he⟩ := onto n (coord n x)
    exact hl y he hy
  rw [all,interior_univ] at hn
  exact (show zeroPoint ∈ (∅ : Set K) by rw [← hn]; trivial)

theorem many : ManyDense K := ⟨classes_dense,zeroPoint,highPoint,separate⟩

/-- Each class is connected, since every witnessing continuum is in the
class. The closure of just one of these classes suffices. -/
instance connectedK : ConnectedSpace K := by
  let A := {y : K | Tendril zeroPoint y}
  have sub (T : Set K) (ht : IsCompact T) (ct : IsConnected T)
      (nt : interior T = ∅) (hz : zeroPoint ∈ T) : T ⊆ A :=
    fun _ hy => ⟨T,ht,ct,nt,hz,hy⟩
  have c : IsPreconnected A := by
    apply isPreconnected_of_forall_pair
    rintro a ⟨S,hs,cs,ns,zs,ha⟩ b ⟨T,ht,ct,nt,zt,hb⟩
    exact ⟨S ∪ T,union_subset (sub S hs cs ns zs) (sub T ht ct nt zt),
      Or.inl ha,Or.inr hb, cs.isPreconnected.union zeroPoint zs zt ct.isPreconnected⟩
  have d : Dense A := classes_dense zeroPoint
  apply connectedSpace_iff_univ.mpr
  exact ⟨⟨zeroPoint,mem_univ _⟩, d.closure_eq ▸ c.closure⟩

end FullTent

/-- Problem 25 (544). A decomposable metric continuum whose tendril
classes are dense and which has at least two such classes. -/
theorem problem25 :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ ConnectedSpace X ∧
      Decomposable X ∧ ManyDense X := by
  letI : TopologicalSpace.MetrizableSpace FullTent.K :=
    (Topology.IsEmbedding.subtypeVal (p := fun x : ℕ → FullTent.I =>
      ∀ n, FullTent.tent (x (n+1)) = x n)).metrizableSpace
  letI : MetricSpace FullTent.K := TopologicalSpace.metrizableSpaceMetric FullTent.K
  obtain ⟨g,_,hk,hc,hd,hm⟩ := problem25_double (K := FullTent.K) FullTent.many
  exact ⟨Double g,inferInstance,hk,hc,hd,hm⟩

#print axioms problem25

/-- In a homogeneous space, even a dense class with nonempty interior is full. -/
theorem problem24_homogeneous [T2Space X]
    (hom : ∀ x y : X, ∃ f : X ≃ₜ X, f x = y) (x : X)
    (hd : Dense {y | Tendril x y}) (hi : (interior {y | Tendril x y}).Nonempty) :
    ∀ y, Tendril x y := by
  intro y
  obtain ⟨z,hz⟩ := hi
  obtain ⟨f,hf⟩ := hom x y
  obtain ⟨w,hw,⟨t,ht,he⟩⟩ := hd.exists_mem_open (f.isOpenMap _ isOpen_interior)
    ⟨_,mem_image_of_mem f hz⟩
  have hxt : Tendril x t := interior_subset (s := {y | Tendril x y}) ht
  have htw := hxt.lift f f.continuous f.injective
  rw [hf,he] at htw
  exact Tendril.trans hw htw.symm

/-- The locally connected case of Conjecture 8, without chainability. -/
theorem conjecture8_local [ConnectedSpace X] [LocallyConnectedSpace X]
    (U : Set (X × X)) (hu : IsOpen U) (hd : diagonal X ⊆ U) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ diagonal X ⊆ V ∧ V ⊆ U := by
  haveI : LocallyConnectedSpace (X × X) := by
    apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
    rintro ⟨x,y⟩ A ha
    obtain ⟨B,hb,C,hc,h⟩ := mem_nhds_prod_iff.mp ha
    obtain ⟨V,hv,ov,hx,cv⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x B hb
    obtain ⟨W,hw,ow,hy,cw⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance y C hc
    exact ⟨V ×ˢ W,fun _ hz => h ⟨hv hz.1,hw hz.2⟩,ov.prod ow,⟨hx,hy⟩,cv.prod cw⟩
  have he : diagonal X = range (fun x : X => (x,x)) := by
    ext ⟨x,y⟩
    simp [diagonal]
  have hc : IsConnected (diagonal X) := he.symm ▸
    isConnected_range (continuous_id.prodMk continuous_id)
  obtain ⟨a,ha⟩ := hc.nonempty
  exact ⟨connectedComponentIn U a,hu.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hd ha),
    hc.isPreconnected.subset_connectedComponentIn ha hd,connectedComponentIn_subset _ _⟩

#print axioms problem24_homogeneous
#print axioms conjecture8_local
end Bellamy

/-! Problem 26. The Hausdorff sequential case. -/
open Set Topology Filter
namespace TopologyII.ThinSpaces

variable {X : Type*} [TopologicalSpace X]

def Thin (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, Nonempty (A ≃ₜ B) → ∃ h : X ≃ₜ X, h '' A = B

theorem discrete_equiv {A B : Set X} [DiscreteTopology A] [DiscreteTopology B]
    (e : A ≃ B) : Nonempty (A ≃ₜ B) :=
  ⟨{ toEquiv := e, continuous_toFun := continuous_of_discreteTopology,
      continuous_invFun := continuous_of_discreteTopology }⟩

theorem homogeneous (h : Thin X) (p q : X) : ∃ f : X ≃ₜ X, f p = q := by
  obtain ⟨f,hf⟩ := h {p} {q} (discrete_equiv (Equiv.ofUnique _ _))
  exact ⟨f,by simpa using hf⟩

theorem sparse [T1Space X] (A : Set X)
    (h : ∀ x ∈ A, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (U ∩ A).Finite) :
    DiscreteTopology A := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨U,hu,hx,hf⟩ := h x.val x.property
  refine isOpen_induced_iff.mpr ⟨_,hu.sdiff (hf.diff (t := {x.val})).isClosed,?_⟩
  ext y
  constructor
  · intro hm
    exact Subtype.ext (by_contra fun hn => hm.2 ⟨⟨hm.1,y.property⟩,hn⟩)
  · rintro rfl
    exact ⟨hx,fun he => he.2 rfl⟩

variable [T2Space X]

theorem finite_trace {f : ℕ → X} {p x : X} (hf : Tendsto f atTop (𝓝 p)) (hx : x ≠ p) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (U ∩ range f).Finite := by
  obtain ⟨U,V,hu,hv,hx,hp,hd⟩ := t2_separation hx
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hf.eventually (hv.eventually_mem hp))
  refine ⟨U,hu,hx, ((Finset.range n).finite_toSet.image f).subset ?_⟩
  rintro _ ⟨hy,i,rfl⟩
  exact ⟨i, Finset.mem_range.mpr (lt_of_not_ge fun h => disjoint_left.mp hd hy (hn i h)), rfl⟩

/-- In a Hausdorff thin space every subset is sequentially closed. -/
theorem thin_seq (h : Thin X) (A : Set X) : IsSeqClosed A := by
  intro f p hf hp
  by_contra hn
  have hp' : p ∉ range f := by rintro ⟨i,rfl⟩; exact hn (hf i)
  have hc : p ∈ closure (range f) :=
    mem_closure_of_tendsto hp (Eventually.of_forall fun i => mem_range_self i)
  have hi : (range f).Infinite := by
    intro ht
    exact hp' (ht.isClosed.closure_eq ▸ hc)
  let q := f 0
  have hq : q ≠ p := fun he => hn (he ▸ hf 0)
  obtain ⟨m,hm⟩ := homogeneous h p q
  let g := m ∘ f
  have hg : Tendsto g atTop (𝓝 q) := hm ▸ (m.continuous.tendsto p).comp hp
  let B := (range f ∪ range g) \ {p,q}
  have hb₁ : p ∈ closure B := by
    refine mem_closure_of_tendsto hp ?_
    filter_upwards [hp.eventually (isClosed_singleton.isOpen_compl.eventually_mem hq.symm)] with i hi
    exact ⟨Or.inl (mem_range_self i),fun he => he.elim
      (fun he' => hp' ⟨i,he'⟩) (fun he' => hi he')⟩
  have hb₂ : q ∈ closure B := by
    refine mem_closure_of_tendsto hg ?_
    filter_upwards [hg.eventually (isClosed_singleton.isOpen_compl.eventually_mem hq)] with i hi
    refine ⟨Or.inr (mem_range_self i),fun he => he.elim (fun he' => hi he') ?_⟩
    intro he'
    exact hp' ⟨i,m.injective ((show g i = q from he').trans hm.symm)⟩
  have hbp : p ∉ B := fun a => a.2 (Or.inl rfl)
  have hbq : q ∉ B := fun a => a.2 (Or.inr rfl)
  have hib : B.Infinite := fun ht => hbp (ht.isClosed.closure_eq ▸ hb₁)
  haveI := hi.to_subtype
  haveI := hib.to_subtype
  haveI := (countable_range f).to_subtype
  haveI := (((countable_range f).union (countable_range g)).mono
    (show B ⊆ range f ∪ range g from fun _ ha => ha.1)).to_subtype
  haveI : DiscreteTopology (range f) := sparse _ fun x hx =>
    finite_trace hp (fun he => hp' (he ▸ hx))
  haveI : DiscreteTopology B := by
    apply sparse
    intro x hx
    obtain ⟨U,hu,hx₁,ha⟩ := finite_trace hp (x := x) (fun he => hbp (he ▸ hx))
    obtain ⟨V,hv,hx₂,hb⟩ := finite_trace hg (x := x) (fun he => hbq (he ▸ hx))
    refine ⟨_,hu.inter hv,⟨hx₁,hx₂⟩,(ha.union hb).subset ?_⟩
    intro y hy
    exact hy.2.1.elim (fun a => Or.inl ⟨hy.1.1,a⟩) (fun b => Or.inr ⟨hy.1.2,b⟩)
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := range f) (β := B)
  obtain ⟨k,hk⟩ := h _ _ (discrete_equiv e)
  have hcl := k.image_closure (range f)
  rw [hk] at hcl
  have only (x : X) (hx : x ∈ closure B) (ho : x ∉ B) : x = k p := by
    rw [← hcl] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rcases (closure_minimal (subset_insert p _) hp.isCompact_insert_range.isClosed hy) with he|he
    · exact congrArg k he
    · exact (ho (hk ▸ mem_image_of_mem k he)).elim
  exact hq ((only q hb₂ hbq).trans (only p hb₁ hbp).symm)

/-- Problem 26 has a negative answer among Hausdorff sequential spaces. -/
theorem no_sequential_thin [SequentialSpace X] [Infinite X] : ¬ Thin X := by
  intro h
  haveI : DiscreteTopology X := discreteTopology_iff_forall_isOpen.mpr
    (fun s => isClosed_compl_iff.mp (thin_seq h sᶜ).isClosed)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have he := Cardinal.mk_compl_finset_of_infinite ({x} : Finset X)
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_univ.trans he.symm)
  obtain ⟨m,hm⟩ := h _ _ (discrete_equiv e)
  rw [image_univ_of_surjective m.surjective] at hm
  have hx : x ∈ (({x} : Finset X) : Set X)ᶜ := hm ▸ mem_univ x
  exact hx (by simp)

#print axioms thin_seq
#print axioms no_sequential_thin
end TopologyII.ThinSpaces
