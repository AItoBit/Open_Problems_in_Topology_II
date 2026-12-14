import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.ZMod.Basic

/-! Chapter 41, §5. Negative answers to Problem 44 and Question 45(i,ii).
The Zariski closure is given by the equations defining the closed subbasis.
No topology on the group is fixed in advance. -/

namespace TopologyII.Markov
open Set Cardinal
open scoped Cardinal

/-- In an abelian group a one-variable equation has the form n • x = a.
A closed set is an intersection of finite unions of solution sets. -/
def zClosure {G : Type} [AddCommGroup G] (S : Set G) : Set G :=
  {x | ∀ F : Set (ℤ × G), F.Finite →
    (∀ y ∈ S, ∃ e ∈ F, e.1 • y = e.2) → ∃ e ∈ F, e.1 • x = e.2}

/-- A line on which every nonzero integer multiple is injective witnesses density. -/
theorem line_dense {G : Type} [AddCommGroup G] {f : ℕ → G}
    (hf : ∀ k : ℤ, k ≠ 0 → Function.Injective fun n => k • f n)
    {A : Set ℕ} (hA : A.Infinite) {S : Set G} (h : f '' A ⊆ S) :
    zClosure S = Set.univ := by
  apply eq_univ_of_forall
  intro x F hF hc
  by_contra ht
  have fin : (⋃ e ∈ F, {n | e.1 • f n = e.2}).Finite := by
    refine hF.biUnion fun e he => Set.Subsingleton.finite ?_
    intro i hi j hj
    change e.1 • f i = e.2 at hi
    change e.1 • f j = e.2 at hj
    by_cases h0 : e.1 = 0
    · exact (ht ⟨e, he, by simpa only [h0, zero_smul] using hi⟩).elim
    exact hf _ h0 (hi.trans hj.symm)
  obtain ⟨n, hn, hm⟩ := hA.exists_notMem_finite fin
  obtain ⟨e, he, heq⟩ := hc _ (h ⟨n, hn, rfl⟩)
  exact hm (mem_iUnion₂.mpr ⟨e, he, heq⟩)

/-- The complements of the traces of two disjoint open sets cannot both be finite. -/
theorem missed_open {G : Type} [TopologicalSpace G] [T2Space G] [Nontrivial G]
    (f : ℕ → G) : ∃ A : Set ℕ, A.Infinite ∧ ¬ Dense (f '' A) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne G
  obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := t2_separation hxy
  have aux (W : Set G) (ho : IsOpen W) (hn : W.Nonempty) :
      ¬ Dense (f '' (f ⁻¹' W)ᶜ) := by
    intro h
    obtain ⟨_, ⟨i, hi, rfl⟩, hw⟩ := h.exists_mem_open ho hn
    exact hi hw
  by_cases h : (f ⁻¹' U)ᶜ.Infinite
  · exact ⟨_, h, aux U hu ⟨x,hx⟩⟩
  refine ⟨_, ?_, aux V hv ⟨y,hy⟩⟩
  intro h'
  obtain ⟨i,hi⟩ := ((not_not.mp h).union h').exists_notMem
  simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not] at hi
  exact disjoint_left.mp hd hi.1 hi.2

abbrev G44 := ℕ → ℤ
def line44 (n : ℕ) : G44 := fun _ => n
def family44 : Set (Set G44) := range (fun A : Set ℕ => line44 '' A)

theorem line44_inj (k : ℤ) (hk : k ≠ 0) : Function.Injective fun n => k • line44 n := by
  intro i j h
  have e := congrFun h 0
  change k • (i : ℤ) = k • (j : ℤ) at e
  simp only [zsmul_eq_mul, Int.cast_id] at e
  exact Int.ofNat_inj.mp (mul_left_cancel₀ hk e)

/-- Problem 44 (942). Even dropping precompactness and the group topology
condition cannot make the simultaneous realization possible. -/
theorem problem44 :
    #G44 ≤ 2 ^ 𝔠 ∧ #family44 < 2 ^ #G44 ∧
    ∀ t : TopologicalSpace G44, @T2Space G44 t →
      ¬ ∀ E ∈ family44, @closure G44 t E = zClosure E := by
  have h : #G44 = 𝔠 := by
    simp [G44, aleph0_power_aleph0]
  have hE : #family44 ≤ 𝔠 := by
    apply (mk_range_le (f := fun A : Set ℕ => line44 '' A)).trans
    simp [mk_set]
  refine ⟨h.le.trans (cantor _).le, hE.trans_lt (by rw [h]; exact cantor _), ?_⟩
  intro t ht hall
  obtain ⟨A,hA,hnd⟩ := missed_open line44
  have hcl := hall _ ⟨A,rfl⟩
  rw [line_dense line44_inj hA (Subset.refl _)] at hcl
  exact hnd (dense_iff_closure_eq.mpr hcl)

/-- Hausdorff separation encodes any point adherent to a sequence's range
by the family of traces that contain a neighborhood of the point. -/
theorem closure_bound {X I : Type} [TopologicalSpace X] [T2Space X]
    (d : ℕ → X) (g : I → X) (hg : Function.Injective g)
    (h : ∀ i, g i ∈ closure (range d)) : #I ≤ 2 ^ 𝔠 := by
  let code (i : I) := {A : Set ℕ | ∃ W : Set X, IsOpen W ∧ g i ∈ W ∧ d ⁻¹' W = A}
  have hi : Function.Injective code := by
    intro i j he
    by_contra hn
    obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := t2_separation (hg.ne hn)
    have hU : d ⁻¹' U ∈ code i := ⟨U, hu, hx, rfl⟩
    rw [he] at hU
    obtain ⟨W, hw, hj, heq⟩ := hU
    obtain ⟨_, ⟨ha,hb⟩, n, rfl⟩ :=
      mem_closure_iff.mp (h j) _ (hw.inter hv) ⟨hj,hy⟩
    have hm : n ∈ d ⁻¹' W := ha
    rw [heq] at hm
    exact disjoint_left.mp hd hm hb
  exact (mk_le_of_injective hi).trans (by simp [mk_set])

abbrev Index := Set (Set ℕ)
abbrev H := Index → ℤ
abbrev B := Set ℕ → ZMod 2
abbrev G45 := H × B
def line45 (n : ℕ) : G45 := (fun _ => n, 0)
def S45 : Set G45 := range line45 ∪ range (fun b : B => ((0 : H), b))

theorem line45_inj (k : ℤ) (hk : k ≠ 0) : Function.Injective fun n => k • line45 n := by
  intro i j h
  have e := congrArg (fun p : G45 => p.1 ∅) h
  change k • (i : ℤ) = k • (j : ℤ) at e
  simp only [zsmul_eq_mul, Int.cast_id] at e
  exact Int.ofNat_inj.mp (mul_left_cancel₀ hk e)

theorem sizes : #G45 ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ #S45) ∧ (2 : Cardinal.{0}) ^ 𝔠 < #H := by
  have hB : #B = (2 : Cardinal.{0}) ^ 𝔠 := by
    simp [B, mk_set]
  have hS : (2 : Cardinal.{0}) ^ 𝔠 ≤ #S45 := by
    rw [← hB]
    exact mk_le_of_injective (f := fun b : B => (⟨(0,b), Or.inr ⟨b,rfl⟩⟩ : S45))
      (fun _ _ h => congrArg (fun p : S45 => p.val.2) h)
  have hc : ℵ₀ ≤ (2 : Cardinal.{0}) ^ 𝔠 := aleph0_le_continuum.trans (cantor _).le
  have hH : #H = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ 𝔠) := by
    have h' : #H = ℵ₀ ^ ((2 : Cardinal.{0}) ^ 𝔠) := by simp [H, Index, mk_set]
    rw [h']
    apply le_antisymm
    · calc
        _ ≤ ((2 : Cardinal.{0}) ^ ℵ₀) ^ ((2 : Cardinal.{0}) ^ 𝔠) := power_le_power_right (cantor _).le
        _ = _ := by rw [← power_mul, mul_eq_max le_rfl hc, max_eq_right hc]
    exact power_le_power_right (by simpa using (nat_lt_aleph0 2).le)
  have hl : (2 : Cardinal.{0}) ^ 𝔠 < #H := by rw [hH]; exact cantor _
  refine ⟨?_, hl⟩
  have hp : #G45 = #H * #B := by simp [G45, mk_prod]
  rw [hp, hB, mul_eq_max (hc.trans hl.le) hc, max_eq_left hl.le, hH]
  exact power_le_power_left (by simp) (hS.trans (cantor _).le)

theorem no_dense [TopologicalSpace G45] [T2Space G45] [ContinuousAdd G45] :
    ¬ Dense S45 := by
  intro hd
  let d (n : ℕ) := line45 n + line45 n
  let g (x : H) : G45 := (x + x, 0)
  have hg : Function.Injective g := by
    intro x y he
    funext a
    have e := congrArg (fun p : G45 => p.1 a) he
    change x a + x a = y a + y a at e
    omega
  have ha (x : H) : g x ∈ closure (range d) := by
    apply mem_closure_iff.mpr
    intro U ho hu
    have hopen := ho.preimage (continuous_id.add continuous_id (X := G45))
    obtain ⟨p,hp,h2⟩ := hd.exists_mem_open hopen
      ⟨(x,0), by simpa [g] using hu⟩
    change p + p ∈ U at h2
    rcases hp with ⟨n,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨_, h2, n, rfl⟩
    have hb : b + b = 0 := by
      funext a
      change b a + b a = 0
      rw [← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
    refine ⟨_, h2, 0, ?_⟩
    simp [d, line45, hb, Prod.mk_add_mk, show (fun _ : Index => (0 : ℤ)) = 0 from rfl]
  exact (not_le_of_gt sizes.2) (closure_bound d g hg ha)

/-- Question 45 (943–944). The same example rules out all Hausdorff
group topologies and, in particular, all precompact ones. -/
theorem question45 :
    S45.Infinite ∧ #G45 ≤ 2 ^ ((2 : Cardinal.{0}) ^ #S45) ∧ zClosure S45 = Set.univ ∧
    ∀ t : TopologicalSpace G45, @T2Space G45 t →
      @ContinuousAdd G45 t _ → ¬ @Dense G45 t S45 := by
  have hi : Function.Injective line45 := by
    simpa using line45_inj 1 one_ne_zero
  have hs : range line45 ⊆ S45 := subset_union_left
  refine ⟨(infinite_range_of_injective hi).mono hs, sizes.1,
    line_dense line45_inj Set.infinite_univ (by rw [image_univ]; exact hs), ?_⟩
  intro t ht ha
  exact no_dense

#print axioms problem44
#print axioms question45
end TopologyII.Markov
