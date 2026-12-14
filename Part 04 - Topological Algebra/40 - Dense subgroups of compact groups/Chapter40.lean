import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Chapter 40 — dense subgroups of compact groups
-/

open Set Topology TopologicalSpace Filter

namespace ComfortGroups

universe u v
variable {X : Type u} [TopologicalSpace X]

def OmegaBounded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, D.Countable → IsCompact (closure D)

/-- An obstruction for Question 2.4. No continuity of q is assumed. -/
theorem no_integer_quotient {G : Type u} [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] [T2Space G] (h : OmegaBounded G)
    (q : G →+ ℤ) : ¬ Function.Surjective q := by
  intro hs
  obtain ⟨g, hg⟩ := hs 1
  let C := (AddSubgroup.zmultiples g).topologicalClosure
  have hc : IsCompact (C : Set G) := by
    apply h
    exact (countable_range (fun n : ℤ => n • g)).mono
      (fun _ hx => AddSubgroup.mem_zmultiples_iff.mp hx)
  have hgc : g ∈ C := (AddSubgroup.zmultiples g).le_topologicalClosure
    (AddSubgroup.mem_zmultiples g)
  let F := fun n : ℕ => {x : G | x ∈ C ∧ ∃ y ∈ C, (4^n : ℕ) • y = (3 : ℕ) • x + g}
  have hclosed : ∀ n, IsClosed (F n) := by
    intro n
    exact hc.isClosed.inter ((hc.image (continuous_id.nsmul (4^n))).isClosed.preimage
      ((continuous_id.nsmul 3).add continuous_const))
  have hd : ∀ n, F (n+1) ⊆ F n := by
    rintro n x ⟨hx, y, hy, he⟩
    refine ⟨hx, 4 • y, C.nsmul_mem hy 4, ?_⟩
    rw [← mul_smul, ← pow_succ]
    exact he
  have hne : ∀ n, (F n).Nonempty := by
    intro n
    have hu : ∃ k : ℕ, 4^n = 3*k+1 := by
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨4*k+1, by rw [pow_succ, hk]; omega⟩
    obtain ⟨k, hk⟩ := hu
    exact ⟨k • g, C.nsmul_mem hgc k, g, hgc,
      by rw [hk, add_smul, one_smul, mul_smul]⟩
  have h0 := hc.of_isClosed_subset (hclosed 0) (fun _ hx => hx.1)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hd hne h0 hclosed
  let n := (3 * q x + 1).natAbs
  obtain ⟨_, y, _, he⟩ := mem_iInter.mp hx n
  have he' := congrArg q he
  simp only [map_add, map_nsmul, hg, nsmul_eq_mul, Nat.cast_ofNat] at he'
  have hn : n = 4^n * (q y).natAbs := by
    change (3 * q x + 1).natAbs = 4^n * (q y).natAbs
    rw [← he', Int.natAbs_mul, Int.natAbs_natCast]
  have hp : 0 < n := by unfold n; omega
  exact (not_le_of_gt (Nat.lt_pow_self (n := n) (a := 4) (by decide)))
    (Nat.le_of_dvd hp ⟨_, hn⟩)

/-- An inducing map into a compact Hausdorff space gives an exact
ambient test for compactness and ω-boundedness. -/
theorem compact_test {K : Type v} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    {f : X → K} (hf : IsInducing f) :
    CompactSpace X ↔ IsClosed (range f) := by
  rw [← isCompact_univ_iff, hf.isCompact_iff, image_univ]
  exact ⟨fun h => h.isClosed, fun h => h.isCompact⟩

theorem omega_test {K : Type v} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    {f : X → K} (hf : IsInducing f) :
    OmegaBounded X ↔ ∀ D : Set X, D.Countable → closure (f '' D) ⊆ range f := by
  constructor
  · intro h D hd
    exact (closure_minimal (image_mono subset_closure)
      ((h D hd).image hf.continuous).isClosed).trans (image_subset_range _ _)
  · intro h D hd
    rw [hf.isCompact_iff, hf.closure_eq_preimage_closure_image,
      image_preimage_eq_of_subset (h D hd)]
    exact isClosed_closure.isCompact

theorem omega_separable [SeparableSpace X] (h : OmegaBounded X) : CompactSpace X := by
  obtain ⟨D, hd, he⟩ := exists_countable_dense X
  exact isCompact_univ_iff.mp (he.closure_eq ▸ h D hd)

section Characters
variable {G : Type u} [Group G] {K : Type v} [CommGroup K] [TopologicalSpace K]

def eval (A : Set (G →* K)) (g : G) : A → K := fun a => a.val g

def weak (A : Set (G →* K)) : TopologicalSpace G :=
  TopologicalSpace.induced (eval A) inferInstance

def PointsSeparate (A : Set (G →* K)) : Prop :=
  ∀ x y, x ≠ y → ∃ a ∈ A, a x ≠ a y

omit [TopologicalSpace K] in
theorem eval_injective {A : Set (G →* K)} (h : PointsSeparate A) :
    Function.Injective (eval A) := by
  intro x y he
  by_contra hn
  obtain ⟨a, ha, hne⟩ := h x y hn
  exact hne (congrFun he ⟨a, ha⟩)

theorem weak_continuity {A B : Set (G →* K)} {f : G → G} :
    @Continuous G G (weak A) (weak B) f ↔
      ∀ b ∈ B, @Continuous G K (weak A) _ (b ∘ f) := by
  letI : TopologicalSpace G := weak A
  unfold weak
  rw [continuous_induced_rng, continuous_pi_iff]
  exact ⟨fun h b hb => h ⟨b,hb⟩, fun h b => h b.val b.property⟩

/-- Problem 3.5. The permutation need not respect the group law. -/
theorem homeomorphic_iff (A B : Set (G →* K)) :
    Nonempty (@Homeomorph G G (weak A) (weak B)) ↔
      ∃ e : G ≃ G, (∀ b ∈ B, @Continuous G K (weak A) _ (b ∘ e)) ∧
        ∀ a ∈ A, @Continuous G K (weak B) _ (a ∘ e.symm) := by
  constructor
  · rintro ⟨⟨e, hf, hb⟩⟩
    exact ⟨e, weak_continuity.mp hf, weak_continuity.mp hb⟩
  · rintro ⟨e, h, k⟩
    exact ⟨@Homeomorph.mk G G (weak A) (weak B) e (weak_continuity.mpr h)
      (weak_continuity.mpr k)⟩

/-- The duality input supplied by the chapter's Theorem 3.1(c) for
point-separating groups of circle characters. -/
def ExactDual (A : Set (G →* K)) : Prop :=
  ∀ a : G →* K, @Continuous G K (weak A) _ a ↔ a ∈ A

/-- Problem 3.4. Exact character groups must lie in one automorphism orbit. -/
theorem orbit_criterion {A B : Set (G →* K)} (ha : ExactDual A) (hb : ExactDual B)
    (e : G ≃* G) :
    (@Continuous G G (weak A) (weak B) e ∧ @Continuous G G (weak B) (weak A) e.symm) ↔
      ∀ b : G →* K, b ∈ B ↔ b.comp e.toMonoidHom ∈ A := by
  rw [weak_continuity, weak_continuity]
  constructor
  · rintro ⟨h, k⟩ b
    constructor
    · exact fun h' => (ha _).mp (h b h')
    · intro h'
      have hcomp := k (b.comp e.toMonoidHom) h'
      apply (hb b).mp
      simpa [Function.comp_def] using hcomp
  · intro h
    refine ⟨fun b hb' => (ha _).mpr ((h b).mp hb'), ?_⟩
    intro a ha'
    apply (hb (a.comp e.symm.toMonoidHom)).mpr
    apply (h _).mpr
    simpa [MonoidHom.comp_assoc] using ha'

theorem weak_compact [CompactSpace K] [T2Space K] (A : Set (G →* K)) :
    @CompactSpace G (weak A) ↔ IsClosed (range (eval A)) :=
  @compact_test G (weak A) _ _ _ _ (eval A) (IsInducing.induced (eval A))

theorem weak_omega [CompactSpace K] [T2Space K] (A : Set (G →* K)) :
    @OmegaBounded G (weak A) ↔
      ∀ D : Set G, D.Countable → closure (eval A '' D) ⊆ range (eval A) :=
  @omega_test G (weak A) _ _ _ _ (eval A) (IsInducing.induced (eval A))

end Characters

/-- The sequence cluster-point formulation of countable compactness. -/
def CountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ s : ℕ → X, ∃ x, MapClusterPt x atTop s

def PCompact (p : Filter ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ s : ℕ → X, ∃ x, Tendsto s p (𝓝 x)

theorem pcompact_product {Y : Type v} [TopologicalSpace Y] {p : Filter ℕ}
    (hx : PCompact p X) (hy : PCompact p Y) : PCompact p (X × Y) := by
  intro s
  obtain ⟨x, hs⟩ := hx fun i => (s i).1
  obtain ⟨y, ht⟩ := hy fun i => (s i).2
  exact ⟨(x, y), hs.prodMk_nhds ht⟩

theorem bad_square_excludes_p (h : ¬ CountablyCompact (X × X))
    {p : Filter ℕ} [p.NeBot] (hp : p ≤ atTop) : ¬ PCompact p X := by
  intro hx
  apply h
  intro s
  obtain ⟨z, hz⟩ := pcompact_product hx hx s
  exact ⟨z, hz.mapClusterPt.mono hp⟩

section TotalDensity
variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every subgroup of an abelian group is normal. -/
def TotalDensity (D : Subgroup G) : Prop :=
  ∀ N : Subgroup G, IsClosed (N : Set G) → (N : Set G) ⊆ closure ((D : Set G) ∩ N)

/-- Q5.9. Only one point per closed cyclic hull must be tested. -/
theorem total_density_iff (D : Subgroup G) :
    TotalDensity D ↔ ∀ g : G,
      g ∈ closure ((D : Set G) ∩ (Subgroup.zpowers g).topologicalClosure) := by
  constructor
  · intro h g
    exact h _ (Subgroup.zpowers g).isClosed_topologicalClosure
      ((Subgroup.zpowers g).le_topologicalClosure (Subgroup.mem_zpowers g))
  · intro h N hn g hg
    have hs := (Subgroup.zpowers g).topologicalClosure_minimal
      (Subgroup.zpowers_le.mpr hg) hn
    exact closure_mono (inter_subset_inter_right _ hs) (h g)

omit [IsTopologicalGroup G] in
/-- A finite-order element is forced into every totally dense subgroup. -/
theorem total_contains_torsion [T2Space G] {D : Subgroup G} (h : TotalDensity D)
    {g : G} (hg : (Subgroup.zpowers g : Set G).Finite) : g ∈ D := by
  have hs := h _ hg.isClosed (Subgroup.mem_zpowers g)
  rw [(hg.subset inter_subset_right).isClosed.closure_eq] at hs
  exact hs.1

end TotalDensity
end ComfortGroups
