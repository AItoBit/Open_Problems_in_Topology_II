import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

/-! Chapter 51. Locality of compactness and upper convergence for
disjoint open covers, and uniqueness on connected time domains. -/

namespace SolutionSpaces
open Set Topology Filter

variable {M G J : Type} [TopologicalSpace M] [TopologicalSpace G]

/-- M is the time-state domain, G the space of trajectories with its graph
topology. No local compactness of the ambient state space is required. -/
def slice (graph : G → Set M) (Z : Set G) (K : Set M) : Set G :=
  {z | z ∈ Z ∧ graph z ⊆ K}

def CompactSlices (graph : G → Set M) (Z : Set G) (U : Set M) : Prop :=
  ∀ K ⊆ U, IsCompact K → IsCompact (slice graph Z K)

/-- The subsequence definition from p. 562. -/
def UpperLimit (graph : G → Set M) (W : ℕ → Set G) (Z : Set G) (U : Set M) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ j : ℕ → ℕ, StrictMono j →
    ∀ z : ℕ → G, (∀ n, z n ∈ slice graph (W (j n)) K) →
    ∃ a ∈ Z, ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (z ∘ p) atTop (𝓝 a)

structure Patches (V : J → Set M) (U : Set M) : Prop where
  opens : ∀ i, IsOpen (V i)
  covers : U ⊆ ⋃ i, V i
  disjoint : ∀ i j, i ≠ j → Disjoint (V i) (V j)

variable {U : Set M} {V : J → Set M}

theorem Patches.cut_compact (h : Patches V U) {K : Set M} (hku : K ⊆ U)
    (hk : IsCompact K) (i : J) : IsCompact (K ∩ V i) := by
  let O := ⋃ j ∈ ({i} : Set J)ᶜ, V j
  have ho : IsOpen O := isOpen_biUnion (fun j _ => h.opens j)
  have he : K ∩ V i = K ∩ Oᶜ := by
    ext x
    constructor
    · rintro ⟨hx,hi⟩
      refine ⟨hx, fun hm => ?_⟩
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hm
      exact disjoint_left.mp (h.disjoint j i hj) hxj hi
    · rintro ⟨hx,ho⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp (h.covers (hku hx))
      by_cases he : j = i
      · exact ⟨hx, he ▸ hj⟩
      · exact (ho (mem_iUnion₂.mpr ⟨j,he,hj⟩)).elim
  rw [he]
  exact hk.inter_right ho.isClosed_compl

theorem Patches.connected_patch (h : Patches V U) {K : Set M}
    (hku : K ⊆ U) (hk : IsConnected K) : ∃ i, K ⊆ V i := by
  obtain ⟨x,hx⟩ := hk.nonempty
  obtain ⟨i,hxi⟩ := mem_iUnion.mp (h.covers (hku hx))
  let O := ⋃ j ∈ ({i} : Set J)ᶜ, V j
  have ho : IsOpen O := isOpen_biUnion (fun j _ => h.opens j)
  have hd : Disjoint (V i) O := by
    refine disjoint_left.mpr fun y hy hm => ?_
    obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hm
    exact disjoint_left.mp (h.disjoint j i hj) hyj hy
  have hs : K ⊆ V i ∪ O := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (h.covers (hku hy))
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j,he,hj⟩)
  exact ⟨i, hk.isPreconnected.subset_left_of_subset_union (h.opens i) ho hd hs ⟨x,hx,hxi⟩⟩

variable {graph : G → Set M}

theorem Patches.compact_union (h : Patches V U) (W : J → Set G)
    (hs : ∀ i, ∀ z ∈ W i, (graph z).Nonempty ∧ graph z ⊆ V i)
    (hc : ∀ i, CompactSlices graph (W i) (V i)) :
    CompactSlices graph (⋃ i, W i) U := by
  intro K hku hk
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover V h.opens (hku.trans h.covers)
  have he : slice graph (⋃ i, W i) K = ⋃ i ∈ (s : Set J), slice graph (W i) (K ∩ V i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hzi⟩ := mem_iUnion.mp hz.1
      obtain ⟨x,hx⟩ := (hs i z hzi).1
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (hsub (hz.2 hx))
      have he : i = j := by
        by_contra hn
        exact disjoint_left.mp (h.disjoint i j hn) ((hs i z hzi).2 hx) hxj
      subst j
      exact mem_iUnion₂.mpr ⟨i,hj,hzi,fun y hy => ⟨hz.2 hy,(hs i z hzi).2 hy⟩⟩
    · intro hz
      obtain ⟨i,_,hzi,hk'⟩ := mem_iUnion₂.mp hz
      exact ⟨mem_iUnion.mpr ⟨i,hzi⟩,fun x hx => (hk' hx).1⟩
  rw [he]
  exact s.finite_toSet.isCompact_biUnion fun i _ =>
    hc i _ inter_subset_right (h.cut_compact hku hk i)

/-- The cover can be infinite. Compactness of the test set reduces to
finitely many cells, one of which contains a subsequence. -/
theorem Patches.upper_union (h : Patches V U) (W : J → ℕ → Set G) (Z : J → Set G)
    (hs : ∀ i n, ∀ z ∈ W i n, (graph z).Nonempty ∧ graph z ⊆ V i)
    (hl : ∀ i, UpperLimit graph (W i) (Z i) (V i)) :
    UpperLimit graph (fun n => ⋃ i, W i n) (⋃ i, Z i) U := by
  intro K hku hk j hj z hz
  obtain ⟨s,hsub⟩ := hk.elim_finite_subcover V h.opens (hku.trans h.covers)
  have hc (n : ℕ) : ∃ i : s, z n ∈ slice graph (W i.val (j n)) (K ∩ V i.val) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hz n).1
    obtain ⟨x,hx⟩ := (hs i _ _ hi).1
    obtain ⟨k,hk,hxk⟩ := mem_iUnion₂.mp (hsub ((hz n).2 hx))
    have he : i = k := by
      by_contra hn
      exact disjoint_left.mp (h.disjoint i k hn) ((hs i _ _ hi).2 hx) hxk
    subst k
    exact ⟨⟨i,hk⟩,hi,fun y hy => ⟨(hz n).2 hy,(hs i _ _ hi).2 hy⟩⟩
  choose c hmem using hc
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber c
  have hunb (N : ℕ) : ∃ n > N, c n = i := by
    obtain ⟨n,hn,hle⟩ := (infinite_coe_iff.mp hi).exists_notMem_finite (finite_Iic N)
    exact ⟨n,lt_of_not_ge hle,hn⟩
  obtain ⟨p,hp,hcp⟩ := Nat.exists_strictMono_subsequence hunb
  have hm (n : ℕ) : (z ∘ p) n ∈ slice graph (W i.val ((j ∘ p) n)) (K ∩ V i.val) := by
    have hh := hmem (p n)
    rw [hcp n] at hh
    exact hh
  obtain ⟨a,ha,q,hq,ht⟩ := hl i.val (K ∩ V i.val) inter_subset_right (h.cut_compact hku hk _)
    (j ∘ p) (hj.comp hp) (z ∘ p) hm
  exact ⟨a,mem_iUnion.mpr ⟨i.val,ha⟩,p ∘ q,hp.comp hq,ht⟩

/-- On overlapping patches, local uniqueness of germs suffices for
global uniqueness on a connected common time domain. -/
theorem uniqueness {T : Type} [TopologicalSpace T] [PreconnectedSpace T] [T2Space M]
    {p q : T → M} (hp : Continuous p) (hq : Continuous q)
    (hlocal : ∀ t, p t = q t → ∀ᶠ u in 𝓝 t, p u = q u) {t : T} (ht : p t = q t) :
    p = q := by
  have ho : IsOpen {s | p s = q s} := isOpen_iff_mem_nhds.mpr hlocal
  have he := (show IsClopen {s | p s = q s} from ⟨isClosed_eq hp hq, ho⟩).eq_univ ⟨t,ht⟩
  exact funext fun s => (show s ∈ {s | p s = q s} from he.symm ▸ mem_univ s)

/-- A boundary map is essential relative to the ambient solution space
when it admits no continuous extension over that space. -/
def Nonextendible {E T : Type} [TopologicalSpace E] [TopologicalSpace T]
    (D : Set E) (b : D → T) : Prop :=
  ¬ ∃ e : E → T, Continuous e ∧ ∀ x : D, e x = b x

/-- Problem 5. A residual may take its values in any topological space.
A continuous detector on the complement of the target point gives a
relative obstruction to extending the boundary map. -/
theorem boundary_solution {P T : Type} [TopologicalSpace P] [TopologicalSpace T]
    (D : Set G) (r : G → P) (hr : Continuous r) (p : P)
    (det : {x : P // x ≠ p} → T) (hc : Continuous det)
    (hd : ∀ x ∈ D, r x ≠ p)
    (hne : Nonextendible D (fun x => det ⟨r x,hd x x.property⟩)) :
    ∃ x ∉ D, r x = p := by
  by_contra h
  have ha (x : G) : r x ≠ p := by
    intro he
    by_cases hx : x ∈ D
    · exact hd x hx he
    · exact h ⟨x,hx,he⟩
  exact hne ⟨fun x => det ⟨r x,ha x⟩, hc.comp (hr.subtype_mk ha), fun _ => rfl⟩

/-- A test family detects the extension obstruction without requiring
a parametrization of all trajectories or a unique Cauchy solution. -/
theorem pullback_obstruction {E T : Type} [TopologicalSpace E] [TopologicalSpace T]
    (D : Set G) (b : D → T) (A : Set E) (q : E → G) (hq : Continuous q)
    (ha : MapsTo q A D)
    (ht : Nonextendible A (fun x => b ⟨q x,ha x.property⟩)) :
    Nonextendible D b := by
  rintro ⟨e,he,hb⟩
  exact ht ⟨e ∘ q,he.comp hq,fun x => hb ⟨q x,ha x.property⟩⟩

#print axioms Patches.connected_patch
#print axioms Patches.compact_union
#print axioms Patches.upper_union
#print axioms uniqueness
#print axioms boundary_solution
#print axioms pullback_obstruction
end SolutionSpaces
