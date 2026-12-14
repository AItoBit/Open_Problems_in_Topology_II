import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! Chapter 45, Question 3.2. Minimality and asymptotic pairs
under a unit-time suspension. -/

namespace MinimalFlows
open Set Topology Filter

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

structure Flow (Y : Type) [MetricSpace Y] where
  act : ℝ → Y → Y
  zero : ∀ y, act 0 y = y
  add : ∀ s t y, act (s+t) y = act s (act t y)
  continuous : Continuous (fun p : ℝ × Y => act p.1 p.2)

def Flow.Minimal (F : Flow Y) : Prop := ∀ y, DenseRange (fun t => F.act t y)

def Flow.Asymptotic (F : Flow Y) (a b : Y) : Prop :=
  Tendsto (fun t => dist (F.act t a) (F.act t b)) atTop (𝓝 0)

/-- Only the properties of the section used in the transfer argument. -/
structure UnitSection (f : X → X) (F : Flow Y) where
  embed : X → Y
  continuous : Continuous embed
  injective : Function.Injective embed
  meets : ∀ y, ∃ x s, F.act s (embed x) = y
  returns : ∀ x, F.act 1 (embed x) = embed (f x)

variable {f : X → X} {F : Flow Y}

theorem UnitSection.iterate (S : UnitSection f F) (x : X) (n : ℕ) :
    F.act n (S.embed x) = S.embed (f^[n] x) := by
  induction n with
  | zero => rw [Nat.cast_zero, F.zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, F.add, ih, S.returns, Function.iterate_succ_apply']

theorem UnitSection.minimal (S : UnitSection f F)
    (h : ∀ x, DenseRange (fun n : ℕ => f^[n] x)) : F.Minimal := by
  intro y z
  obtain ⟨x,s,rfl⟩ := S.meets y
  obtain ⟨w,r,rfl⟩ := S.meets z
  refine mem_closure_iff.mpr ?_
  intro V hv hw
  have hc : Continuous (fun u => F.act r (S.embed u)) :=
    F.continuous.comp (continuous_const.prodMk S.continuous)
  obtain ⟨_,hn,⟨n,rfl⟩⟩ := mem_closure_iff.mp (h x w) _ (hv.preimage hc) hw
  refine ⟨_, hn, ⟨r + n - s, ?_⟩⟩
  change F.act (r + ↑n - s) (F.act s (S.embed x)) = F.act r (S.embed (f^[n] x))
  rw [← F.add, sub_add_cancel, F.add, S.iterate]

theorem UnitSection.asymptotic [CompactSpace X] (S : UnitSection f F) {x y : X}
    (h : Tendsto (fun n : ℕ => dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) :
    F.Asymptotic (S.embed x) (S.embed y) := by
  let I := Icc (0 : ℝ) 1
  let H (p : I × X) := F.act p.1.val (S.embed p.2)
  have hc : Continuous H :=
    F.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (S.continuous.comp continuous_snd))
  have hu := CompactSpace.uniformContinuous_of_continuous hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h δ hδ)
  refine eventually_atTop.mpr ⟨(N : ℝ), fun t ht => ?_⟩
  let n := ⌊t⌋₊
  have ht0 := (Nat.cast_nonneg N).trans ht
  let r : I := ⟨t - n, sub_nonneg.mpr (Nat.floor_le ht0),
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Nat.lt_floor_add_one t).le)⟩
  have hrepr (a : X) : H (r,f^[n] a) = F.act t (S.embed a) := by
    change F.act (t - n) (S.embed (f^[n] a)) = _
    rw [← S.iterate, ← F.add, sub_add_cancel]
  have hbase := hN n (Nat.le_floor ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hbase
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← hrepr, ← hrepr]
  apply hd
  rw [Prod.dist_eq]
  exact max_lt (by simpa using hδ) hbase

/-- The suspension conclusion conditional on the discrete input and section.
In particular, convergence holds at every large real time. -/
theorem suspension [CompactSpace X] (S : UnitSection f F)
    (hm : ∀ x, DenseRange (fun n : ℕ => f^[n] x))
    (ha : ∃ x y : X, x ≠ y ∧
      Tendsto (fun n : ℕ => dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)) :
    F.Minimal ∧ ∃ a b, a ≠ b ∧ F.Asymptotic a b := by
  obtain ⟨x,y,hne,ht⟩ := ha
  exact ⟨S.minimal hm, S.embed x,S.embed y,fun h => hne (S.injective h),S.asymptotic ht⟩

/-- Two distinct points on one orbit of a compact minimal flow stay apart. -/
theorem same_orbit [CompactSpace Y] (hm : F.Minimal) (a : Y) (r : ℝ)
    (hne : a ≠ F.act r a) : ∃ ε > 0, ∀ t, ε ≤ dist (F.act t a) (F.act t (F.act r a)) := by
  haveI : Nonempty Y := ⟨a⟩
  have hc : Continuous (fun z => F.act r z) := F.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_id.dist hc).continuousOn
  have hn : z ≠ F.act r z := by
    intro he
    have hs : range (fun t => F.act t z) ⊆ {y | y = F.act r y} := by
      rintro _ ⟨t,rfl⟩
      change F.act t z = F.act r (F.act t z)
      rw [← F.add, add_comm, F.add, ← he]
    exact hne (closure_minimal hs (isClosed_eq continuous_id hc) (hm z a))
  refine ⟨_, dist_pos.mpr hn, fun t => ?_⟩
  rw [← F.add t r, add_comm t r, F.add]
  exact hz (mem_univ (F.act t a))

theorem distinct_orbits [CompactSpace Y] (hm : F.Minimal) {a b : Y} (hne : a ≠ b)
    (ha : F.Asymptotic a b) : ∀ r, F.act r a ≠ b := by
  rintro r rfl
  obtain ⟨ε,hε,he⟩ := same_orbit hm a r hne
  obtain ⟨t, ht⟩ := (Metric.tendsto_nhds.mp ha ε hε).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at ht
  exact (not_lt_of_ge (he t)) ht

#print axioms UnitSection.minimal
#print axioms UnitSection.asymptotic
#print axioms suspension
#print axioms distinct_orbits
end MinimalFlows
