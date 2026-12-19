import OMAStatements.S_mo_455463
import Mathlib

/-!
# MathOverflow 455463: the formal statement is false

Credit: @minilozio

The formal statement quantifies over test functions `φ` with `ContDiff ℝ ⊤ φ` and compact support.
In this Mathlib the smoothness exponent lives in `WithTop ℕ∞`, whose top element means real-analytic.
A real-analytic function on the connected, noncompact space `EuclideanSpace ℝ (Fin 3)` with compact
support vanishes on a nonempty open set, hence everywhere (identity principle). So the only admissible
test function is `0`, both integral identities read `0 = -0` with the weak gradient `g = 0`, and
every function in `L^6` is a weak solution for every forcing term.

Counterexample to uniqueness: `f = 0`, `u = 0`, and `v` the indicator of the unit ball. Both are in
`L^6`, and they differ exactly on the unit ball, which has positive volume.

This refutes the formalization only (the test functions should be smooth, not analytic); it says
nothing about the uniqueness question asked in the source.
-/

open MeasureTheory OMA.S_mo_455463

/-- A real-analytic function on the space with compact support is identically zero. -/
lemma M455463_zero (φ : Space → ℝ) (h : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  have hne : tsupport φ ≠ Set.univ := IsCompact.ne_univ hc
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  rw [notMem_tsupport_iff_eventuallyEq] at hz
  have han : AnalyticOnNhd ℝ φ Set.univ := h.analyticOnNhd
  have key := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz
  funext x
  exact key (Set.mem_univ x)

/-- Since the only admissible test function is zero, every function in `L^6` is a weak solution. -/
lemma M455463_weak (f u : Space → ℝ) (hu : MemLp u 6 volume) : IsWeakSolution f u := by
  refine ⟨hu, fun _ => 0, fun _ => MemLp.zero, ?_⟩
  intro φ hφ hc
  obtain rfl := M455463_zero φ hφ hc
  simp [partialDeriv]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455463.main) := by
  intro h
  have hv : MemLp (Set.indicator (Metric.ball (0 : Space) 1) (fun _ => (1 : ℝ))) 6 volume :=
    memLp_indicator_const 6 Metric.isOpen_ball.measurableSet 1
      (Or.inr measure_ball_lt_top.ne)
  have h0 := h 0 0 _ MemLp.zero (M455463_weak 0 0 MemLp.zero) (M455463_weak 0 _ hv)
  have hpos : 0 < volume (Metric.ball (0 : Space) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  rw [Filter.EventuallyEq, ae_iff] at h0
  have hset : {a | ¬ (0 : Space → ℝ) a
      = Set.indicator (Metric.ball (0 : Space) 1) (fun _ => (1 : ℝ)) a} = Metric.ball 0 1 := by
    ext x
    by_cases hx : x ∈ Metric.ball (0 : Space) 1 <;> simp [hx]
  rw [hset] at h0
  exact hpos.ne' h0
