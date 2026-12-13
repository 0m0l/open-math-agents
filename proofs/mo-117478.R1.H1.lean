import OMAReductions.R_mo_117478_R1

/-! mo-117478.R1.H1. The statement's `admissible` quantifies over `u` with `ContDiff ℝ ⊤ u`, and in
Mathlib `(⊤ : WithTop ℕ∞) = ω`, so these `u` are analytic. An analytic function on the connected
space with compact support vanishes near a far point and hence everywhere (identity theorem), so
the defining inequality reads `0 ≤ C * 0` and `admissible s = Set.Ici 0` for every `s`. Then `c = 0` works. -/

namespace MO117478
open OMA.S_mo_117478 MeasureTheory

/-- `ContDiff ℝ ⊤` is analyticity (`⊤ = ω`): a compactly supported such function vanishes. -/
theorem eq_zero_of_analytic (u : Space → ℝ) (hu : ContDiff ℝ ⊤ u) (hc : HasCompactSupport u) :
    u = 0 := by
  have han : AnalyticOnNhd ℝ u Set.univ := hu.analyticOnNhd
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  let x₀ : Space := EuclideanSpace.single 0 (|R| + 1)
  have hx₀ : x₀ ∉ tsupport u := by
    intro hx
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖x₀‖ = |R| + 1 := by
      simp [x₀, abs_of_pos (by positivity : (0:ℝ) < |R| + 1)]
    have := le_abs_self R
    linarith
  have hev : u =ᶠ[nhds x₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hx₀
  funext x
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x₀) hev (Set.mem_univ x)

/-- Every nonnegative constant is admissible, on every set. -/
theorem admissible_eq (s : Set Space) : admissible s = Set.Ici 0 := by
  ext C
  simp only [admissible, Set.mem_ofPred_eq, Set.mem_Ici]
  refine ⟨fun h => h.1, fun hC => ⟨hC, fun u hu hc => ?_⟩⟩
  rw [eq_zero_of_analytic u hu hc]
  simp [den]

end MO117478

open OMA.S_mo_117478 MO117478 in
theorem OMA.solution : OMA.R_mo_117478_R1.H1 := by
  refine ⟨0, ?_, ?_⟩
  · rw [admissible_eq]; exact isLeast_Ici
  · rw [admissible_eq]; simp
