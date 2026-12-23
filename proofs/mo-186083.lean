import OMAStatements.S_mo_186083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186083.main := by
  intro φ hφ hnn hsupp hint
  exfalso
  -- The hypothesis `ContDiff ℝ ⊤ φ` uses `⊤ = ω`, so φ is real-analytic.
  have hana : AnalyticOnNhd ℝ φ Set.univ := by
    first
    | exact hφ.analyticOnNhd
    | exact (contDiff_omega_iff_analyticOnNhd.mp hφ)
    | exact fun x _ => hφ.contDiffAt.analyticAt
    | exact fun x _ => (hφ.contDiffAt (x := x)).analyticAt
  have hI : Set.Ioi (1:ℝ) ∈ nhds (2:ℝ) := by
    first
    | exact Ioi_mem_nhds (by norm_num)
    | exact Set.Ioi_mem_nhds (by norm_num)
  have hev : φ =ᶠ[nhds (2:ℝ)] (0 : ℝ → ℝ) := by
    filter_upwards [hI] with y hy
    show φ y = 0
    apply hsupp
    intro h
    have h2 := h.2
    have hy' : (1:ℝ) < y := hy
    linarith
  have h0 := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ (2:ℝ)) hev
  have hz : ∀ y, φ y = 0 := fun y => h0 (Set.mem_univ y)
  simp only [hz, intervalIntegral.integral_zero] at hint
  norm_num at hint
