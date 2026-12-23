import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1
import Mathlib

/-! Bridge. For `u₀ = 0` the zero velocity and pressure are a global smooth solution. For `u₀ ≠ 0`
the hypothesis applies: its natural-number energy bounds on `[0, T (k + 1) / (k + 2)]` cover every
`[0, T']` with `T' < T`, and unboundedness beyond every natural `k` gives it beyond every real `M`. -/

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

namespace NSR3R1H1R1H1

theorem zero_sol : NavierStokesExistenceAndSmoothnessRn 1 (fun _ : ℝ³ => (0 : ℝ³)) 0
    (fun _ _ => (0 : ℝ³)) (fun _ _ => (0 : ℝ)) where
  navier_stokes := by intro x t _; simp
  div_free := by intro x t _; simp [divergence]
  initial_condition := by intro x; rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := contDiffOn_const
  integrable := by intro t _; simp
  globally_bounded_energy := ⟨1, by intro t _; simp⟩

theorem exists_k (T T' : ℝ) (hT : 0 < T) (hT' : T' < T) :
    ∃ k : ℕ, T' ≤ T * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
  have hε : 0 < (T - T') / T := div_pos (by linarith) hT
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, ?_⟩
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [div_lt_div_iff₀ hk1 hT] at hk
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end NSR3R1H1R1H1

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H1 := by
  intro h u₀ hu
  by_cases hz : ∃ x, u₀ x ≠ 0
  · rcases h u₀ hu hz with hA | ⟨T, hT, v, p, ⟨h1, h2, h3, h4, h5, h6⟩, h7⟩
    · exact Or.inl hA
    · refine Or.inr ⟨T, hT, v, p, ⟨h1, h2, h3, h4, h5, ?_⟩, ?_⟩
      · intro m T' hT'
        obtain ⟨k, hk⟩ := NSR3R1H1R1H1.exists_k T T' hT hT'
        obtain ⟨C, hC⟩ := h6 m k
        refine ⟨C, fun t ht => ?_⟩
        have := hC t ⟨ht.1, ht.2.trans hk⟩
        rwa [ENNReal.ofReal_natCast]
      · intro M
        obtain ⟨x, t, ht, hv⟩ := h7 ⌈M⌉₊
        exact ⟨x, t, ht, lt_of_le_of_lt (Nat.le_ceil M) hv⟩
  · push_neg at hz
    have e : u₀ = fun _ => 0 := funext hz
    subst e
    exact Or.inl ⟨_, _, NSR3R1H1R1H1.zero_sol⟩
