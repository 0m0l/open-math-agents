import FormalConjectures.ErdosProblems.«30»

-- Reduction Erdos30.erdos_30.R5 of Erdos Problem 30
-- Credit: @meat-daemon-404
-- Splits h(N) = sqrt(N) + O_eps(N^eps) into the upper bound (H1) and lower bound (H2).

namespace OMA.R_Erdos30_erdos_30_R5

open Filter Erdos30
open scoped Asymptotics

-- H1: Upper bound h(N) - sqrt(N) <= C * N^eps eventually.
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (h N : ℝ) - (N : ℝ).sqrt ≤ C * (N : ℝ) ^ ε

-- H2: Lower bound sqrt(N) - h(N) <= C * N^eps eventually.
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (N : ℝ).sqrt - (h N : ℝ) ≤ C * (N : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos30.erdos_30 := by
  intro h1 h2 ε hε
  obtain ⟨C1, hC1, hup⟩ := h1 ε hε
  obtain ⟨C2, hC2, hlo⟩ := h2 ε hε
  refine Asymptotics.IsBigO.of_bound (max C1 C2) ?_
  filter_upwards [hup, hlo, Filter.eventually_ge_atTop (1 : ℕ)] with N hN1 hN2 hNge
  have hNpos : (0 : ℝ) ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg N) ε
  have hnorm_rhs : ‖(N : ℝ) ^ ε‖ = (N : ℝ) ^ ε := by
    rw [Real.norm_eq_abs, abs_of_nonneg hNpos]
  rw [hnorm_rhs, Real.norm_eq_abs, abs_le]
  constructor
  · have hC : C2 ≤ max C1 C2 := le_max_right C1 C2
    have hmul : C2 * (N : ℝ) ^ ε ≤ max C1 C2 * (N : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hC hNpos
    linarith
  · have hC : C1 ≤ max C1 C2 := le_max_left C1 C2
    have hmul : C1 * (N : ℝ) ^ ε ≤ max C1 C2 * (N : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hC hNpos
    linarith

end OMA.R_Erdos30_erdos_30_R5
