import OMAStatements.S_mo_314180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, h⟩
  have h1 : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (f 0)) :=
    (hf.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : ∀ n : ℕ, (n : ℝ) ≤ f (1 / ((n : ℝ) + 1)) := by
    intro n
    have := h ((n : ℤ) + 1) 1 (by omega) isCoprime_one_right
    push_cast at this
    rw [this]
    apply Real.le_sqrt_of_sq_le
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : Filter.Tendsto (fun n : ℕ => f (1 / ((n : ℝ) + 1))) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono h2 tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop h3 _ h1
