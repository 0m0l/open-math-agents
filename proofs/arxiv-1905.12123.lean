import OMAStatements.S_arxiv_1905_12123
import Mathlib
open MeasureTheory OMA.S_arxiv_1905_12123 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12123.main := by
  intro Ω _ μ _ a ha ha' m hm hpair
  have h : ∀ x : ℤ, ∀ᵐ ω ∂μ, m ω x ≤ 1 := by
    intro x
    have h0 := hpair x x
    rw [Matrix.det_fin_two_of, sub_self] at h0
    simp only [mul_zero, ENNReal.ofReal_zero] at h0
    have hmeas : Measurable fun ω => jointCount m x x ω := by
      unfold jointCount
      simp only [if_true]
      exact (Measurable.of_discrete (f := fun n : ℕ => ((n * (n - 1) : ℕ) : ENNReal))).comp (hm x)
    have := (lintegral_eq_zero_iff hmeas).1 h0
    filter_upwards [this] with ω hω
    simp only [jointCount, if_true, Pi.zero_apply, Nat.cast_eq_zero, mul_eq_zero] at hω
    omega
  rw [ae_all_iff]; exact h
