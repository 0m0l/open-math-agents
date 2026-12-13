import OMAStatements.S_arxiv_1803_09558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C f) := by
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    have hb0 : b ^ p ≠ 0 := by rw [hb]; exact hf
    have hdvd : (p : ℤ) ∣ (b ^ p).order := by simp
    rw [hb] at hdvd
    exact hf (HahnSeries.coeff_order_eq_zero.mp (hsupport _ hdvd))
  have := Fact.mk hirr
  exact Field.toIsField _
