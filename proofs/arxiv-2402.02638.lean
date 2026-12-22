import OMAStatements.S_arxiv_2402_02638
import Mathlib

open OMA.S_arxiv_2402_02638

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_02638.main := by
  intro m β ν hβ hβ1 hν M J Z hZ
  unfold mittagLeffler
  subst hZ
  set f : ℕ → Matrix (Fin m) (Fin m) ℂ := fun n => (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ • J ^ n
    with hf
  have e : ∀ n : ℕ, (Complex.Gamma (↑((n : ℝ) * β + ν)))⁻¹ •
      ((M : Matrix (Fin m) (Fin m) ℂ) * J * (↑M⁻¹ : Matrix (Fin m) (Fin m) ℂ)) ^ n =
      (M : Matrix (Fin m) (Fin m) ℂ) * f n * (↑M⁻¹ : Matrix (Fin m) (Fin m) ℂ) := by
    intro n
    rw [Units.conj_pow, hf]
    simp only [mul_smul_comm, smul_mul_assoc]
  simp_rw [e]
  by_cases hs : Summable f
  · rw [(hs.mul_left _).tsum_mul_right, hs.tsum_mul_left]
  · have hs' : ¬ Summable (fun n => (M : Matrix (Fin m) (Fin m) ℂ) * f n *
        (↑M⁻¹ : Matrix (Fin m) (Fin m) ℂ)) := by
      intro h'
      apply hs
      have := (h'.mul_left (↑M⁻¹ : Matrix (Fin m) (Fin m) ℂ)).mul_right
        (M : Matrix (Fin m) (Fin m) ℂ)
      refine this.congr fun n => ?_
      simp [mul_assoc]
    rw [tsum_eq_zero_of_not_summable hs', tsum_eq_zero_of_not_summable hs]
    simp
