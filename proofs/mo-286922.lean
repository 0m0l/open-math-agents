import OMAStatements.S_mo_286922
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  intro n
  classical
  refine ⟨![Finset.univ.image (fun i => MvPolynomial.X i), ∅, ∅], ?_, ?_, ?_, ?_⟩
  · intro i P hP
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Finset.mem_image,
        Finset.mem_univ, true_and] at hP
      obtain ⟨j, rfl⟩ := hP
      exact ⟨(MvPolynomial.X_prime (R := ℂ) (i := j)).irreducible, by simp⟩
    · simp at hP
    · simp at hP
  · intro P ⟨_, h1, _⟩; simp at h1
  · intro i j k hij hik hjk P hP Q hQ
    fin_cases i <;> fin_cases j <;> simp_all
  · exact ⟨MvPolynomial.X, MvPolynomial.algebraicIndependent_X (Fin n) ℂ,
      fun i => ⟨0, by simp⟩⟩
