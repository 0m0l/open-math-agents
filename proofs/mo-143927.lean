import OMAStatements.S_mo_143927
import Mathlib.Tactic.Linarith

open OMA.S_mo_143927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143927.main) := by
  intro hclaim
  let p : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0 * MvPolynomial.X 0
  have hdeg2 : ∃ Q : Fin 1 → Fin 1 → ℤ,
      p = ∑ i : Fin 1, ∑ j : Fin 1,
        MvPolynomial.C (Q i j) * MvPolynomial.X i * MvPolynomial.X j := by
    refine ⟨fun _ _ => 1, ?_⟩
    simp [p]
  rcases hclaim 1 le_rfl p hdeg2 with ⟨a, ha⟩
  have hev := congr_arg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ))) ha
  simp [p] at hev
  nlinarith [sq_nonneg (a 0)]
