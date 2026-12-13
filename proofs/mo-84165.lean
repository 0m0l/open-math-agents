import OMAStatements.S_mo_84165

/-!
# Disproof for MathOverflow 84165

Refutes `OMA.S_mo_84165.main`: with the plus sign in `F ψ = ∑ i, X i ^ 5 + C (5 * ψ) * ∏ i, X i`,
at `ψ = -1` (so `ψ ^ 5 = -1 ≠ 1`), the point `z = (1, 1, 1, 1, 1) ≠ 0` satisfies `F (-1) z = 0`
and `pderiv i (F (-1)) z = 0` for every `i : Fin 5`.
-/

open MvPolynomial

/-- `ψ = -1` and `z = (1, 1, 1, 1, 1)` give a singular point of `F (-1)` with `ψ ^ 5 ≠ 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro hmain
  have hpsi : ((-1 : ℂ) ^ 5) ≠ 1 := by norm_num
  let z : Fin 5 → ℂ := fun _ => 1
  have hz : z ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [z] at h
  have hF : eval z (OMA.S_mo_84165.F (-1)) = 0 := by
    simp [OMA.S_mo_84165.F, z]
  obtain ⟨i, hi⟩ := hmain (-1) hpsi z hz hF
  apply hi
  fin_cases i <;>
    simp [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five, z]
