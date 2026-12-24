import OMAStatements.S_mo_436256
import Mathlib

-- Problem: mo-436256
-- Upstream: https://mathoverflow.net/questions/436256
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε hε
  have diag (m : ℕ) (p : Fin m → ℝ) (d : Fin n → Fin m → H)
      (hd : ∀ i j, i ≠ j → ∑ ω, p ω * ⟪d i ω, d j ω⟫ = 0)
      (a : Fin n → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
      ∑ ω, p ω * ‖∑ i, a i • d i ω‖ ^ 2 =
        ∑ i, ∑ ω, p ω * ‖d i ω‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← mul_assoc (a i), ← sq, ha, one_mul]
    · intro j _ hji
      simp only [mul_left_comm (p _) (a _), ← Finset.mul_sum, hd j i hji,
        mul_zero]
    · simp
  constructor
  · intro d hd
    have point (a : Fin n → ℝ) (ha : ∀ i, a i ^ 2 = 1) :
        ‖∑ i, a i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      simpa using diag 1 (fun _ => 1) (fun i _ => d i)
        (by intro i j hij; simp [hd i j hij]) a ha
    refine ⟨point ε hε, (point ε hε).trans ?_⟩
    simpa using (point (fun _ => 1) (by simp)).symm
  · intro m p d hd
    refine (diag m p d hd ε hε).trans ?_
    simpa using (diag m p d hd (fun _ => 1) (by simp)).symm
