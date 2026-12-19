import OMAStatements.S_mo_38253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38253.main := by
  intro n a
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hprod : ∀ θ : ℝ, (∏ k, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) +
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)))) =
      ∑ σ : Fin n → Bool, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I *
        (((∑ k, if σ k then a k else -(a k) : ℤ)) : ℂ)) * (θ : ℂ)) := by
    intro θ
    have e : ∀ k, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) +
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) =
        ∑ b : Bool, Complex.exp (if b then 2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)
          else -2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (θ : ℂ)) := by
      intro k; rw [Fintype.sum_bool]; simp
    rw [Finset.prod_congr rfl (fun k _ => e k), Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum (fun σ _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  generalize (∑ k, if σ k then a k else -(a k) : ℤ) = s
  by_cases h0 : s = 0
  · rw [if_pos h0]
    subst h0
    simp
    field_simp
    norm_num
  · rw [if_neg h0]
    have hs : (s : ℂ) ≠ 0 := by exact_mod_cast h0
    have hc : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) ≠ 0 := by
      simp [hπ, hs, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hc]
    rw [Complex.sin]
    have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((Real.pi : ℝ) : ℂ))
        = Complex.exp (2 * (Real.pi : ℂ) ^ 2 * (s : ℂ) * Complex.I) := by congr 1; ring
    have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * ((-Real.pi : ℝ) : ℂ))
        = Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (s : ℂ)) * Complex.I) := by
      congr 1; push_cast; ring
    rw [e1, e2]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
