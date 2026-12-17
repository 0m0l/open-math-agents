import OMAStatements.S_mo_451119
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_451119.main := by
  intro d r u h
  set θ : ℝ := @inner ℝ _ _ u h with hθ
  have hterm : ∀ n : ℕ,
      (Complex.exp (-(r : ℂ)) * (r : ℂ) ^ n / (n.factorial : ℂ)) *
        Complex.exp (Complex.I * (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ)) =
      Complex.exp (-(r : ℂ)) *
        (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n / (n.factorial : ℂ)) := by
    intro n
    rw [inner_smul_right, ← hθ, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [hterm]
  have hexp := congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ))
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  rw [tsum_mul_left, ← hexp, ← Complex.exp_add]
  congr 1
  ring
