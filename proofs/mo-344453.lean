import OMAStatements.S_mo_344453
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344453.main := by
  have hsq : ∀ q : ℝ, ‖(Real.sqrt q : ℂ)‖ = Real.sqrt q := by
    intro q
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg q)]
  have hpow : ∀ q : ℝ, 0 ≤ q → ∀ d : ℕ, Real.sqrt q ^ d = Real.sqrt (q ^ d) := by
    intro q hq d
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hq d) (pow_nonneg (Real.sqrt_nonneg q) d)]
    rw [← mul_pow, Real.mul_self_sqrt hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq d hd α β hα hβ
    have hb : ‖β‖ = 1 := by
      have h : ‖β‖ ^ d = 1 := by rw [← norm_pow, hβ, hα]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg β) (by omega)).1 h
    refine ⟨?_, ?_, ?_⟩
    · rw [norm_mul, hsq, hα, mul_one]
    · rw [norm_mul, norm_pow, hsq, hα, mul_one, hpow q hq.le]
    · rw [norm_mul, hsq, hb, mul_one]
  · intro d hd ζ hζ c T
    have h := X_pow_sub_C_eq_prod hζ (show 0 < d by omega) (α := c * T) (a := (c*T)^d) rfl
    have h2 := congrArg (Polynomial.eval 1) h
    simp [Polynomial.eval_prod] at h2
    rw [← mul_pow, h2]
    apply Finset.prod_congr rfl
    intro j _
    ring
  · intro q hq d γ hγ
    rw [norm_pow, hγ, hpow q hq]
  · intro m _
    refine ⟨fun X => by ring, ?_, by ring⟩
    rw [Complex.norm_natCast, Real.sqrt_sq (Nat.cast_nonneg m)]
