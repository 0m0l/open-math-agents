import OMAStatements.S_mo_491981
import Mathlib

open OMA.S_mo_491981

private lemma reflPoly_mul (p q : Polynomial ℤ) :
    reflPoly (p * q) = reflPoly p * reflPoly q := by
  unfold reflPoly; simp [Polynomial.mul_comp]

private lemma reflPoly_sub (p q : Polynomial ℤ) :
    reflPoly (p - q) = reflPoly p - reflPoly q := by
  unfold reflPoly; simp [Polynomial.sub_comp]

private lemma reflPoly_add (p q : Polynomial ℤ) :
    reflPoly (p + q) = reflPoly p + reflPoly q := by
  unfold reflPoly; simp [Polynomial.add_comp]

private lemma reflPoly_smul (c : ℤ) (p : Polynomial ℤ) :
    reflPoly (c • p) = c • reflPoly p := by
  unfold reflPoly; simp

private lemma reflPoly_neg (p : Polynomial ℤ) :
    reflPoly (-p) = -reflPoly p := by
  unfold reflPoly; simp [Polynomial.neg_comp]

private lemma reflPoly_X : reflPoly Polynomial.X = -Polynomial.X := by
  unfold reflPoly; simp [Polynomial.X_comp]

private lemma reflPoly_invol (p : Polynomial ℤ) : reflPoly (reflPoly p) = p := by
  unfold reflPoly
  rw [Polynomial.comp_assoc]
  simp [Polynomial.neg_comp, Polynomial.X_comp]

private lemma X_mul_diffQuot (p : Polynomial ℤ) :
    Polynomial.X * diffQuot p = p - reflPoly p := by
  unfold diffQuot
  have h := Polynomial.X_mul_divX_add (p - reflPoly p)
  have hc : (p - reflPoly p).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_eq_eval_zero]
    unfold reflPoly
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, neg_zero, sub_self]
  rw [hc, map_zero, add_zero] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mo_491981.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Integral rank-1 Weyl algebra identities on ℤ[X]
    intro p q k
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]; ring
    · exact Polynomial.derivative_mul
    · rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow]
      rw [← Polynomial.smul_eq_C_mul]
      simp only [Polynomial.smul_eq_C_mul]
      ring
  · -- (2) Symplectic reflection -I on (ℝ^2, ω)
    intro u v
    unfold stdSymp
    refine ⟨by ring, by simp, by simp, fun h => ?_⟩
    ext
    · have h1 := congr_arg Prod.fst h; simp at h1 ⊢; linarith
    · have h2 := congr_arg Prod.snd h; simp at h2 ⊢; linarith
  · -- (3) Integral rank-1 Dunkl / rational Cherednik algebra over ℤ[X]
    intro c p
    have hinv : reflPoly (reflPoly p) = p := reflPoly_invol p
    have hXd : Polynomial.X * diffQuot p = p - reflPoly p := X_mul_diffQuot p
    have hdX : diffQuot (Polynomial.X * p) = p + reflPoly p := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
      rw [X_mul_diffQuot, reflPoly_mul, reflPoly_X]; ring
    have hcomm : dunkl c (Polynomial.X * p) - Polynomial.X * dunkl c p =
        p - (2 * c) • reflPoly p := by
      unfold dunkl
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, hdX,
        mul_sub, mul_smul_comm, hXd]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      ring
    have hsX : reflPoly (Polynomial.X * p) = -(Polynomial.X * reflPoly p) := by
      rw [reflPoly_mul, reflPoly_X]; ring
    have hsD : reflPoly (dunkl c p) = -dunkl c (reflPoly p) := by
      have hs_deriv : reflPoly (Polynomial.derivative p) =
          -Polynomial.derivative (reflPoly p) := by
        unfold reflPoly
        rw [Polynomial.derivative_comp, Polynomial.derivative_neg, Polynomial.derivative_X]; ring
      have hs_dq : reflPoly (diffQuot p) = diffQuot p := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
        have h1 : reflPoly (Polynomial.X * diffQuot p) = -(Polynomial.X * reflPoly (diffQuot p)) := by
          rw [reflPoly_mul, reflPoly_X]; ring
        rw [X_mul_diffQuot, reflPoly_sub, hinv] at h1
        have h2 : Polynomial.X * reflPoly (diffQuot p) = p - reflPoly p := by
          have hneg := congr_arg Neg.neg h1
          simp only [neg_sub, neg_neg] at hneg
          exact hneg.symm
        rw [h2, X_mul_diffQuot]
      have hdq_refl : diffQuot (reflPoly p) = -diffQuot p := by
        apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
        rw [X_mul_diffQuot, hinv, mul_neg, X_mul_diffQuot]; ring
      unfold dunkl
      rw [reflPoly_sub, hs_deriv, reflPoly_smul, hs_dq, hdq_refl, smul_neg]
      ring
    exact ⟨hinv, hXd, hdX, hcomm, hsX, hsD⟩
