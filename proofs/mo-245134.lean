import OMAStatements.S_mo_245134
import Mathlib

open NormedSpace in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_245134.main := by
  intro A _
  constructor
  · rintro ⟨C, hC, h⟩ x y
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · exact Subsingleton.elim _ _
    let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have hG : Differentiable ℂ (fun z : ℂ => exp (z • x) * y * exp (z • (-x))) := by fun_prop
    have hinv : ∀ z : ℂ, exp (z • x) * exp (z • (-x)) = 1 ∧ exp (z • (-x)) * exp (z • x) = 1 := by
      intro z
      have hc : Commute (z • x) (z • (-x)) :=
        (((Commute.refl x).neg_right).smul_left z).smul_right z
      constructor
      · rw [← exp_add_of_commute hc]; simp
      · rw [← exp_add_of_commute hc.symm]; simp
    have hbd : ∀ z : ℂ, ‖exp (z • x) * y * exp (z • (-x))‖ ≤ ‖y‖ / C := by
      intro z
      let u : Aˣ := ⟨exp (z • x), exp (z • (-x)), (hinv z).1, (hinv z).2⟩
      have hspec : spectrum ℂ (exp (z • x) * y * exp (z • (-x))) = spectrum ℂ y :=
        spectrum.units_conjugate (R := ℂ) (a := y) (u := u)
      have h1 := h (exp (z • x) * y * exp (z • (-x)))
      have h2 : spectralRadius ℂ (exp (z • x) * y * exp (z • (-x))) = spectralRadius ℂ y := by
        unfold spectralRadius; rw [hspec]
      have h3 : spectralRadius ℂ y ≤ ‖y‖₊ := spectrum.spectralRadius_le_nnnorm y
      rw [h2] at h1
      have h4 : ENNReal.ofReal (C * ‖exp (z • x) * y * exp (z • (-x))‖) ≤ ENNReal.ofReal ‖y‖ := by
        rw [ofReal_norm]; exact h1.trans h3
      rw [ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h4
      rw [le_div_iff₀ hC]; linarith
    have hbdd : Bornology.IsBounded (Set.range (fun z : ℂ => exp (z • x) * y * exp (z • (-x)))) := by
      apply (Metric.isBounded_closedBall (x := (0 : A)) (r := ‖y‖ / C)).subset
      rintro - ⟨z, rfl⟩
      simpa using hbd z
    have hconst : ∀ z : ℂ, exp (z • x) * y * exp (z • (-x)) = y := by
      intro z
      have := hG.apply_eq_apply_of_bounded hbdd z 0
      simpa using this
    have hd : HasDerivAt (fun z : ℂ => exp (z • x) * y * exp (z • (-x))) (x * y - y * x) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => exp (z • x) * y * exp (z • (-x)))
          (exp ((0:ℂ) • x) * x * y * exp ((0:ℂ) • (-x))
            + exp ((0:ℂ) • x) * y * (-x * exp ((0:ℂ) • (-x)))) 0 :=
        ((hasDerivAt_exp_smul_const x (0:ℂ)).mul_const y).mul
          (hasDerivAt_exp_smul_const' (-x) (0:ℂ))
      have e : x * y - y * x = exp ((0:ℂ) • x) * x * y * exp ((0:ℂ) • (-x))
            + exp ((0:ℂ) • x) * y * (-x * exp ((0:ℂ) • (-x))) := by
        simp [sub_eq_add_neg]
      rw [e]; exact h1
    have hd0 : HasDerivAt (fun z : ℂ => exp (z • x) * y * exp (z • (-x))) 0 0 := by
      have : (fun z : ℂ => exp (z • x) * y * exp (z • (-x))) = fun _ => y := funext hconst
      rw [this]; exact hasDerivAt_const _ _
    have := hd.unique hd0
    exact sub_eq_zero.mp this
  · intro hcomm
    refine ⟨1, one_pos, fun a => ?_⟩
    have : IsStarNormal a := ⟨hcomm _ _⟩
    rw [IsStarNormal.spectralRadius_eq_nnnorm a, one_mul, ofReal_norm]
    exact le_rfl
