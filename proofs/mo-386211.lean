import OMAStatements.S_mo_386211
import Mathlib

open scoped MatrixGroups Real in
open UpperHalfPlane EisensteinSeries in
theorem OMA.solution : type_of% @OMA.S_mo_386211.main := by
  intro γ τ z
  have hc : denom γ τ ≠ 0 := denom_ne_zero γ τ
  let e : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
    { toFun := fun v => Matrix.vecMul v (γ : Matrix (Fin 2) (Fin 2) ℤ)
      invFun := fun v => Matrix.vecMul v ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      left_inv := fun v => by
        simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
      right_inv := fun v => by
        simp only [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one] }
  have heis : ∀ k : ℕ, (∑' v : Fin 2 → ℤ, eisSummand (k : ℤ) v (γ • τ)) =
      denom γ τ ^ k * ∑' v : Fin 2 → ℤ, eisSummand (k : ℤ) v τ := by
    intro k
    simp_rw [eisSummand_SL2_apply, zpow_natCast]
    rw [tsum_mul_left]
    congr 1
    exact e.tsum_eq (fun w => eisSummand (k : ℤ) w τ)
  have hterm : ∀ n, OMA.S_mo_386211.higherTerm (γ • τ) (z / denom γ τ) n =
      OMA.S_mo_386211.higherTerm τ z n := by
    intro n
    simp only [OMA.S_mo_386211.higherTerm]
    split_ifs
    · rw [heis, div_pow]
      have hk : denom γ τ ^ (n + 4) ≠ 0 := pow_ne_zero _ hc
      field_simp
    · rfl
  have hG2 : G2 (γ • τ) = denom γ τ ^ 2 * (G2 τ - D2 γ τ) := by
    have h := congrFun (G2_slash_action γ) τ
    rw [ModularForm.SL_slash_apply] at h
    simp only [Pi.sub_apply] at h
    rw [← h, zpow_neg]
    field_simp
  simp only [OMA.S_mo_386211.sigmaL]
  rw [show (fun n => OMA.S_mo_386211.higherTerm (γ • τ) (z / denom γ τ) n) =
    fun n => OMA.S_mo_386211.higherTerm τ z n from funext hterm, hG2]
  simp only [D2]
  set S := ∑' n, OMA.S_mo_386211.higherTerm τ z n
  have hexp : denom γ τ ^ 2 * (G2 τ - 2 * π * Complex.I * (γ 1 0 : ℂ) / denom γ τ) *
      (z / denom γ τ) ^ 2 / 2 + S =
      (G2 τ * z ^ 2 / 2 + S) - π * Complex.I * (γ 1 0 : ℂ) * z ^ 2 / denom γ τ := by
    field_simp; ring
  rw [hexp, Complex.exp_sub]
  have he : Complex.exp (G2 τ * z ^ 2 / 2 + S) ≠ 0 := Complex.exp_ne_zero _
  have he2 : Complex.exp (π * Complex.I * (γ 1 0 : ℂ) * z ^ 2 / denom γ τ) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp
