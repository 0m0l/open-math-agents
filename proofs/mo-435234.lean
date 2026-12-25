import OMAStatements.S_mo_435234
import Mathlib

open OMA.S_mo_435234

private lemma vecMul_ne_zero {K : Type} [Field K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) {v : Fin n → K} (hv : v ≠ 0) :
    Matrix.vecMul v (γ : Matrix (Fin n) (Fin n) K) ≠ 0 := fun h0 ↦ hv <| by
  have h1 := congrArg (fun w ↦ Matrix.vecMul w (↑γ⁻¹ : Matrix (Fin n) (Fin n) K)) h0
  rw [Matrix.vecMul_vecMul, show (γ : Matrix (Fin n) (Fin n) K) * ↑γ⁻¹ = 1 from by
    simpa using congrArg Units.val (mul_inv_cancel γ),
    Matrix.vecMul_one, Matrix.zero_vecMul] at h1
  exact h1

private def vecMulEquiv {K : Type} [Field K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    {v : Fin n → K // v ≠ 0} ≃ {v : Fin n → K // v ≠ 0} where
  toFun ξ := ⟨Matrix.vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K), vecMul_ne_zero γ ξ.2⟩
  invFun ξ := ⟨Matrix.vecMul ξ.1 (↑γ⁻¹ : Matrix (Fin n) (Fin n) K), vecMul_ne_zero γ⁻¹ ξ.2⟩
  left_inv ξ := Subtype.ext <| by
    change Matrix.vecMul (Matrix.vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K)) ↑γ⁻¹ = ξ.1
    rw [Matrix.vecMul_vecMul, show (γ : Matrix (Fin n) (Fin n) K) * ↑γ⁻¹ = 1 from by
      simpa using congrArg Units.val (mul_inv_cancel γ), Matrix.vecMul_one]
  right_inv ξ := Subtype.ext <| by
    change Matrix.vecMul (Matrix.vecMul ξ.1 ↑γ⁻¹) (γ : Matrix (Fin n) (Fin n) K) = ξ.1
    rw [Matrix.vecMul_vecMul, show (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) * γ = 1 from by
      simpa using congrArg Units.val (inv_mul_cancel γ), Matrix.vecMul_one]

theorem OMA.solution : type_of% @OMA.S_mo_435234.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n γ
    exact (vecMulEquiv γ).bijective
  · intro K _ _ _ n Φ η
    constructor
    · intro γ g
      dsimp only [eisSum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      calc ∑ ξ : {v : Fin n → K // v ≠ 0},
              Φ ((a : K) • Matrix.vecMul ξ.1 (↑(γ * g) : Matrix (Fin n) (Fin n) K))
          = ∑ ξ : {v : Fin n → K // v ≠ 0},
              Φ ((a : K) • Matrix.vecMul (vecMulEquiv γ ξ).1 (g : Matrix (Fin n) (Fin n) K)) :=
                Finset.sum_congr rfl fun ξ _ ↦ by
                  congr 2
                  change Matrix.vecMul ξ.1 ((γ : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K)) =
                    Matrix.vecMul (Matrix.vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K)) (g : Matrix (Fin n) (Fin n) K)
                  exact (Matrix.vecMul_vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K) (g : Matrix (Fin n) (Fin n) K)).symm
        _ = ∑ ξ : {v : Fin n → K // v ≠ 0},
              Φ ((a : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K)) :=
                Fintype.sum_equiv (vecMulEquiv γ) _ _ fun _ ↦ rfl
    · intro u g
      dsimp only [eisSum]
      rw [Finset.mul_sum]
      calc ∑ a : Kˣ, (η a : ℂ) *
              ∑ ξ : {v : Fin n → K // v ≠ 0},
                Φ ((a : K) • Matrix.vecMul ξ.1 (↑(scalarGL n u * g) : Matrix (Fin n) (Fin n) K))
          = ∑ a : Kˣ, (η a : ℂ) *
              ∑ ξ : {v : Fin n → K // v ≠ 0},
                Φ (((a * u : Kˣ) : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K)) :=
                Finset.sum_congr rfl fun a _ ↦ by
                  congr 1; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
                  congr 1
                  change (a : K) • Matrix.vecMul ξ.1 ((u : K) • (1 : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K)) =
                    ((a : K) * (u : K)) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K)
                  rw [Algebra.smul_mul_assoc, Matrix.one_mul, Matrix.vecMul_smul, smul_smul]
        _ = ∑ b : Kˣ, (η (b * u⁻¹) : ℂ) *
              ∑ ξ : {v : Fin n → K // v ≠ 0},
                Φ ((b : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K)) :=
                Fintype.sum_equiv (Equiv.mulRight u) _ _ fun a ↦ by
                  simp [mul_inv_cancel_right]
        _ = ∑ b : Kˣ, (η u : ℂ)⁻¹ * ((η b : ℂ) *
              ∑ ξ : {v : Fin n → K // v ≠ 0},
                Φ ((b : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K))) :=
                Finset.sum_congr rfl fun b _ ↦ by
                  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; ring
  · intro n g₁ g₂ s
    rw [Matrix.det_mul, abs_mul]
    have h1 : 0 ≤ |g₁.det| := abs_nonneg _
    have h2 : 0 ≤ |g₂.det| := abs_nonneg _
    rw [Complex.ofReal_mul]; exact Complex.mul_cpow_ofReal_nonneg h1 h2 s
  · intro n u s
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, abs_pow]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg (abs_nonneg u) k) (abs_nonneg u) s, ih]
      by_cases hu : (|u| : ℝ) = 0
      · by_cases hs : s = 0
        · subst hs; simp
        · rw [hu, Complex.ofReal_zero, Complex.zero_cpow hs, mul_zero, Complex.zero_cpow (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hs)]
      · have hne : ((|u| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu
        rw [← Complex.cpow_add _ _ hne]
        congr 1; push_cast; ring
