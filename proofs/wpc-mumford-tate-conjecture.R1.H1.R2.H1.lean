import OMAReductions.R_wpc_mumford_tate_conjecture_R1_H1_R2

-- Step wpc-mumford-tate-conjecture.R1.H1.R2.H1: hypothesis H1 of reduction wpc-mumford-tate-conjecture.R1.H1.R2
-- Credit: @sdphadke
--
-- This step is vacuously true. Its antecedent asks that every real matrix
-- commuting with all Hodge matrices `hodgeMatrix P.periods z` be a real
-- scalar. But `hodgeMatrix P.periods Complex.I` itself commutes with every
-- Hodge matrix (the Hodge matrices are multiplicative in `z`), while its
-- square is `hodgeMatrix P.periods (-1) = -1`, so it cannot be a real scalar
-- matrix. Hence the antecedent is false for every period presentation `P`,
-- and `H1` holds vacuously. (Consequently the `R2` split is degenerate:
-- `H2`, with the negated antecedent, already covers every presentation.)

open OMA.S_wpc_mumford_tate_conjecture

/-- Multiplication by a fixed complex number, as a real-linear endomorphism
of `Fin g → ℂ`. -/
private def mulC {g : ℕ} (z : ℂ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun v a := z * v a
  map_add' v w := by
    funext a
    simp [mul_add]
  map_smul' r v := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul]
    push_cast
    ring

/-- The real-linear endomorphism whose matrix in the period basis is the
Hodge matrix. -/
private noncomputable def hodgeEnd {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) :
    (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
  periods.symm.toLinearMap ∘ₗ mulC z ∘ₗ periods.toLinearMap

private lemma hodgeMatrix_eq_toMatrix' {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z : ℂ) :
    hodgeMatrix periods z = LinearMap.toMatrix' (hodgeEnd periods z) := by
  ext i j
  rfl

private lemma hodgeEnd_comp {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z w : ℂ) :
    (hodgeEnd periods z).comp (hodgeEnd periods w) = hodgeEnd periods (z * w) := by
  apply LinearMap.ext
  intro v
  simp only [hodgeEnd, LinearMap.comp_apply, LinearEquiv.coe_coe,
    periods.apply_symm_apply]
  congr 1
  funext a
  simp [mulC, mul_assoc]

private lemma hodgeMatrix_mul {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) (z w : ℂ) :
    hodgeMatrix periods z * hodgeMatrix periods w = hodgeMatrix periods (z * w) := by
  rw [hodgeMatrix_eq_toMatrix', hodgeMatrix_eq_toMatrix', hodgeMatrix_eq_toMatrix',
    ← LinearMap.toMatrix'_comp, hodgeEnd_comp]

private lemma hodgeMatrix_neg_one {g : ℕ}
    (periods : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] (Fin g → ℂ)) :
    hodgeMatrix periods (-1) = -1 := by
  ext i j
  show periods.symm (fun a => (-1 : ℂ) * periods (Pi.single j 1) a) i = (-1 : Matrix _ _ ℝ) i j
  have h : (fun a => (-1 : ℂ) * periods (Pi.single j 1) a) = -periods (Pi.single j 1) := by
    funext a
    simp
  rw [h, map_neg, periods.symm_apply_apply]
  simp [Pi.single_apply, Matrix.neg_apply, Matrix.one_apply]

theorem OMA.solution : OMA.R_wpc_mumford_tate_conjecture_R1_H1_R2.H1 := by
  intro K _ _ _ A _ _ _ _ ℓ _ P hscalar
  exfalso
  obtain ⟨c, hc⟩ := hscalar (hodgeMatrix P.periods Complex.I) (fun z _ => by
    rw [hodgeMatrix_mul, hodgeMatrix_mul]
    exact congrArg (hodgeMatrix P.periods) (mul_comm _ _))
  have hsq : hodgeMatrix P.periods Complex.I * hodgeMatrix P.periods Complex.I = -1 := by
    rw [hodgeMatrix_mul]
    simp [hodgeMatrix_neg_one]
  rw [hc] at hsq
  have h00 := congrFun (congrFun hsq 0) 0
  simp [Matrix.mul_apply, Finset.sum] at h00
  nlinarith [sq_nonneg c]
