import OMAStatements.S_mo_362553
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_362553

theorem x214w7_lat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    intLattice n ≤ (intLattice n).comap
      (Matrix.mulVecLin (M.map (Int.cast : ℤ → ℝ))).toAddMonoidHom := by
  intro x hx
  have hx' : ∀ i, ∃ k : ℤ, x i = k := hx
  choose k hk using hx'
  show ∀ i, ∃ m : ℤ, (M.map (Int.cast : ℤ → ℝ)).mulVec x i = m
  intro i
  refine ⟨∑ j, M i j * k j, ?_⟩
  simp [Matrix.mulVec, dotProduct, hk]

noncomputable def x214w7Psi {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Torus n →+ Torus n :=
  QuotientAddGroup.map _ _ (Matrix.mulVecLin (M.map (Int.cast : ℤ → ℝ))).toAddMonoidHom
    (x214w7_lat M)

theorem x214w7Psi_mk {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    x214w7Psi M (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ((M.map (Int.cast : ℤ → ℝ)).mulVec x) := rfl

theorem x214w7Psi_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) (y : Torus n) :
    x214w7Psi (M * N) y = x214w7Psi M (x214w7Psi N y) := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    have hm : (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)
    rw [x214w7Psi_mk, x214w7Psi_mk, x214w7Psi_mk, hm, Matrix.mulVec_mulVec]

theorem x214w7Psi_one {n : ℕ} (y : Torus n) : x214w7Psi 1 y = y := by
  induction y using QuotientAddGroup.induction_on with
  | H x =>
    rw [x214w7Psi_mk]
    simp

theorem x214w7Psi_cont {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Continuous (x214w7Psi M) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (intLattice n)).continuous_iff]
  have : (x214w7Psi M) ∘ (QuotientAddGroup.mk : (Fin n → ℝ) → Torus n) =
      (QuotientAddGroup.mk : (Fin n → ℝ) → Torus n) ∘ (fun x => (M.map (Int.cast : ℤ → ℝ)).mulVec x) := by
    funext x; rfl
  rw [this]
  exact QuotientAddGroup.continuous_mk.comp (continuous_const.matrix_mulVec continuous_id)

noncomputable def x214w7Phi {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : Torus n ≃+ Torus n where
  toFun := x214w7Psi A.val
  invFun := x214w7Psi A⁻¹.val
  left_inv y := by
    rw [← x214w7Psi_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, x214w7Psi_one]
  right_inv y := by
    rw [← x214w7Psi_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, x214w7Psi_one]
  map_add' a b := map_add _ a b

theorem OMA.solution : type_of% @OMA.S_mo_362553.main := by
  intro n
  refine ⟨x214w7Phi, ?_, ?_, ?_, ?_⟩
  · ext y
    show x214w7Psi (1 : Matrix.GeneralLinearGroup (Fin n) ℤ).val y = y
    rw [Units.val_one, x214w7Psi_one]
  · intro A B
    ext y
    show x214w7Psi (A * B).val y = x214w7Psi A.val (x214w7Psi B.val y)
    rw [Units.val_mul, x214w7Psi_mul]
  · intro A x
    rfl
  · intro A
    exact x214w7Psi_cont A.val
