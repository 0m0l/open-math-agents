import OMAStatements.S_mo_422886

open OMA.S_mo_422886

private lemma map_mulVec_comp {k : Type} [Field k] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) k) (σ : k ≃+* k) (v : Fin n → k) :
    (M.map σ).mulVec (σ ∘ v) = σ ∘ (M.mulVec v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum, map_mul]

theorem OMA.solution : type_of% @OMA.S_mo_422886.main := by
  intro k _ n A σ
  have hadd : ∀ x y : Fin n → k, semiMap A σ (x + y) = semiMap A σ x + semiMap A σ y := by
    intro x y
    have hcomp : σ ∘ (x + y) = (σ ∘ x) + (σ ∘ y) := by
      funext i; exact map_add σ (x i) (y i)
    simp only [semiMap, hcomp, Matrix.mulVec_add]
  have hsmul : ∀ (c : k) (x : Fin n → k), semiMap A σ (c • x) = σ c • semiMap A σ x := by
    intro c x
    have hcomp : σ ∘ (c • x) = σ c • (σ ∘ x) := by
      funext i; exact map_mul σ c (x i)
    simp only [semiMap, hcomp, Matrix.mulVec_smul]
  have hinv_left : ∀ x : Fin n → k,
      σ.symm ∘ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec
        (semiMap A σ x) = x := by
    intro x
    simp only [semiMap, Matrix.mulVec_mulVec]
    have h1 : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) *
        (A : Matrix (Fin n) (Fin n) k) = 1 := A.inv_val
    rw [h1, Matrix.one_mulVec]
    funext i
    exact σ.symm_apply_apply (x i)
  have hinv_right : ∀ y : Fin n → k,
      semiMap A σ (σ.symm ∘ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y) = y := by
    intro y
    simp only [semiMap]
    have hcomp : σ ∘ (σ.symm ∘
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y) =
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y := by
      funext i
      exact σ.apply_symm_apply _
    rw [hcomp, Matrix.mulVec_mulVec]
    have h1 : (A : Matrix (Fin n) (Fin n) k) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 := A.val_inv
    rw [h1, Matrix.one_mulVec]
  have hbij : Function.Bijective (semiMap A σ) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun y => σ.symm ∘ ((A⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k).mulVec y,
       hinv_left, hinv_right⟩
  have hzero : ∀ x : Fin n → k, semiMap A σ x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have h0 : semiMap A σ 0 = 0 := by
        have hcomp : σ ∘ (0 : Fin n → k) = 0 := by funext i; exact map_zero σ
        simp only [semiMap, hcomp, Matrix.mulVec_zero]
      exact hbij.1 (hx.trans h0.symm)
    · rintro rfl
      have hcomp : σ ∘ (0 : Fin n → k) = 0 := by funext i; exact map_zero σ
      simp only [semiMap, hcomp, Matrix.mulVec_zero]
  refine ⟨hadd, hsmul, hzero, hbij, ?_, ?_⟩
  · intro B τ x
    simp only [semiMap]
    have hcomp : (τ.trans σ) ∘ x = σ ∘ (τ ∘ x) := rfl
    rw [hcomp, ← Matrix.mulVec_mulVec, map_mulVec_comp]
  · rintro x y ⟨c, hc, rfl⟩
    exact ⟨σ c, (map_ne_zero_iff σ σ.injective).mpr hc, hsmul c y⟩
