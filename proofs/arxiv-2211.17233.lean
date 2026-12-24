import OMAStatements.S_arxiv_2211_17233
import Mathlib

open OMA.S_arxiv_2211_17233
open scoped Matrix

private lemma det_fromBlocks_conj_split {n : ℕ}
    (A' B' S : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.fromBlocks A' B' (S * A') (-(S * B'))).det =
      (-2 : ℂ) ^ n * S.det * A'.det * B'.det := by
  have hfac : Matrix.fromBlocks A' B' (S * A') (-(S * B')) =
      Matrix.fromBlocks 1 0 S 1 * Matrix.fromBlocks A' B' 0 ((-2 : ℂ) • (S * B')) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero]
    congr 1
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, one_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_mul, Fintype.card_fin]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_17233.main := by
  refine ⟨?_, ?_⟩
  · intro A B C D A' B' C' D' M a b c d S P P' hP hC' hD'
    have hmul : Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) M 0 1 * P' =
        Matrix.fromBlocks (A' + M * C') (B' + M * D') C' D' := by
      simp [P', Matrix.fromBlocks_multiply]
    have hCD : C = C' ∧ D = D' := by
      have hP2 : P = Matrix.fromBlocks (A' + M * C') (B' + M * D') C' D' := hP.trans hmul
      constructor
      · ext i j
        have := congrArg (fun X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => X (Sum.inr i) (Sum.inl j)) hP2
        simpa [P] using this
      · ext i j
        have := congrArg (fun X : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => X (Sum.inr i) (Sum.inr j)) hP2
        simpa [P] using this
    have hPdet : P.det = P'.det := by
      rw [hP, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, one_mul]
    have hdet4 : P.det = 4 * S.det * A'.det * B'.det := by
      rw [hPdet]
      have hsplit : P' = Matrix.fromBlocks A' B' (S * A') (-(S * B')) := by
        simp [P', hC', hD']
      rw [hsplit, det_fromBlocks_conj_split]
      norm_num
    have hCD_det : 4 * (C.det * D.det) = P.det * S.det := by
      rw [hCD.1, hCD.2, hC', hD', hdet4, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul,
        Fintype.card_fin]
      ring
    have hSdet : S.det = a * d - b * c := by
      rw [Matrix.det_fin_two]
      simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hsym2 : (sym2Mat a b c d).det = (a * d - b * c) ^ 3 := by
      rw [Matrix.det_fin_three]
      simp only [sym2Mat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      ring
    have hrel : (sym2Mat a b c d).det * P.det ^ 3 = 64 * (C.det * D.det) ^ 3 := by
      rw [hsym2, ← hSdet]
      have hcube : (4 * (C.det * D.det)) ^ 3 = (P.det * S.det) ^ 3 := by rw [hCD_det]
      linear_combination -hcube
    refine ⟨hPdet, hCD.1, hCD.2, hdet4, hCD_det, hsym2, hrel, ?_⟩
    intro hne
    have hpow : P.det ^ 3 ≠ 0 := pow_ne_zero 3 hne
    exact eq_div_of_mul_eq hpow hrel
  · intro A B C D A' B' C' D' M Y μ X e X3 P P' lam hP hC' hD'
    have hXdet : X.det = μ * Y.det := by
      rw [Matrix.det_fromBlocks_zero₁₂]
      have h1 : (Matrix.of fun (_ _ : Fin 1) => μ).det = μ := by
        simp [Matrix.det_unique]
      rw [h1, mul_comm]
    have hX3det : X3.det = X.det := Matrix.det_reindex_self e X
    have hlam : lam = μ * X.det := by dsimp only [lam]; rw [hXdet]; ring
    have hmul : Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ) M 0 1 * P' =
        Matrix.fromBlocks (A' + M * C') (B' + M * D') C' D' := by
      simp [P', Matrix.fromBlocks_multiply]
    have hCD : C = C' ∧ D = D' := by
      have hP2 : P = Matrix.fromBlocks (A' + M * C') (B' + M * D') C' D' := hP.trans hmul
      constructor
      · ext i j
        have := congrArg (fun Z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ => Z (Sum.inr i) (Sum.inl j)) hP2
        simpa [P] using this
      · ext i j
        have := congrArg (fun Z : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ => Z (Sum.inr i) (Sum.inr j)) hP2
        simpa [P] using this
    have hPdet : P.det = P'.det := by
      rw [hP, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, one_mul]
    have hdet8 : P.det = -8 * X3.det * A'.det * B'.det := by
      rw [hPdet]
      have hsplit : P' = Matrix.fromBlocks A' B' (X3 * A') (-(X3 * B')) := by
        simp [P', hC', hD']
      rw [hsplit, det_fromBlocks_conj_split]
      norm_num
    have hCD_det : 8 * (C.det * D.det) = P.det * X3.det := by
      rw [hCD.1, hCD.2, hC', hD', hdet8, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul,
        Fintype.card_fin]
      ring
    refine ⟨hXdet, hX3det, hlam, hCD.1, hCD.2, hdet8, hCD_det, ?_⟩
    intro δ_σ δ_σb hσ hσb hμ hδ_prod hδ_Y hδ_pol
    set ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I
    have hω_ne : ω ≠ 0 := by
      dsimp only [ω]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hpol : δ_σ * δ_σb = ω ^ (-6 : ℤ) := by
      have := congrArg (fun z => δ_σ * z) hδ_pol
      simpa [← mul_assoc, mul_inv_cancel₀ hσ] using this
    have hω6 : δ_σ * δ_σb * ω ^ 6 = 1 := by
      rw [hpol, ← zpow_natCast ω 6, ← zpow_add₀ hω_ne]
      norm_num
    have hμ_eq : μ = δ_σ ^ 2 * Y.det * ω ^ 6 := by
      have h1 : μ * δ_σb = δ_σ * Y.det := by
        have := congrArg (fun z => μ * z) hδ_Y
        simpa [← mul_assoc, mul_inv_cancel₀ hμ] using this
      calc μ = μ * (δ_σ * δ_σb * ω ^ 6) := by rw [hω6, mul_one]
        _ = (μ * δ_σb) * δ_σ * ω ^ 6 := by ring
        _ = (δ_σ * Y.det) * δ_σ * ω ^ 6 := by rw [h1]
        _ = δ_σ ^ 2 * Y.det * ω ^ 6 := by ring
    have hμ2 : μ ^ 2 = δ_σ ^ 2 * X.det * ω ^ 6 := by
      rw [hXdet]
      calc μ ^ 2 = μ * μ := sq μ
        _ = μ * (δ_σ ^ 2 * Y.det * ω ^ 6) := by rw [← hμ_eq]
        _ = δ_σ ^ 2 * (μ * Y.det) * ω ^ 6 := by ring
    have hX_cd : δ_σ * δ_σb * X.det = 8 * (C.det * D.det) := by
      rw [← hδ_prod, ← hX3det, hCD_det]
    have hμ2_cd : μ ^ 2 * δ_σb = δ_σ * (8 * (C.det * D.det)) * ω ^ 6 := by
      calc μ ^ 2 * δ_σb = (δ_σ ^ 2 * X.det * ω ^ 6) * δ_σb := by rw [hμ2]
        _ = δ_σ * (δ_σ * δ_σb * X.det) * ω ^ 6 := by ring
        _ = δ_σ * (8 * (C.det * D.det)) * ω ^ 6 := by rw [hX_cd]
    have hmain_id : lam ^ 2 * δ_σb ^ 2 = ω ^ 12 * (8 * C.det * D.det) ^ 3 := by
      have hmul_σ : δ_σ ^ 2 * (lam ^ 2 * δ_σb ^ 2) = δ_σ ^ 2 * (ω ^ 12 * (8 * C.det * D.det) ^ 3) := by
        calc δ_σ ^ 2 * (lam ^ 2 * δ_σb ^ 2)
            = δ_σ ^ 2 * ((μ * X.det) ^ 2 * δ_σb ^ 2) := by rw [hlam]
          _ = μ ^ 2 * (δ_σ * δ_σb * X.det) ^ 2 := by ring
          _ = μ ^ 2 * (8 * (C.det * D.det)) ^ 2 := by rw [hX_cd]
          _ = μ ^ 2 * (δ_σb * ω ^ 6 * δ_σ) * (8 * (C.det * D.det)) ^ 2 := by
                rw [show δ_σb * ω ^ 6 * δ_σ = δ_σ * δ_σb * ω ^ 6 by ring, hω6, mul_one]
          _ = (μ ^ 2 * δ_σb) * δ_σ * ω ^ 6 * (8 * (C.det * D.det)) ^ 2 := by ring
          _ = (δ_σ * (8 * (C.det * D.det)) * ω ^ 6) * δ_σ * ω ^ 6 * (8 * (C.det * D.det)) ^ 2 := by
                rw [hμ2_cd]
          _ = δ_σ ^ 2 * (ω ^ 12 * (8 * C.det * D.det) ^ 3) := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hσ) hmul_σ
    refine ⟨hmain_id, ?_⟩
    rw [hmain_id]
    have hω12 : ω ^ 12 = (2 : ℂ) ^ 12 * (Real.pi : ℂ) ^ 12 := by
      dsimp only [ω]
      rw [mul_pow, mul_pow]
      have hI12 : Complex.I ^ 12 = 1 := by
        calc Complex.I ^ 12 = (Complex.I ^ 2) ^ 6 := by ring
          _ = (-1 : ℂ) ^ 6 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      rw [hI12, mul_one]
    rw [hω12]; ring
