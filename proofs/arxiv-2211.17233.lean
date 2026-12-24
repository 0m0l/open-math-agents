import OMAStatements.S_arxiv_2211_17233
import Mathlib

namespace OMA_H_S
open Matrix

lemma key {n : Type*} [Fintype n] [DecidableEq n] (A B C D A' B' C' D' M X : Matrix n n ℂ)
    (h : fromBlocks A B C D = fromBlocks 1 M 0 1 * fromBlocks A' B' C' D')
    (h1 : C' = X * A') (h2 : D' = -(X * B')) :
    (fromBlocks A B C D).det = (fromBlocks A' B' C' D').det ∧ C = C' ∧ D = D' ∧
    (fromBlocks A B C D).det = (-2) ^ Fintype.card n * X.det * A'.det * B'.det ∧
    C.det = X.det * A'.det ∧ D.det = (-1) ^ Fintype.card n * X.det * B'.det := by
  have hd : (fromBlocks A B C D).det = (fromBlocks A' B' C' D').det := by
    rw [h, det_mul, det_fromBlocks_zero₂₁]; simp
  have h' := h
  rw [fromBlocks_multiply] at h'
  have hC : C = C' := by
    have := congrArg toBlocks₂₁ h'; simpa using this
  have hD : D = D' := by
    have := congrArg toBlocks₂₂ h'; simpa using this
  have e : fromBlocks A' B' C' D' =
      fromBlocks 1 0 X 1 * fromBlocks A' B' 0 ((-2 : ℂ) • (X * B')) := by
    rw [fromBlocks_multiply, h1, h2]
    congr 1
    · simp
    · simp
    · simp
    · simp only [Matrix.one_mul]
      module
  refine ⟨hd, hC, hD, ?_, ?_, ?_⟩
  · rw [hd, e, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul, det_mul]
    simp; ring
  · rw [hC, h1, det_mul]
  · rw [hD, h2, det_neg, det_mul]; ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_17233.main := by
  refine ⟨?_, ?_⟩
  · intro A B C D A' B' C' D' M a b c d S P P' h h1 h2
    obtain ⟨hd, hC, hD, hP, hc, hdd⟩ := OMA_H_S.key A B C D A' B' C' D' M S h h1 h2
    have hS : S.det = a * d - b * c := by
      change (Matrix.of ![![a, c], ![b, d]]).det = _
      rw [Matrix.det_fin_two]; simp; ring
    have hl : (OMA.S_arxiv_2211_17233.sym2Mat a b c d).det = (a * d - b * c) ^ 3 := by
      unfold OMA.S_arxiv_2211_17233.sym2Mat
      change (Matrix.of ![![a ^ 2, 2 * a * b, b ^ 2], ![a * c, a * d + b * c, b * d], ![c ^ 2, 2 * c * d, d ^ 2]]).det = _
      rw [Matrix.det_fin_three]; simp; ring
    have hP4 : P.det = 4 * S.det * A'.det * B'.det := by
      simp only [P]; rw [hP]; simp; norm_num
    have h4 : 4 * (C.det * D.det) = P.det * S.det := by
      rw [hP4, hc, hdd]; simp; ring
    have h5 : (OMA.S_arxiv_2211_17233.sym2Mat a b c d).det * P.det ^ 3 = 64 * (C.det * D.det) ^ 3 := by
      rw [hl, ← hS]
      linear_combination (-((P.det * S.det) ^ 2 + (P.det * S.det) * (4 * (C.det * D.det)) + (4 * (C.det * D.det)) ^ 2)) * h4
    refine ⟨hd, hC, hD, hP4, h4, hl, h5, fun h0 => ?_⟩
    rw [eq_div_iff (pow_ne_zero 3 h0)]; exact h5
  · intro A B C D A' B' C' D' M Y μ X e X3 P P' lam h h1 h2
    obtain ⟨hd, hC, hD, hP, hc, hdd⟩ := OMA_H_S.key A B C D A' B' C' D' M X3 h h1 h2
    have hX : X.det = μ * Y.det := by
      simp [X, Matrix.det_fromBlocks_zero₂₁]; ring
    have hX3 : X3.det = X.det := by
      simp only [X3, Matrix.det_reindex_self]
    have hlam : lam = μ * X.det := by
      rw [hX]; simp only [lam]; ring
    have hP8 : P.det = -8 * X3.det * A'.det * B'.det := by
      simp only [P]; rw [hP]; simp; norm_num
    have h8 : 8 * (C.det * D.det) = P.det * X3.det := by
      rw [hP8, hc, hdd]; simp; ring
    refine ⟨hX, hX3, hlam, hC, hD, hP8, h8, ?_⟩
    intro s t hs ht hμ e1 e2 e3
    have h8' : 8 * C.det * D.det = P.det * X3.det := by rw [← h8]; ring
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk : (2 * (Real.pi : ℂ) * Complex.I) ^ 6 * (s * t) = 1 := by
      rw [e3, _root_.zpow_neg]
      have : ((2 * (Real.pi : ℂ) * Complex.I) ^ (6 : ℤ)) = (2 * (Real.pi : ℂ) * Complex.I) ^ 6 := by
        norm_cast
      rw [this]
      field_simp
    have hY : X3.det = μ * Y.det := by rw [hX3, hX]
    have ht' : μ * t = s * Y.det := by
      rw [e2]; field_simp
    have main : lam ^ 2 * t ^ 2 = (2 * (Real.pi : ℂ) * Complex.I) ^ 12 * (8 * C.det * D.det) ^ 3 := by
      have hl2 : lam = μ * X3.det := by rw [hX3]; exact hlam
      rw [h8', e1, hl2]
      have : (2 * (Real.pi : ℂ) * Complex.I) ^ 12 * (s * t * X3.det) ^ 3
          = ((2 * (Real.pi : ℂ) * Complex.I) ^ 6 * (s * t)) ^ 2 * (s * t) * X3.det ^ 3 := by ring
      rw [this, hk, hY]
      linear_combination (μ ^ 3 * Y.det ^ 2 * t) * ht'
    refine ⟨main, ?_⟩
    rw [main]
    have hI : Complex.I ^ 12 = 1 := by
      rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, Complex.I_pow_four, one_pow]
    rw [mul_pow, mul_pow, hI]; ring
