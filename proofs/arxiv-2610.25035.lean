import OMAStatements.S_arxiv_2610_25035
import Mathlib

open Matrix

namespace OMA.P2610_25035

theorem dot_U {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (hU : Uᵀ * U = 1) (x y : Fin n → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU, vecMul_one]

theorem key {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ∀ x y : Fin n → ℝ, (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ k, hA.eigenvalues k * x k * y k := by
  set U : Matrix (Fin n) (Fin n) ℝ := ↑hA.eigenvectorUnitary with hUdef
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hst] at hU hU'
  have hAeq : A = U * diagonal hA.eigenvalues * Uᵀ := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, ← hUdef, hst]
    congr 2
  refine ⟨U, hU, hU', fun x y => ?_⟩
  have h1 : A *ᵥ (U *ᵥ y) = U *ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
    conv_lhs => rw [hAeq]
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [h1, dot_U U hU, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal]
  ring

theorem lagrange {n : ℕ} (l a b : Fin n → ℝ) :
    2 * ((∑ k, l k * a k * a k) * (∑ k, l k * b k * b k) - (∑ k, l k * a k * b k) ^ 2) =
      ∑ k, ∑ m, l k * l m * (a k * b m - a m * b k) ^ 2 := by
  have e : ∀ k m, l k * l m * (a k * b m - a m * b k) ^ 2 =
      (l k * a k * a k) * (l m * b m * b m) + (l m * a m * a m) * (l k * b k * b k)
        - 2 * ((l k * a k * b k) * (l m * a m * b m)) := by
    intro k m; ring
  have s1 : ∑ k, ∑ m, (l k * a k * a k) * (l m * b m * b m) =
      (∑ k, l k * a k * a k) * (∑ k, l k * b k * b k) := by rw [Finset.sum_mul_sum]
  have s2 : ∑ k, ∑ m, (l m * a m * a m) * (l k * b k * b k) =
      (∑ k, l k * a k * a k) * (∑ k, l k * b k * b k) := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have s3 : ∑ k, ∑ m, 2 * ((l k * a k * b k) * (l m * a m * b m)) =
      2 * (∑ k, l k * a k * b k) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun m _ => e k m))]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [s1, s2, s3]
  ring

end OMA.P2610_25035

open Matrix OMA.P2610_25035 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  obtain ⟨U, hU, hU', hk⟩ := key A hA
  have hsplit : ∀ u : Fin n → ℝ, u = U *ᵥ (Uᵀ *ᵥ u) := by
    intro u; rw [mulVec_mulVec, hU', one_mulVec]
  constructor
  · intro h
    have hpair : ∀ i j : Fin n, i ≠ j → ¬ (0 < hA.eigenvalues i * hA.eigenvalues j) := by
      intro i j hij hpos
      have := h (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1)
        (by rw [dot_U U hU]; simp) (by rw [dot_U U hU]; simp)
        (by rw [dot_U U hU]; simp [hij])
      rw [hk, hk, hk] at this
      simp [Pi.single_apply, Ne.symm hij] at this
      linarith
    constructor
    · rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      simp at hi hj
      exact hpair i j hij (mul_pos hi hj)
    · rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      simp at hi hj
      exact hpair i j hij (mul_pos_of_neg_of_neg hi hj)
  · rintro ⟨hp, hn⟩ u v _ _ _
    rw [hsplit u, hsplit v, hk, hk, hk]
    set a := Uᵀ *ᵥ u
    set b := Uᵀ *ᵥ v
    have hl := lagrange hA.eigenvalues a b
    have hle : ∑ k, ∑ m, hA.eigenvalues k * hA.eigenvalues m * (a k * b m - a m * b k) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun m _ => ?_
      by_cases hkm : k = m
      · subst hkm; simp
      · have hlm : hA.eigenvalues k * hA.eigenvalues m ≤ 0 := by
          by_contra hc
          push Not at hc
          rcases lt_or_gt_of_ne (show hA.eigenvalues k ≠ 0 from fun h0 => by simp [h0] at hc) with hk0 | hk0
          · have hm0 : hA.eigenvalues m < 0 := by
              by_contra hm; push Not at hm; nlinarith
            exact hkm (Finset.card_le_one.mp hn k (by simp [hk0]) m (by simp [hm0]))
          · have hm0 : 0 < hA.eigenvalues m := by
              by_contra hm; push Not at hm; nlinarith
            exact hkm (Finset.card_le_one.mp hp k (by simp [hk0]) m (by simp [hm0]))
        exact mul_nonpos_of_nonpos_of_nonneg hlm (sq_nonneg _)
    linarith
