import OMAStatements.S_mo_421828
import Mathlib

namespace OMA_H_S
open OMA.S_mo_421828

lemma sq1 (m : ℕ) : reflMat m * reflMat m = 1 := by
  unfold reflMat
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

lemma detR (m : ℕ) : (reflMat m).det = -1 := by
  unfold reflMat
  rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp

lemma mv (m : ℕ) (v : Fin (m+1) → ℝ) (i) :
    Matrix.mulVec (reflMat m) v i = (if i.val < m then 1 else -1) * v i := by
  unfold reflMat
  rw [Matrix.mulVec_diagonal]

lemma last_eq (m : ℕ) (i : Fin (m+1)) (h : ¬ i.val < m) : i = ⟨m, Nat.lt_succ_self m⟩ := by
  apply Fin.ext
  have := i.isLt
  simp only
  omega

lemma Qv (m : ℕ) (v : Fin (m+1) → ℝ) : euclidQ m v = ∑ i, v i * v i := by
  simp [euclidQ, QuadraticMap.weightedSumSquares_apply]

lemma Qe (m : ℕ) : euclidQ m (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) = 1 := by
  rw [Qv, Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma pol (m : ℕ) (v : Fin (m+1) → ℝ) :
    QuadraticMap.polar (euclidQ m) (Pi.single ⟨m, Nat.lt_succ_self m⟩ 1) v = 2 * v ⟨m, Nat.lt_succ_self m⟩ := by
  unfold QuadraticMap.polar
  rw [Qv, Qv, Qv, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
  · simp; ring
  · intro b _ hb
    simp [hb]
  · simp

lemma refl_eq (m : ℕ) (v : Fin (m+1) → ℝ) :
    Matrix.mulVec (reflMat m) v = v - (2 * v ⟨m, Nat.lt_succ_self m⟩) • Pi.single ⟨m, Nat.lt_succ_self m⟩ 1 := by
  funext i
  rw [mv]
  by_cases h : i.val < m
  · have : i ≠ ⟨m, Nat.lt_succ_self m⟩ := by
      intro e; rw [e] at h; exact lt_irrefl m h
    simp [h, this]
  · rw [last_eq m i h]
    simp
    ring

end OMA_H_S

open OMA_H_S OMA.S_mo_421828 in
theorem OMA.solution : type_of% @OMA.S_mo_421828.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m v A
    refine ⟨sq1 m, ?_, detR m, ?_, ?_, ?_⟩
    · simp [reflMat]
    · intro hv
      funext i
      rw [mv]
      by_cases h : i.val < m
      · simp [h]
      · rw [last_eq m i h, hv]; simp
    · rw [refl_eq]
      simp [two_smul]
    · intro hA
      have ht : Matrix.transpose (reflMat m) = reflMat m := by simp [reflMat]
      constructor
      · simp only [Matrix.transpose_mul, ht, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (reflMat m) (reflMat m), sq1, Matrix.one_mul,
          ← Matrix.mul_assoc A.transpose, hA, Matrix.one_mul, sq1]
      · rw [Matrix.det_mul, Matrix.det_mul, detR]; ring
  · intro h _ he
    have h1 : deriv (fun t => h (-t)) 0 = -deriv h 0 := by
      rw [deriv_comp_neg]; simp
    have h2 : (fun t => h (-t)) = h := funext he
    rw [h2] at h1
    linarith
  · intro m v u w e ι
    have hee : ι e * ι e = 1 := by
      simp only [ι, e]
      rw [CliffordAlgebra.ι_sq_scalar, Qe, map_one]
    have anti : ∀ x, ι e * ι x = algebraMap ℝ _ (2 * x ⟨m, Nat.lt_succ_self m⟩) - ι x * ι e := by
      intro x
      apply eq_sub_of_add_eq
      simp only [ι, e]
      rw [CliffordAlgebra.ι_mul_ι_add_swap, pol]
    refine ⟨hee, ?_, ?_⟩
    · rw [refl_eq]
      change _ = ι (v - (2 * v ⟨m, Nat.lt_succ_self m⟩) • e)
      rw [map_sub, map_smul, anti, sub_mul, mul_assoc, hee, mul_one, neg_sub, Algebra.smul_def]
    · intro hu hw
      have a1 : ι e * ι u = -(ι u * ι e) := by rw [anti, hu]; simp
      have a2 : ι e * ι w = -(ι w * ι e) := by rw [anti, hw]; simp
      rw [← mul_assoc, a1, neg_mul, mul_assoc, a2, mul_neg, neg_neg, mul_assoc]
  · intro I ω
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨fun a b => c (foldIdx a) (foldIdx b), fun a b d => hc _ _ _⟩
    · rintro ⟨cd, hc⟩
      exact ⟨fun i j => cd (Sum.inl i) (Sum.inl j), fun i j k => hc (Sum.inl i) (Sum.inl j) (Sum.inl k)⟩
