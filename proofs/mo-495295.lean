import OMAStatements.S_mo_495295
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_495295 Polynomial

noncomputable def cnt (r : Multiset ℝ) : ℤ :=
  ((r.filter (fun x => 0 < x)).card : ℤ) - ((r.filter (fun x => x < 0)).card : ℤ)

lemma cnt_add (r t : Multiset ℝ) : cnt (r + t) = cnt r + cnt t := by
  simp only [cnt, Multiset.filter_add, Multiset.card_add]
  push_cast
  ring

lemma cnt_neg (r : Multiset ℝ) : cnt (r.map fun x => -x) = - cnt r := by
  simp only [cnt, Multiset.filter_map, Multiset.card_map, Function.comp_def, Left.neg_pos_iff,
    Left.neg_neg_iff]
  ring

lemma cnt_singleton_pos (a : ℝ) (h : 0 < a) : cnt {a} = 1 := by
  simp [cnt, Multiset.filter_singleton, h, not_lt.mpr h.le]

lemma cnt_singleton_neg (a : ℝ) (h : a < 0) : cnt {a} = -1 := by
  simp [cnt, Multiset.filter_singleton, h, not_lt.mpr h.le]

lemma matSig_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) : matSig Q hQ = cnt Q.charpoly.roots := by
  rw [hQ.roots_charpoly_eq_eigenvalues]
  simp only [cnt, Multiset.filter_map, Multiset.card_map]
  rfl

lemma charpoly_neg' {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) :
    (-Q).charpoly = C ((-1) ^ Fintype.card ι) * Q.charpoly.comp (-X) := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, eval_mul, eval_C, eval_comp, Matrix.eval_charpoly, ← Matrix.det_neg]
  congr 1
  ext i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.neg_apply,
    eval_neg, eval_X]
  split_ifs <;> ring

lemma sgn0_neg (x : ℝ) : sgn0 (-x) = - sgn0 x := by
  unfold sgn0
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

lemma sgn0_mul (c x : ℝ) (hc : 0 < c) : sgn0 (c * x) = sgn0 x := by
  unfold sgn0
  simp [hc, mul_neg_iff, not_lt.mpr hc.le]

lemma etaFin_neg {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) : etaFin (-lam) s = -etaFin lam s := by
  simp [etaFin, sgn0_neg]

lemma eta0_neg {n : ℕ} (lam : Fin n → ℝ) : eta0 (-lam) = -eta0 lam := by
  simp [eta0, sgn0_neg]

lemma circle_neg (α s : ℝ) : etaCircle (1 - α) s = -etaCircle α s := by
  unfold etaCircle
  rw [← tsum_neg, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  have h : (((Equiv.subLeft (-1 : ℤ)) n : ℤ) : ℝ) + (1 - α) = -((n : ℝ) + α) := by
    simp only [Equiv.subLeft_apply]
    push_cast
    ring
  rw [h, sgn0_neg, abs_neg, neg_mul]

lemma circle_summable (α s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℤ => sgn0 ((n : ℝ) + α) * |(n : ℝ) + α| ^ (-s)) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_int_add_rpow α s).mpr hs) fun n => ?_
  have h1 : |sgn0 ((n : ℝ) + α)| ≤ 1 := by
    unfold sgn0
    split_ifs <;> simp
  have h2 : 0 ≤ |(n : ℝ) + α| ^ (-s) := Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2, one_div, ← Real.rpow_neg (abs_nonneg _)]
  exact mul_le_of_le_one_left h2 h1

end OMA_Helpers

open OMA.S_mo_495295 OMA_Helpers Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_495295.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z p1 p2 p3 c2 c4 c6
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [L2, c4, p1, p2]
      ring
    · simp only [L3, c6, p1, p2, p3]
      ring
    · norm_num [L1]
    · norm_num [L1]
    · norm_num [L1]
  · intro sig p1 p1' eta eta' h h'
    simp only [L1] at h h'
    exact ⟨by linarith, fun _ => by linarith⟩
  · intro n m Q hQ Q₁ hQ₁ Q₂ hQ₂ hB
    constructor
    · rw [matSig_eq, matSig_eq, charpoly_neg', roots_C_mul _ (by simp), roots_comp_neg_X, cnt_neg]
    · rw [matSig_eq, matSig_eq, matSig_eq, Matrix.charpoly_fromBlocks_zero₁₂, roots_mul, cnt_add]
      exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero
  · intro H hH P hP N hN h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · have h : H.charpoly = (X - C 1) * (X - C (-1)) := by
        rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h1]
        simp
        ring
      rw [matSig_eq, h, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
        roots_X_sub_C, roots_X_sub_C, cnt_add, cnt_singleton_pos _ one_pos,
        cnt_singleton_neg _ (by norm_num)]
      norm_num
    · have h : P.charpoly = X - C 1 := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply, h2]
        simp
      rw [matSig_eq, h, roots_X_sub_C, cnt_singleton_pos _ one_pos]
    · have h : N.charpoly = X - C (-1) := by
        rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply, h3]
        simp
      rw [matSig_eq, h, roots_X_sub_C, cnt_singleton_neg _ (by norm_num)]
  · intro n m lam lam₁ lam₂ s c
    refine ⟨etaFin_neg _ _, eta0_neg _, ?_, ?_, ?_, ?_⟩
    · simp [etaFin, Fin.sum_univ_add]
    · simp [eta0, Fin.sum_univ_add]
    · intro hc
      constructor
      · simp only [etaFin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sgn0_mul _ _ hc, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
        ring
      · simp only [eta0, sgn0_mul _ _ hc]
    · rintro ⟨e, he⟩
      have h1 : etaFin (-lam) s = etaFin lam s := by
        unfold etaFin
        rw [← Equiv.sum_comp e (fun k => sgn0 (lam k) * |lam k| ^ (-s))]
        simp [he]
      have h2 : eta0 (-lam) = eta0 lam := by
        unfold eta0
        rw [← Equiv.sum_comp e (fun k => sgn0 (lam k))]
        simp [he]
      rw [etaFin_neg] at h1
      rw [eta0_neg] at h2
      exact ⟨by linarith, by linarith⟩
  · intro n μ ε hε
    have h : sgn0 ε = 1 := by simp [sgn0, hε]
    simp only [eta0, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sgn0_neg, h]
    ring
  · intro α s _ _ hs
    refine ⟨circle_summable α s hs, circle_neg α s, ?_⟩
    have h := circle_neg (1 / 2) s
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    linarith
