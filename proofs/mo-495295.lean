import OMAStatements.S_mo_495295
import Mathlib

namespace OMA_H_S
open OMA.S_mo_495295 Matrix Polynomial

noncomputable def sg (s : Multiset ℝ) : ℤ :=
  (s.countP (fun x => 0 < x) : ℤ) - s.countP (fun x => x < 0)

lemma msig {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian) :
    matSig Q hQ = sg Q.charpoly.roots := by
  unfold matSig sg
  rw [hQ.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.countP_map]
  rfl

lemma sg_add (a b : Multiset ℝ) : sg (a + b) = sg a + sg b := by
  simp only [sg, Multiset.countP_add]; push_cast; ring

lemma sg_neg (a : Multiset ℝ) : sg (a.map (fun x => -x)) = -sg a := by
  have h1 : (a.map (fun x => -x)).countP (fun x => 0 < x) = a.countP (fun x => x < 0) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    simp only [neg_pos]
  have h2 : (a.map (fun x => -x)).countP (fun x => x < 0) = a.countP (fun x => 0 < x) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    simp only [neg_lt_zero]
  unfold sg
  rw [h1, h2]
  ring

lemma neg_roots {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian) :
    (-Q).charpoly.roots = Q.charpoly.roots.map (fun x => -x) := by
  have key : (-Q).charpoly = ∏ i, (X - C (-hQ.eigenvalues i)) := by
    apply Polynomial.funext
    intro t
    have h1 : scalar (Fin n) t - -Q = -(scalar (Fin n) (-t) - Q) := by
      rw [map_neg]; abel
    rw [eval_charpoly, h1, det_neg, ← eval_charpoly, hQ.charpoly_eq]
    simp only [eval_prod, eval_sub, eval_X, eval_C, Fintype.card_fin]
    have : (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) := by simp
    rw [this, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp
    ring
  rw [key, roots_prod_X_sub_C' , hQ.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl
where
  roots_prod_X_sub_C' : (∏ i, (X - C (-hQ.eigenvalues i))).roots
      = Finset.univ.val.map (fun i => -hQ.eigenvalues i) := by
    rw [Finset.prod_eq_multiset_prod,
      ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun i => -hQ.eigenvalues i)),
      Multiset.map_map]
    rfl

lemma sgneg (x : ℝ) : sgn0 (-x) = -sgn0 x := by
  unfold sgn0
  rcases lt_trichotomy x 0 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h]
  · simp [h, not_lt.2 h.le]

lemma sgmul (c x : ℝ) (hc : 0 < c) : sgn0 (c * x) = sgn0 x := by
  unfold sgn0
  simp only [mul_pos_iff_of_pos_left hc, mul_neg_iff, hc, true_and, not_lt.2 hc.le, false_and, or_false]

end OMA_H_S

open OMA.S_mo_495295 OMA_H_S Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_495295.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    simp only [L1, L2, L3]
    refine ⟨trivial, by ring, by ring, by norm_num, by norm_num, by norm_num⟩
  · intro sig p1 p1' e e' h h'
    unfold L1 at h h'
    refine ⟨by linarith, fun h0 => by linarith⟩
  · intro n m Q hQ Q1 h1 Q2 h2 hB
    simp only [msig]
    refine ⟨?_, ?_⟩
    · rw [neg_roots Q hQ, sg_neg]
    · rw [charpoly_fromBlocks_zero₁₂, roots_mul, sg_add]
      exact mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  · intro H hH P hP N hN eH eP eN
    simp only [msig]
    have c1 : H.charpoly = (X - C 1) * (X - C (-1)) := by
      have t : H.trace = 0 := by rw [Matrix.trace_fin_two, eH]; simp
      have d : H.det = -1 := by rw [Matrix.det_fin_two, eH]; simp
      rw [charpoly_fin_two, t, d]
      simp
      ring
    have c2 : P.charpoly = X - C 1 := by
      rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq, eP]; simp
    have c3 : N.charpoly = X - C (-1) := by
      rw [Matrix.charpoly, det_fin_one, charmatrix_apply_eq, eN]; simp
    rw [c1, c2, c3, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [sg, Multiset.countP_add, ← Multiset.cons_zero, Multiset.countP_cons]
  · intro n m lam l1 l2 s c
    have a : etaFin (-lam) s = -etaFin lam s := by
      simp [etaFin, sgneg]
    have b : eta0 (-lam) = -eta0 lam := by
      simp [eta0, sgneg]
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · simp [etaFin, Fin.sum_univ_add]
    · simp [eta0, Fin.sum_univ_add]
    · intro hc
      refine ⟨?_, ?_⟩
      · unfold etaFin
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [sgmul c _ hc, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
        ring
      · simp [eta0, sgmul c _ hc]
    · rintro ⟨e, he⟩
      have h : (fun k => lam (e k)) = -lam := funext he
      have x : etaFin (fun k => lam (e k)) s = etaFin lam s :=
        Equiv.sum_comp e (fun k => sgn0 (lam k) * |lam k| ^ (-s))
      have y : eta0 (fun k => lam (e k)) = eta0 lam := Equiv.sum_comp e (fun k => sgn0 (lam k))
      rw [h, a] at x
      rw [h, b] at y
      exact ⟨by linarith, by linarith⟩
  · intro n μ ε hε
    simp [eta0, Fin.sum_univ_succ, sgneg]
    simp [sgn0, hε]
    ring
  · intro α s h0 h1 hs
    have summ : ∀ β : ℝ, Summable (fun n : ℤ => sgn0 ((n : ℝ) + β) * |(n : ℝ) + β| ^ (-s)) := by
      intro β
      apply Summable.of_norm_bounded ((Real.summable_one_div_int_add_rpow β s).2 hs)
      intro n
      rw [norm_mul, Real.rpow_neg (abs_nonneg _), one_div]
      have : ‖sgn0 ((n : ℝ) + β)‖ ≤ 1 := by
        unfold sgn0; split_ifs <;> simp
      have h2 : 0 ≤ (|(n : ℝ) + β| ^ s)⁻¹ := by positivity
      rw [Real.norm_of_nonneg h2]
      exact mul_le_of_le_one_left h2 this
    have sym : ∀ β : ℝ, etaCircle (1 - β) s = -etaCircle β s := by
      intro β
      unfold etaCircle
      rw [← tsum_neg, ← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
      apply tsum_congr
      intro n
      have : (((Equiv.subLeft (-1 : ℤ)) n : ℤ) : ℝ) + (1 - β) = -((n : ℝ) + β) := by
        simp; ring
      rw [this, sgneg, abs_neg, neg_mul]
    refine ⟨summ α, sym α, ?_⟩
    have := sym (1/2)
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at this
    linarith
