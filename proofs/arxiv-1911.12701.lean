import OMAStatements.S_arxiv_1911_12701
import Mathlib

namespace OMA_H_S
open Polynomial

noncomputable def S (n : ℕ) (a : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i

lemma co (n : ℕ) (a : ℕ → ℚ) (j : ℕ) : (S n a).coeff j = if j ≤ n then a j else 0 := by
  simp only [S, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff]

lemma deg (n : ℕ) (a : ℕ → ℚ) : (S n a).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma top (n : ℕ) (a b : ℕ → ℚ) : (S n a * S n b).coeff (n + n) = a n * b n := by
  rw [coeff_mul_add_eq_of_natDegree_le (deg n a) (deg n b), co, co]
  simp

lemma nxt (k : ℕ) (a b : ℕ → ℚ) :
    (S (k+1) a * S (k+1) b).coeff (k + 1 + k) = a (k+1) * b k + a k * b (k+1) := by
  rw [coeff_mul, Finset.sum_eq_add (a := (k+1, k)) (b := (k, k+1))]
  · simp [co]
  · simp
  · rintro ⟨i, j⟩ h ⟨h1, h2⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h
    rw [co, co]
    split_ifs with hi hj
    · exfalso
      rcases Nat.lt_or_ge i (k+1) with h3 | h3
      · apply h2
        rw [Prod.mk.injEq]; omega
      · apply h1
        rw [Prod.mk.injEq]; omega
    · simp
    · simp
    · simp
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (show k+1+k = k+1+k from rfl)) h
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) h

end OMA_H_S

open OMA.S_arxiv_1911_12701 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12701.main := by
  have h3 : ∀ (n m : ℕ) (Ln Hbm KXbHbm1 Htbm1 HtmKb : ℚ),
      Ln ≠ 0 →
      W0 n m (Ln * Hbm) (Ln * KXbHbm1) (Ln * Htbm1) (Ln * HtmKb) =
        ((n + m).choose n : ℚ) * Ln * dfFiber m Hbm KXbHbm1 Htbm1 HtmKb := by
    intro n m Ln H K T U hL
    unfold W0 dfFiber
    rw [mul_div_mul_left _ _ hL]
    ring
  refine ⟨?_, ?_, h3, ?_, ?_⟩
  · intro n m LH _ _
    have h : (a0Poly n m LH).natDegree ≤ n := OMA_H_S.deg n (fun i => ((n+m).choose i : ℚ) * LH i)
    refine ⟨h, fun hn => le_antisymm h (le_natDegree_of_ne_zero ?_)⟩
    change (OMA_H_S.S n (fun i => ((n+m).choose i : ℚ) * LH i)).coeff n ≠ 0
    rw [OMA_H_S.co, if_pos le_rfl]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne') hn
  · intro n m LH KXH KHt HtK hn hm hL P
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : k + 1 + m - 1 = k + m := by omega
    have e2 : k + 1 + m + 1 = k + m + 2 := by omega
    have e3 : k + 1 + m = k + m + 1 := by omega
    have e4 : 2 * (k+1) = (k+1) + (k+1) := by omega
    have e5 : 2 * (k+1) - 1 = k + 1 + k := by omega
    have e6 : k + 1 - 1 = k := by omega
    have q1 := Nat.choose_mul_succ_eq (k+m) (k+1)
    have q2 := Nat.add_one_mul_choose_eq (k+m) k
    have q3 := Nat.choose_mul_succ_eq (k+m+1) (k+1)
    have q4 := Nat.choose_mul_succ_eq (k+m+1) k
    have q5 := Nat.choose_succ_right_eq (k+m+1) k
    rw [show k+m+1-(k+1) = m by omega] at q1
    rw [show k+m+1+1-(k+1) = m+1 by omega, show k+m+1+1 = k+m+2 by omega] at q3
    rw [show k+m+1+1-k = m+2 by omega, show k+m+1+1 = k+m+2 by omega] at q4
    rw [show k+m+1-k = m+1 by omega] at q5
    replace q1 := congrArg (Nat.cast : ℕ → ℚ) q1
    replace q2 := congrArg (Nat.cast : ℕ → ℚ) q2
    replace q3 := congrArg (Nat.cast : ℕ → ℚ) q3
    replace q4 := congrArg (Nat.cast : ℕ → ℚ) q4
    replace q5 := congrArg (Nat.cast : ℕ → ℚ) q5
    push_cast at q1 q2 q3 q4 q5
    have p1 : (k:ℚ) + 1 ≠ 0 := by positivity
    have p2 : (m:ℚ) + 1 ≠ 0 := by positivity
    have p3 : (m:ℚ) + 2 ≠ 0 := by positivity
    have p4 : (k:ℚ) + m + 1 ≠ 0 := by positivity
    have p5 : (k:ℚ) + 1 + m ≠ 0 := by positivity
    have p6 : (k:ℚ) + 1 + m + 1 ≠ 0 := by positivity
    have r5 : (((k+m+1).choose (k+1) : ℕ) : ℚ) = ((k+m+1).choose k : ℚ) * (m+1) / (k+1) := by
      rw [eq_div_iff p1]; exact q5
    have r1 : (((k+m).choose (k+1) : ℕ) : ℚ) = ((k+m+1).choose (k+1) : ℚ) * m / (k+m+1) := by
      rw [eq_div_iff p4]; exact q1
    have r2 : (((k+m).choose k : ℕ) : ℚ) = ((k+m+1).choose (k+1) : ℚ) * (k+1) / (k+m+1) := by
      rw [eq_div_iff p4, mul_comm]; exact q2
    have r3 : (((k+m+2).choose (k+1) : ℕ) : ℚ) = ((k+m+1).choose (k+1) : ℚ) * (k+m+2) / (m+1) := by
      rw [eq_div_iff p2]; exact q3.symm
    have r4 : (((k+m+2).choose k : ℕ) : ℚ) = ((k+m+1).choose k : ℚ) * (k+m+2) / (m+2) := by
      rw [eq_div_iff p3]; exact q4.symm
    have hP : P = C ((((k+1 : ℕ) : ℚ) + (m : ℚ)) / (((k+1 : ℕ) : ℚ) + (m : ℚ) + 1)) *
          (OMA_H_S.S (k+1) (fun i => ((k+m).choose i : ℚ) * KXH i) *
          OMA_H_S.S (k+1) (fun i => ((k+m+2).choose i : ℚ) * KHt i)) +
        OMA_H_S.S (k+1) (fun i => ((k+m+1).choose i : ℚ) * HtK i) *
          OMA_H_S.S (k+1) (fun i => ((k+m+1).choose i : ℚ) * LH i) -
        (C (W0 (k+1) m (LH (k+1)) (KXH (k+1)) (KHt (k+1)) (HtK (k+1))) * X ^ (k+1) +
          C (W1 (k+1) m (LH (k+1)) (LH k) (KXH (k+1)) (KXH k)
          (KHt (k+1)) (KHt k) (HtK k)) * X ^ k) *
          OMA_H_S.S (k+1) (fun i => ((k+m+1).choose i : ℚ) * LH i) := by
      show dfNumPoly (k+1) m LH KXH KHt HtK - _ = _
      unfold dfNumPoly a0Poly OMA_H_S.S
      simp only [e1, e2, e3, e6, mul_assoc]
      try rfl
    have x1 : ∀ (c : ℚ) (e d : ℕ) (f : Polynomial ℚ),
        (C c * X ^ e * f).coeff d = c * if e ≤ d then f.coeff (d - e) else 0 := by
      intro c e d f
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    rw [hP, e5, e4]
    constructor
    · rw [coeff_sub, coeff_add, coeff_C_mul, OMA_H_S.top, OMA_H_S.top, add_mul, coeff_add,
        x1, x1, if_pos (by omega), if_pos (by omega),
        show k+1+(k+1)-(k+1) = k+1 by omega, show k+1+(k+1)-k = k+2 by omega,
        OMA_H_S.co, OMA_H_S.co, if_pos le_rfl, if_neg (by omega)]
      unfold W0
      rw [e3, r1, r3]
      push_cast
      field_simp
      ring
    · rw [coeff_sub, coeff_add, coeff_C_mul, OMA_H_S.nxt, OMA_H_S.nxt, add_mul, coeff_add,
        x1, x1, if_pos (by omega), if_pos (by omega),
        show k+1+k-(k+1) = k by omega, show k+1+k-k = k+1 by omega,
        OMA_H_S.co, OMA_H_S.co, if_pos (by omega), if_pos le_rfl]
      unfold W0 W1
      rw [e3, e6, r1, r2, r3, r4, r5]
      push_cast
      field_simp
      ring
  · intro n m Ln H K T U hL hd
    rw [h3 _ _ _ _ _ _ _ hL.ne']
    have : (0:ℚ) < ((n+m).choose n : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    positivity
  · intro n m Ln H T U hL hH
    rw [h3 _ _ _ _ _ _ _ hL]
    unfold dfFiber
    rw [div_self hH, one_mul]
