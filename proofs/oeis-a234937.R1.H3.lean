import OMAReductions.R_oeis_a234937_R1

open Polynomial in
lemma a234937_fac (k : ℕ) : ((1 - X ^ k : ℤ[X]) ^ 24) = expand ℤ k ((1 - X) ^ 24) := by
  rw [map_pow, map_sub, map_one, expand_X]

open Polynomial in
lemma a234937_Q (n : ℕ) : ((1 - X : ℤ[X]) ^ 24).coeff n = (-1) ^ (24 - n) * (Nat.choose 24 n : ℤ) := by
  have h : ((1 - X : ℤ[X]) ^ 24) = (X + C (-1)) ^ 24 := by
    first
    | rw [C_neg, C_1, ← sub_eq_add_neg, ← neg_sub, Even.neg_pow ⟨12, rfl⟩]
    | (rw [show C (-1 : ℤ) = -1 by simp]; ring)
  rw [h, coeff_X_add_C_pow]

open Polynomial in
lemma a234937_Q0 : ((1 - X : ℤ[X]) ^ 24).coeff 0 = 1 := by
  rw [a234937_Q]; first | norm_num | decide

open Polynomial in
lemma a234937_Q1 : ((1 - X : ℤ[X]) ^ 24).coeff 1 = -24 := by
  rw [a234937_Q]; first | norm_num | decide

open Polynomial in
lemma a234937_Q2 : ((1 - X : ℤ[X]) ^ 24).coeff 2 = 276 := by
  rw [a234937_Q]; first | norm_num [Nat.choose_two_right] | decide

open Polynomial in
lemma a234937_B0 : ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 0 = 1 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_pos (by norm_num),
    show (0:ℕ) / 2 = 0 by norm_num, a234937_Q0]

open Polynomial in
lemma a234937_B1 : ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 1 = 0 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_neg (by norm_num)]

open Polynomial in
lemma a234937_B2 : ((1 - X ^ 2 : ℤ[X]) ^ 24).coeff 2 = -24 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_pos (by norm_num),
    show (2:ℕ) / 2 = 1 by norm_num, a234937_Q1]

open Polynomial in
lemma a234937_C0 : ((1 - X ^ 3 : ℤ[X]) ^ 24).coeff 0 = 1 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_pos (by norm_num),
    show (0:ℕ) / 3 = 0 by norm_num, a234937_Q0]

open Polynomial in
lemma a234937_C1 : ((1 - X ^ 3 : ℤ[X]) ^ 24).coeff 1 = 0 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_neg (by norm_num)]

open Polynomial in
lemma a234937_C2 : ((1 - X ^ 3 : ℤ[X]) ^ 24).coeff 2 = 0 := by
  rw [a234937_fac, coeff_expand (by norm_num), if_neg (by norm_num)]

open Polynomial in
lemma a234937_H3 : OMA.R_oeis_a234937_R1.H3 := by
  unfold OMA.R_oeis_a234937_R1.H3
  have hP : ∀ m, (∏ k ∈ Finset.Icc 1 m, (1 - X ^ k : ℤ[X]) ^ 24)
      = ∏ k ∈ Finset.Icc 1 m, expand ℤ k ((1 - X) ^ 24) :=
    fun m => Finset.prod_congr rfl (fun k _ => a234937_fac k)
  refine ⟨?_, ?_, ?_⟩
  · rw [OMA.S_oeis_a234937.tau, hP,
      show Finset.Icc 1 1 = ({1} : Finset ℕ) by first | decide | rfl | (ext x; simp; omega),
      Finset.prod_singleton]
    simp [coeff_expand, a234937_Q0]
  · rw [OMA.S_oeis_a234937.tau,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by first | decide | rfl | (ext x; simp; omega),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, a234937_Q0, a234937_Q1,
      a234937_Q2, a234937_B0, a234937_B1, a234937_B2]
    all_goals norm_num
  · rw [OMA.S_oeis_a234937.tau,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by first | decide | rfl | (ext x; simp; omega),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, a234937_Q0, a234937_Q1,
      a234937_Q2, a234937_B0, a234937_B1, a234937_B2, a234937_C0, a234937_C1, a234937_C2]
    all_goals norm_num

theorem OMA.solution : OMA.R_oeis_a234937_R1.H3 := by
  exact a234937_H3
