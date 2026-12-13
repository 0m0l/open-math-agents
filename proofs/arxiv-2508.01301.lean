import OMAStatements.S_arxiv_2508_01301
import Mathlib

open OMA.S_arxiv_2508_01301

lemma OMA.P2508.sign (n : ℕ) : (-1 : ℂ) ^ (n * (n + 1) / 2) * Complex.I ^ n =
    (-1 : ℂ) ^ (n * (n - 1) / 2) * Complex.I ^ (-(n : ℤ)) := by
  have hdiv : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
    rcases n with _ | k
    · rfl
    · have : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
  have hsq : Complex.I ^ n * Complex.I ^ n = (-1 : ℂ) ^ n := by
    rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq]
  have hinv : Complex.I ^ (-(n : ℤ)) = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [zpow_neg, zpow_natCast]
    apply inv_eq_of_mul_eq_one_right
    calc Complex.I ^ n * ((-1 : ℂ) ^ n * Complex.I ^ n)
        = (-1 : ℂ) ^ n * (Complex.I ^ n * Complex.I ^ n) := by ring
      _ = 1 := by rw [hsq, ← mul_pow]; norm_num
  rw [hdiv, hinv, pow_add]
  ring

lemma OMA.P2508.pairs {r : ℕ} (f : Fin r → ℤ) :
    2 * (∑ i, ∑ k, if i < k then f i * f k else 0) = (∑ i, f i) ^ 2 - ∑ i, f i ^ 2 := by
  have h1 : (∑ i, f i) ^ 2 = ∑ i, ∑ k, f i * f k := by
    rw [sq, Finset.sum_mul_sum]
  have hsplit : ∀ i k : Fin r, f i * f k =
      (if i < k then f i * f k else 0) + (if k < i then f k * f i else 0) +
        (if i = k then f i ^ 2 else 0) := by
    intro i k
    rcases lt_trichotomy i k with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne]; ring
    · subst h; rw [if_neg (lt_irrefl _), if_pos rfl]; ring
    · rw [if_neg (not_lt.mpr h.le), if_pos h, if_neg h.ne']; ring
  have hsym : (∑ i : Fin r, ∑ k : Fin r, if k < i then f k * f i else 0) =
      ∑ i : Fin r, ∑ k : Fin r, if i < k then f i * f k else 0 := Finset.sum_comm
  have hdiag : (∑ i : Fin r, ∑ k : Fin r, if i = k then f i ^ 2 else (0 : ℤ)) = ∑ i, f i ^ 2 := by
    simp
  rw [h1, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hsplit i k]
  simp only [Finset.sum_add_distrib]
  rw [hsym, hdiag]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_01301.main := by
  refine ⟨OMA.P2508.sign, ?_⟩
  intro r s m n hN
  have hm := OMA.P2508.pairs (fun i => (m i : ℤ))
  have hn := OMA.P2508.pairs (fun j => (n j : ℤ))
  have hN' : (∑ i, (m i : ℤ)) = ∑ j, (n j : ℤ) := by exact_mod_cast hN
  have hprod : (∑ i, ∑ j, (m i : ℤ) * n j) = (∑ i, (m i : ℤ)) * ∑ j, (n j : ℤ) :=
    (Finset.sum_mul_sum _ _ _ _).symm
  unfold phi
  rw [hprod, mul_sub, mul_sub, hm, hn, ← hN']
  ring
