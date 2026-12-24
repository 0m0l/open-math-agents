import OMAStatements.S_arxiv_2509_24357
import Mathlib

open OMA.S_arxiv_2509_24357
open Polynomial

private lemma chernCoeff_zero (N : ℕ) (k : ℤ) : chernCoeff N k 0 = 1 := by
  simp [chernCoeff]

private lemma chernCoeff_succ (N : ℕ) (k : ℤ) (j : ℕ) :
    chernCoeff N k (j + 1) + k * chernCoeff N k j = (Nat.choose N (j + 1) : ℤ) := by
  unfold chernCoeff
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Finset.mul_sum]
  have hsum :
      (∑ i ∈ Finset.range (j + 1), (-k) ^ (i + 1) * (Nat.choose N (j + 1 - (i + 1)) : ℤ)) +
      (∑ i ∈ Finset.range (j + 1), k * ((-k) ^ i * (Nat.choose N (j - i) : ℤ))) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  linarith

private lemma X_pow_dvd_iff_coeff (d : ℕ) (Q : Polynomial ℤ) :
    X ^ (d + 1) ∣ Q ↔ ∀ j ≤ d, Q.coeff j = 0 := by
  constructor
  · rintro ⟨R, rfl⟩ j hj
    rw [coeff_X_pow_mul']
    exact if_neg (by omega)
  · intro h
    rw [X_pow_dvd_iff]
    intro j hj
    exact h j (by omega)

private lemma coeff_chernPoly (N : ℕ) (k : ℤ) (d j : ℕ) :
    (chernPoly N k d).coeff j = if j ≤ d then chernCoeff N k j else 0 := by
  unfold chernPoly
  rw [finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (d + 1),
      (C (chernCoeff N k m) * X ^ m).coeff j = if m = j then chernCoeff N k j else 0 := by
    intro m _
    rw [coeff_C_mul_X_pow]
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, Ne.symm hmj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma chernPoly_dvd (N : ℕ) (k : ℤ) (d : ℕ) :
    X ^ (d + 1) ∣ ((1 + C k * X) * chernPoly N k d - (1 + X) ^ N) := by
  rw [X_pow_dvd_iff_coeff]
  intro j hj
  rw [coeff_sub, add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul,
    Polynomial.coeff_one_add_X_pow, coeff_chernPoly, if_pos hj]
  cases j with
  | zero =>
    simp [chernCoeff_zero]
  | succ m =>
    rw [coeff_X_mul, coeff_chernPoly, if_pos (by omega : m ≤ d), chernCoeff_succ, sub_self]

private lemma chernPoly_unique (N : ℕ) (k : ℤ) (d : ℕ) (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ d)
    (hdvd : X ^ (d + 1) ∣ ((1 + C k * X) * P - (1 + X) ^ N)) :
    P = chernPoly N k d := by
  have hdvd_diff : X ^ (d + 1) ∣ ((1 + C k * X) * (P - chernPoly N k d)) := by
    have hsub := dvd_sub hdvd (chernPoly_dvd N k d)
    have heq : ((1 + C k * X) * P - (1 + X) ^ N) -
        ((1 + C k * X) * chernPoly N k d - (1 + X) ^ N) =
        (1 + C k * X) * (P - chernPoly N k d) := by ring
    rwa [heq] at hsub
  have hzero : ∀ j ≤ d, (P - chernPoly N k d).coeff j = 0 := by
    have hcoeff := (X_pow_dvd_iff_coeff d _).mp hdvd_diff
    intro j hj
    induction j with
    | zero =>
      have h0 := hcoeff 0 (Nat.zero_le d)
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero] at h0
      exact h0
    | succ m ih =>
      have hm := hcoeff (m + 1) hj
      rw [add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul,
        ih (by omega), mul_zero, add_zero] at hm
      exact hm
  have hdeg_c : (chernPoly N k d).natDegree ≤ d := by
    unfold chernPoly
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun j hj => ?_⟩
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.mp hj; omega)
  ext j
  by_cases hj : j ≤ d
  · have := hzero j hj; rwa [coeff_sub, sub_eq_zero] at this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),
      coeff_eq_zero_of_natDegree_lt (by omega : (chernPoly N k d).natDegree < j)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_24357.main := by
  refine ⟨chernPoly_dvd, chernPoly_unique, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨by simp [chernCoeff], ?_, ?_, ?_, ?_, ?_⟩
    · simp [chernCoeff, Finset.sum_range_succ]; ring
    · simp [chernCoeff, Finset.sum_range_succ, Nat.choose]; ring
    · simp [chernCoeff, Finset.sum_range_succ, Nat.choose]; ring
    · simp [chernCoeff, Finset.sum_range_succ, Nat.choose]; ring
    · have hc3 : chernCoeff 6 k 3 = -k ^ 3 + 6 * k ^ 2 - 15 * k + 20 := by
        simp [chernCoeff, Finset.sum_range_succ, Nat.choose]; ring
      rw [hc3]; push_cast; ring
  · intro k d a b c hd
    refine ⟨?_, ?_, ?_⟩
    · intro hk heq; nlinarith
    · intro hk; subst hk; simp only [sub_self, mul_zero]; omega
    · intro hk; subst hk; simp only [sub_self, mul_zero, zero_add]; omega
  · intro k
    refine ⟨by unfold deg1Coeff; ring, ?_⟩
    unfold deg1Coeff
    have hpos : 0 < k ^ 2 - 5 * k + 9 := by nlinarith [sq_nonneg (k - 5 / 2)]
    linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold deg1Coeff; norm_num)
