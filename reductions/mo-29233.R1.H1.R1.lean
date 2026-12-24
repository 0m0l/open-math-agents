import OMAReductions.R_mo_29233_R1

/-!
Reduces the finite range `1 ≤ n ≤ 7000` of the First Borwein Conjecture (`mo-29233.R1.H1`)
via polynomial reciprocity and low-degree stabilization (`k ≤ 1500` stabilizes at `n = 500`) to:
- `H1`: finite SWAR verification for `1 ≤ n ≤ 100` (all `k ≤ 3 n^2`) and `1 ≤ n ≤ 500` (`k ≤ 3004`);
- `H2`: analytic positivity of the interior `3 m + 1` coefficients for `101 ≤ n ≤ 7000`.
-/

namespace OMA.R_mo_29233_R1_H1_R1

def H1 : Prop :=
  (∀ n k : ℕ, 1 ≤ n → n ≤ 100 → k ≤ 3 * n ^ 2 → ¬3 ∣ k →
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k ≤ 0) ∧
  (∀ n k : ℕ, 1 ≤ n → n ≤ 500 → k ≤ 3004 → ¬3 ∣ k →
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k ≤ 0)

def H2 : Prop :=
  ∀ n m : ℕ, 101 ≤ n → n ≤ 7000 →
    (n ≤ 500 → 1001 ≤ m ∧ m + 1002 ≤ n ^ 2) →
    (501 ≤ n → 500 ≤ m ∧ m + 501 ≤ n ^ 2) →
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff (3 * m + 1) ≤ 0

section Helpers

private lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (d k : ℕ) :
    (P * (1 - Polynomial.X ^ d)).coeff k =
      if k < d then P.coeff k else P.coeff k - P.coeff (k - d) := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

private lemma borwein_coeff_eq_zero_of_gt (n k : ℕ) (hk : 3 * n ^ 2 < k) :
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k = 0 := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Polynomial.coeff_one]
    have : k ≠ 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, coeff_mul_one_sub_X_pow]
    have hstep1 : ∀ m, 3 * n ^ 2 + (3 * n + 1) < m →
        ((∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))) *
          (1 - Polynomial.X ^ (3 * n + 1))).coeff m = 0 := by
      intro m hm
      rw [coeff_mul_one_sub_X_pow]
      split_ifs with hlt
      · exact ih m (by omega)
      · rw [ih m (by omega), ih (m - (3 * n + 1)) (by omega)]; simp
    split_ifs with hlt
    · exact hstep1 k (by nlinarith)
    · have hk1 : 3 * n ^ 2 + (3 * n + 1) < k := by nlinarith
      have hk2 : 3 * n ^ 2 + (3 * n + 1) < k - (3 * n + 2) := by
        have : 3 * (n + 1) ^ 2 = 3 * n ^ 2 + (3 * n + 1) + (3 * n + 2) := by ring
        omega
      rw [hstep1 k hk1, hstep1 (k - (3 * n + 2)) hk2]; simp

private lemma borwein_reciprocal (n k : ℕ) (hk : k ≤ 3 * n ^ 2) :
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff (3 * n ^ 2 - k) =
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    have hstep' : ∀ (P : Polynomial ℤ) (N d : ℕ),
        (∀ m, N < m → P.coeff m = 0) →
        (∀ m ≤ N, P.coeff (N - m) = P.coeff m) →
        ∀ m ≤ N + d, (P * (1 - Polynomial.X ^ d)).coeff (N + d - m) = -((P * (1 - Polynomial.X ^ d)).coeff m) := by
      intro P N d hdeg hrec m hm
      rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
      have hT1 : P.coeff (N + d - m) = if m < d then 0 else P.coeff (m - d) := by
        split_ifs with hlt
        · exact hdeg _ (by omega)
        · have heq : N + d - m = N - (m - d) := by omega
          rw [heq, hrec _ (by omega)]
      have hT2 : (if N + d - m < d then (0 : ℤ) else P.coeff (N + d - m - d)) = P.coeff m := by
        split_ifs with hlt
        · exact (hdeg _ (by omega)).symm
        · have heq : N + d - m - d = N - m := by omega
          rw [heq, hrec _ (by omega)]
      have hLHS : (if N + d - m < d then P.coeff (N + d - m) else P.coeff (N + d - m) - P.coeff (N + d - m - d)) =
          P.coeff (N + d - m) - (if N + d - m < d then 0 else P.coeff (N + d - m - d)) := by split_ifs <;> ring
      have hRHS : (if m < d then P.coeff m else P.coeff m - P.coeff (m - d)) =
          P.coeff m - (if m < d then 0 else P.coeff (m - d)) := by split_ifs <;> ring
      rw [hLHS, hRHS, hT1, hT2]; ring
    have hdeg0 := borwein_coeff_eq_zero_of_gt n
    have hdeg1 : ∀ m, 3 * n ^ 2 + (3 * n + 1) < m →
        ((∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))) *
          (1 - Polynomial.X ^ (3 * n + 1))).coeff m = 0 := by
      intro m hm
      rw [coeff_mul_one_sub_X_pow]
      split_ifs with hlt
      · exact hdeg0 m (by omega)
      · rw [hdeg0 m (by omega), hdeg0 (m - (3 * n + 1)) (by omega)]; simp
    have hrec1 := hstep' _ (3 * n ^ 2) (3 * n + 1) hdeg0 ih
    have hstep_neg : ∀ (P : Polynomial ℤ) (N d : ℕ),
        (∀ m, N < m → P.coeff m = 0) →
        (∀ m ≤ N, P.coeff (N - m) = -(P.coeff m)) →
        ∀ m ≤ N + d, (P * (1 - Polynomial.X ^ d)).coeff (N + d - m) = (P * (1 - Polynomial.X ^ d)).coeff m := by
      intro P N d hdeg hrec m hm
      rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
      have hT1 : P.coeff (N + d - m) = if m < d then 0 else -(P.coeff (m - d)) := by
        split_ifs with hlt
        · exact hdeg _ (by omega)
        · have heq : N + d - m = N - (m - d) := by omega
          rw [heq, hrec _ (by omega)]
      have hT2 : (if N + d - m < d then (0 : ℤ) else P.coeff (N + d - m - d)) = -(P.coeff m) := by
        split_ifs with hlt
        · rw [hdeg _ (by omega)]; simp
        · have heq : N + d - m - d = N - m := by omega
          rw [heq, hrec _ (by omega)]
      have hLHS : (if N + d - m < d then P.coeff (N + d - m) else P.coeff (N + d - m) - P.coeff (N + d - m - d)) =
          P.coeff (N + d - m) - (if N + d - m < d then 0 else P.coeff (N + d - m - d)) := by split_ifs <;> ring
      have hRHS : (if m < d then P.coeff m else P.coeff m - P.coeff (m - d)) =
          P.coeff m - (if m < d then 0 else P.coeff (m - d)) := by split_ifs <;> ring
      rw [hLHS, hRHS, hT1, hT2]; split_ifs <;> ring
    rw [Finset.prod_range_succ, ← mul_assoc]
    have hN : 3 * (n + 1) ^ 2 = (3 * n ^ 2 + (3 * n + 1)) + (3 * n + 2) := by ring
    rw [hN]
    exact hstep_neg _ (3 * n ^ 2 + (3 * n + 1)) (3 * n + 2) hdeg1 hrec1 k (by omega)

private lemma borwein_trunc_500 {n k : ℕ} (hn : 500 ≤ n) (hk : k ≤ 1500) :
    (∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k =
    (∏ j ∈ Finset.range 500, (1 - (Polynomial.X : Polynomial ℤ) ^ (3 * j + 1)) * (1 - Polynomial.X ^ (3 * j + 2))).coeff k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 500 + (d + 1) = (500 + d) + 1 by omega, Finset.prod_range_succ, ← mul_assoc,
        coeff_mul_one_sub_X_pow, if_pos (by omega), coeff_mul_one_sub_X_pow, if_pos (by omega)]
    exact ih (by omega)

end Helpers

theorem main : H1 → H2 → OMA.R_mo_29233_R1.H1 := by
  intro h1 h2 n k hn1 hn2 hk h3
  by_cases hn100 : n ≤ 100
  · exact h1.1 n k hn1 hn100 hk h3
  · by_cases hn500 : n ≤ 500
    · by_cases hk1 : k ≤ 3004
      · exact h1.2 n k hn1 hn500 hk1 h3
      · by_cases hk2 : 3 * n ^ 2 - k ≤ 3004
        · rw [← borwein_reciprocal n k hk]
          have h3' : ¬3 ∣ (3 * n ^ 2 - k) := by
            intro hdvd; apply h3
            have h3n : 3 ∣ 3 * n ^ 2 := dvd_mul_right 3 _
            have hsub := Nat.dvd_sub h3n hdvd
            rwa [show 3 * n ^ 2 - (3 * n ^ 2 - k) = k by omega] at hsub
          exact h1.2 n (3 * n ^ 2 - k) hn1 hn500 hk2 h3'
        · have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hmod with hm1 | hm2
          · have hk_eq : k = 3 * (k / 3) + 1 := by omega
            rw [hk_eq]
            exact h2 n (k / 3) (by omega) hn2 (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
          · rw [← borwein_reciprocal n k hk]
            have hk'_eq : 3 * n ^ 2 - k = 3 * ((3 * n ^ 2 - k) / 3) + 1 := by omega
            rw [hk'_eq]
            exact h2 n ((3 * n ^ 2 - k) / 3) (by omega) hn2 (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
    · by_cases hk1 : k ≤ 1500
      · rw [borwein_trunc_500 (by omega) hk1]
        exact h1.2 500 k (by omega) (by omega) (by omega) h3
      · by_cases hk2 : 3 * n ^ 2 - k ≤ 1500
        · rw [← borwein_reciprocal n k hk, borwein_trunc_500 (by omega) hk2]
          have h3' : ¬3 ∣ (3 * n ^ 2 - k) := by
            intro hdvd; apply h3
            have h3n : 3 ∣ 3 * n ^ 2 := dvd_mul_right 3 _
            have hsub := Nat.dvd_sub h3n hdvd
            rwa [show 3 * n ^ 2 - (3 * n ^ 2 - k) = k by omega] at hsub
          exact h1.2 500 (3 * n ^ 2 - k) (by omega) (by omega) (by omega) h3'
        · have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hmod with hm1 | hm2
          · have hk_eq : k = 3 * (k / 3) + 1 := by omega
            rw [hk_eq]
            exact h2 n (k / 3) (by omega) hn2 (fun h => by omega) (fun _ => ⟨by omega, by omega⟩)
          · rw [← borwein_reciprocal n k hk]
            have hk'_eq : 3 * n ^ 2 - k = 3 * ((3 * n ^ 2 - k) / 3) + 1 := by omega
            rw [hk'_eq]
            exact h2 n ((3 * n ^ 2 - k) / 3) (by omega) hn2 (fun h => by omega) (fun _ => ⟨by omega, by omega⟩)

end OMA.R_mo_29233_R1_H1_R1
