import OMAStatements.S_mo_15118
import Mathlib

open OMA.S_mo_15118

private lemma symEuler_eq_asc (e : ℚ) (n : ℕ) :
    (n.factorial : ℚ) * symEuler e n = ∏ k ∈ Finset.range n, (e + k) := by
  induction n with
  | zero => simp [symEuler]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih]
    simp only [symEuler]
    have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]; push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_15118.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Nakajima exponential multiplicativity (Künneth law)
    intro a₁ a₂ a₃ b₁ b₂ b₃
    unfold nak2 nak3
    exact ⟨by ring, by ring⟩
  · -- 2. Non-linearity of [Σ] ↦ [Σ^[2]] and smooth conic vs 2 lines witness
    intro a₁ a₂
    have hdiff : nak2 (2 * a₁) (2 * a₂) - 2 * nak2 a₁ a₂ = a₁ ^ 2 := by
      unfold nak2; ring
    refine ⟨fun hne heq ↦ hne (by nlinarith), hdiff, ?_, ?_, ?_⟩
    · simp only [symEuler]; norm_num
    · simp only [symEuler]; norm_num
    · simp only [symEuler]; norm_num
  · -- 3. Recurrence and Chu-Vandermonde / Künneth convolution for symEuler
    intro e₁ e₂ n
    have hrec : ∀ (e : ℚ) (m : ℕ), ((m : ℚ) + 1) * symEuler e (m + 1) = (e + m) * symEuler e m := by
      intro e m; simp only [symEuler]
      have hne : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    refine ⟨hrec e₁ n, ?_⟩
    -- Prove Chu-Vandermonde by induction on n using the exact recurrence!
    induction n with
    | zero => simp [symEuler]
    | succ n ih =>
      have hmul : ((n : ℚ) + 1) * ∑ k ∈ Finset.range (n + 2), symEuler e₁ k * symEuler e₂ (n + 1 - k) =
          (e₁ + e₂ + n) * ∑ k ∈ Finset.range (n + 1), symEuler e₁ k * symEuler e₂ (n - k) := by
        have hsplit_idx : ∀ k ∈ Finset.range (n + 2),
            ((n : ℚ) + 1) * (symEuler e₁ k * symEuler e₂ (n + 1 - k)) =
            ((k : ℚ) * symEuler e₁ k) * symEuler e₂ (n + 1 - k) +
            symEuler e₁ k * (((n + 1 - k : ℕ) : ℚ) * symEuler e₂ (n + 1 - k)) := by
          intro k hk
          have hkle : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsum : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 := by
            exact_mod_cast (by omega : k + (n + 1 - k) = n + 1)
          linear_combination -(symEuler e₁ k * symEuler e₂ (n + 1 - k)) * hsum
        rw [Finset.mul_sum, Finset.sum_congr rfl hsplit_idx, Finset.sum_add_distrib]
        have hA : ∑ k ∈ Finset.range (n + 2), ((k : ℚ) * symEuler e₁ k) * symEuler e₂ (n + 1 - k) =
            ∑ k ∈ Finset.range (n + 1), ((e₁ + k) * symEuler e₁ k) * symEuler e₂ (n - k) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h := hrec e₁ k
          rw [show n + 1 - (k + 1) = n - k by omega]
          push_cast at h ⊢
          rw [h]
        have hB : ∑ k ∈ Finset.range (n + 2), symEuler e₁ k * (((n + 1 - k : ℕ) : ℚ) * symEuler e₂ (n + 1 - k)) =
            ∑ k ∈ Finset.range (n + 1), symEuler e₁ k * ((e₂ + ((n - k : ℕ) : ℚ)) * symEuler e₂ (n - k)) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub]
          have h := hrec e₂ (n - k)
          push_cast at h ⊢
          rw [h]
        rw [hA, hB, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hkn : (k : ℚ) + ((n - k : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast (by omega : k + (n - k) = n)
        linear_combination (symEuler e₁ k * symEuler e₂ (n - k)) * hkn
      rw [ih, ← hrec (e₁ + e₂) n] at hmul
      exact mul_left_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) hmul
  · -- 4. Göttsche generating function mod q^4 and e = 1, 24 values
    intro e P1 P2 P3
    have hP1 : P1 = Polynomial.C 1 + Polynomial.C e * Polynomial.X +
        Polynomial.C (e * (e + 1) / 2) * Polynomial.X ^ 2 +
        Polynomial.C (e * (e + 1) * (e + 2) / 6) * Polynomial.X ^ 3 := by
      simp only [P1, Finset.sum_range_succ, Finset.sum_range_zero, symEuler]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, mul_one, zero_add]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hdvd : (Polynomial.X : Polynomial ℚ) ^ 4 ∣ P1 * P2 * P3 - gottsche3 e := by
      rw [hP1, Polynomial.X_pow_dvd_iff]
      intro k hk
      have hexp :
          (Polynomial.C 1 + Polynomial.C e * Polynomial.X +
            Polynomial.C (e * (e + 1) / 2) * Polynomial.X ^ 2 +
            Polynomial.C (e * (e + 1) * (e + 2) / 6) * Polynomial.X ^ 3) * P2 * P3 =
          Polynomial.C 1 + Polynomial.C e * Polynomial.X +
            Polynomial.C (e * (e + 1) / 2) * Polynomial.X ^ 2 +
            Polynomial.C (e * (e + 1) * (e + 2) / 6) * Polynomial.X ^ 3 +
            Polynomial.C e * Polynomial.X ^ 2 + Polynomial.C (e * e) * Polynomial.X ^ 3 +
            Polynomial.C (e * (e * (e + 1) / 2)) * Polynomial.X ^ 4 +
            Polynomial.C (e * (e * (e + 1) * (e + 2) / 6)) * Polynomial.X ^ 5 +
            Polynomial.C e * Polynomial.X ^ 3 + Polynomial.C (e * e) * Polynomial.X ^ 4 +
            Polynomial.C (e * (e * (e + 1) / 2)) * Polynomial.X ^ 5 +
            Polynomial.C (e * (e * (e + 1) * (e + 2) / 6)) * Polynomial.X ^ 6 +
            Polynomial.C (e * e) * Polynomial.X ^ 5 + Polynomial.C (e * e * e) * Polynomial.X ^ 6 +
            Polynomial.C (e * e * (e * (e + 1) / 2)) * Polynomial.X ^ 7 +
            Polynomial.C (e * e * (e * (e + 1) * (e + 2) / 6)) * Polynomial.X ^ 8 := by
        dsimp only [P2, P3]
        set c1 := Polynomial.C e
        set c2 := Polynomial.C (e * (e + 1) / 2)
        set c3 := Polynomial.C (e * (e + 1) * (e + 2) / 6)
        have h1 : Polynomial.C (1 : ℚ) = 1 := map_one _
        have hee : Polynomial.C (e * e) = c1 * c1 := map_mul _ _ _
        have he2 : Polynomial.C (e * (e * (e + 1) / 2)) = c1 * c2 := map_mul _ _ _
        have he3 : Polynomial.C (e * (e * (e + 1) * (e + 2) / 6)) = c1 * c3 := map_mul _ _ _
        have heee : Polynomial.C (e * e * e) = c1 * c1 * c1 := by rw [map_mul, hee]
        have hee2 : Polynomial.C (e * e * (e * (e + 1) / 2)) = c1 * c1 * c2 := by rw [map_mul, hee]
        have hee3 : Polynomial.C (e * e * (e * (e + 1) * (e + 2) / 6)) = c1 * c1 * c3 := by rw [map_mul, hee]
        rw [h1, hee, he2, he3, heee, hee2, hee3]
        ring
      rw [hexp]
      dsimp only [gottsche3]
      interval_cases k
      all_goals
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
          Polynomial.coeff_C, Polynomial.coeff_X_pow, Polynomial.coeff_X,
          Polynomial.coeff_one]
        norm_num
        try ring
    refine ⟨hdvd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [gottsche3, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    all_goals try norm_num
