import OMAStatements.S_arxiv_2008_10661
import Mathlib

open PowerSeries

lemma OMA.P2008.a1 (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℚ) ^ (n + 1 + 1) / (n : ℚ) * ((n + 1).choose (1 - 1) : ℚ) * (n.choose 1 : ℚ)
      = (-1) ^ n := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, mul_one]
  field_simp
  ring

lemma OMA.P2008.a2 (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℚ) ^ (n + 2 + 1) / (n : ℚ) * ((n + 2).choose (2 - 1) : ℚ) * (n.choose 2 : ℚ)
      = (-1) ^ (n + 1) * (((n : ℚ) - 1) * ((n : ℚ) + 2)) / 2 := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [show 2 - 1 = 1 from rfl, Nat.choose_one_right, Nat.cast_choose_two]
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_10661.main := by
  intro a
  have h1 : ∀ n : ℕ, 1 ≤ n → a n 1 = (-1) ^ n := OMA.P2008.a1
  have h2 : ∀ n : ℕ, 1 ≤ n → a n 2 = (-1) ^ (n + 1) * (((n : ℚ) - 1) * ((n : ℚ) + 2)) / 2 :=
    OMA.P2008.a2
  have h10 : a 0 1 = 0 := by simp [a]
  have h20 : a 0 2 = 0 := by simp [a]
  refine ⟨h1, h2, ?_, ?_⟩
  · have e : ∀ f : PowerSeries ℚ, (1 + X) * f = f + X ^ 1 * f := fun f => by ring
    rw [e, show (-X : PowerSeries ℚ) = -(X ^ 1) by ring]
    ext n
    simp only [map_add, map_neg, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases n with _ | _ | n
    · simp [h10]
    · simp [h1 1 le_rfl, h10]
    · simp only [show n + 1 + 1 ≠ 1 by omega, show 1 ≤ n + 1 + 1 by omega, if_false, if_true,
        neg_zero, show n + 1 + 1 - 1 = n + 1 by omega]
      rw [h1 _ (by omega), h1 _ (by omega)]
      ring
  · have e : ∀ f : PowerSeries ℚ, (1 + X) ^ 3 * f =
        f + C (3 : ℚ) * (X ^ 1 * f) + C (3 : ℚ) * (X ^ 2 * f) + X ^ 3 * f := fun f => by
      simp only [map_ofNat]; ring
    have e2 : -((X : PowerSeries ℚ) ^ 2 * (2 + X)) = -(C (2 : ℚ) * X ^ 2 + X ^ 3) := by
      simp only [map_ofNat]; ring
    rw [e, e2]
    ext n
    simp only [map_add, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk]
    rcases n with _ | _ | _ | _ | n
    · simp [h20]
    · simp [h20, h2 1 le_rfl]
    · simp [h20, h2 1 le_rfl, h2 2 (by norm_num)]
      norm_num
    · simp [h20, h2 1 le_rfl, h2 2 (by norm_num), h2 3 (by norm_num)]
      norm_num
    · simp only [show n + 1 + 1 + 1 + 1 ≠ 2 by omega, show n + 1 + 1 + 1 + 1 ≠ 3 by omega,
        if_false, mul_zero, add_zero, neg_zero]
      simp only [show 1 ≤ n + 1 + 1 + 1 + 1 by omega, show 2 ≤ n + 1 + 1 + 1 + 1 by omega,
        show 3 ≤ n + 1 + 1 + 1 + 1 by omega, if_true]
      simp only [show n + 1 + 1 + 1 + 1 - 1 = n + 3 by omega,
        show n + 1 + 1 + 1 + 1 - 2 = n + 2 by omega, show n + 1 + 1 + 1 + 1 - 3 = n + 1 by omega]
      rw [h2 _ (by omega), h2 _ (by omega), h2 _ (by omega), h2 _ (by omega)]
      push_cast
      ring
