import OMAStatements.S_mo_304151
import Mathlib

private lemma choose_two_eq (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.choose_smul_choose r (show 1 ≤ 2 by decide)
  have h1 : Nat.choose 2 1 = 2 := by decide
  have h2 : 2 - 1 = 1 := by decide
  rw [h1, h2, Ring.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h
  simp only [Nat.cast_ofNat, Nat.cast_one] at h
  linarith

private lemma firstSum_one (n : ℕ) :
    OMA.S_mo_304151.firstSum n 1 = 4 * (n : ℝ) - 1 / 2 := by
  unfold OMA.S_mo_304151.firstSum
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Ring.choose_zero_right, Ring.choose_one_right,
    Nat.cast_zero, Nat.cast_one]
  ring

private lemma firstSum_two (n : ℕ) :
    OMA.S_mo_304151.firstSum n 2 = 8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 7 / 4 := by
  unfold OMA.S_mo_304151.firstSum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h21 : 2 - 1 = 1 := by decide
  simp only [Nat.sub_zero, Nat.sub_self, h21, Ring.choose_zero_right, Ring.choose_one_right,
    choose_two_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) := by
  rintro ⟨⟨a, ha⟩, _⟩
  obtain ⟨N, hN⟩ := ha (1 / 16) (by norm_num)
  set n : ℕ := max N 2
  have hnN : N ≤ n := le_max_left N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hn1 : 1 ≤ n := by omega
  have h1 := (hN n hnN 1 hn1).2
  rw [firstSum_one, Ring.choose_one_right] at h1
  simp only [Nat.cast_one, mul_one] at h1
  have h2 := (hN n hnN 2 hn2).1
  rw [firstSum_two, choose_two_eq] at h2
  simp only [Nat.cast_ofNat] at h2
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set c : ℝ := a + 1 / 16 with hc_def
  have hc : c ≤ 5 / 8 := by linarith
  have hprod : 0 ≤ (6 - 8 * c) * ((n : ℝ) - 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : 0 ≤ (c - 1 / 2) ^ 2 := sq_nonneg (c - 1 / 2)
  have hid :
      (4 * (n : ℝ) - c * 2) * (4 * (n : ℝ) - c * 2 - 1) / 2 -
        (8 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 7 / 4) =
      (6 - 8 * c) * ((n : ℝ) - 2) + 2 * (c - 1 / 2) ^ 2 + (39 / 4 - 13 * c) := by
    ring
  linarith
