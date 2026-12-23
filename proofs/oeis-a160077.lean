import OMAStatements.S_oeis_a160077
import Mathlib

open OMA.S_oeis_a160077 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160077.main := by
  have hrec (n : ℕ) : hermiteAt (19 / 26) (n + 2) = 2 * (19 / 26) * hermiteAt (19 / 26) (n + 1)
      - 2 * ((n : ℚ) + 1) * hermiteAt (19 / 26) n := rfl
  have P (n : ℕ) :
      (∃ z : ℤ, (13 : ℚ) ^ n * hermiteAt (19 / 26) n = z ∧ z % 13 ≠ 0) ∧
      ∃ z : ℤ, (13 : ℚ) ^ (n + 1) * hermiteAt (19 / 26) (n + 1) = z ∧ z % 13 ≠ 0 := by
    induction n with
    | zero => exact ⟨⟨1, by norm_num [hermiteAt], by decide⟩, 19, by norm_num [hermiteAt], by decide⟩
    | succ k ih =>
      obtain ⟨⟨z0, h0, -⟩, z1, h1, m1⟩ := ih
      refine ⟨⟨z1, h1, m1⟩, 19 * z1 - 338 * ((k + 1) * z0), ?_, by omega⟩
      rw [hrec]
      push_cast
      linear_combination 19 * h1 - 338 * ((k : ℚ) + 1) * h0
  have key (n : ℕ) : (13 : ℚ) ^ n * hermiteAt (19 / 26) n = a n := by
    obtain ⟨⟨z, hz, hm⟩, -⟩ := P n
    have : a n = z := by
      rw [a, show hermiteAt (19 / 26) n = z / ((13 ^ n : ℤ) : ℚ) by
        rw [eq_div_iff (by positivity)]; push_cast; linear_combination hz]
      refine Rat.num_div_eq_of_coprime (by positivity) ?_
      rw [Int.natAbs_pow]
      exact .pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2
        fun hd => hm (Int.emod_eq_zero_of_dvd (Int.ofNat_dvd_left.2 hd))))
    rw [this, hz]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have := key (k + 2)
  rw [hrec, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega] at *
  have h : ((a (k + 2) - 19 * a (k + 1) + 338 * (((k + 2 : ℕ) : ℤ) - 1) * a k : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination -this + 19 * key (k + 1) - 338 * ((k : ℚ) + 1) * key k
  exact_mod_cast h
