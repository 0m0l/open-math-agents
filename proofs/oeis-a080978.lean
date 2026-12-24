import OMAStatements.S_oeis_a080978
import Mathlib

namespace OMA.S_oeis_a080978

lemma den_formula (i : ℕ) : a131136 (i + 1) = 2 ^ (1 + (Nat.digits 2 i).sum) := by
  unfold a131136
  rw [if_neg (by omega)]
  simp only [Nat.add_sub_cancel]
  obtain ⟨e, m, hm, hfac⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero i) 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv : padicValNat 2 (i.factorial) = e := by
    rw [hfac, padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have hL := sub_one_mul_padicValNat_factorial (p := 2) i
  rw [hv] at hL
  have hs := Nat.digit_sum_le 2 i
  set s := (Nat.digits 2 i).sum
  have he : e + s = i := by norm_num at hL; omega
  have hN : ¬ 2 ∣ m * (2 ^ (i + 1) - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h1 | h1
    · exact hm h1
    · have := Nat.one_le_two_pow (n := i)
      rw [pow_succ] at h1
      omega
  have hcop : Nat.Coprime (m * (2 ^ (i + 1) - 1)) (2 ^ (1 + s)) :=
    Nat.Coprime.pow_right _
      (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hN))
  let q : ℚ := ⟨(m * (2 ^ (i + 1) - 1) : ℕ), 2 ^ (1 + s), by positivity,
    by simpa only [Int.natAbs_natCast] using hcop⟩
  change _ = q.den
  congr 1
  rw [show q = _ from Rat.mk_eq_divInt, Rat.divInt_eq_div, hfac]
  push_cast [Nat.cast_sub Nat.one_le_two_pow]
  have hpow : (2 : ℚ) ^ (i + 1) = 2 ^ e * 2 ^ (1 + s) := by
    rw [← pow_add]; congr 1; omega
  rw [inv_pow, hpow]
  field_simp

end OMA.S_oeis_a080978

open OMA.S_oeis_a080978 in
theorem OMA.solution : type_of% @OMA.S_oeis_a080978.main := by
  intro n
  rw [a080978, a006046, Finset.sum_range_succ', Finset.mul_sum]
  simp [den_formula, pow_add, show a131136 0 = 1 by simp [a131136]]
