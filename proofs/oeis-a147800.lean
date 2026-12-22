import OMAStatements.S_oeis_a147800
import Mathlib

open OMA.S_oeis_a147800 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a147800.main := fun n hn => by
  obtain ⟨m, hc, hlt, e⟩ := Nat.sInf_mem (s := {r | ∃ m, Nat.Coprime m 5 ∧ m < 5 ^ n ∧ radical (m * (5 ^ n - m)) = r})
    ⟨_, 1, by norm_num, Nat.one_lt_pow (by omega) (by norm_num), rfl⟩
  have : m ≠ 0 := by rintro rfl; norm_num at hc
  rw [a, ← e, even_iff_two_dvd, dvd_radical_iff_of_irreducible Nat.prime_two.prime.irreducible (by simp; omega),
    ← even_iff_two_dvd, Nat.even_mul, Nat.even_sub hlt.le, Nat.even_pow]
  by_cases h : Even m <;> simp [h, Nat.even_iff]
