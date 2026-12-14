import OMAStatements.S_oeis_a073631
import Mathlib

abbrev n := 14766805716452908561
abbrev m := 3842760169

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073631.main) := by
  intro h
  have e : ((3 ^ (n - 1) : ℕ) : ZMod n) = ((2 ^ (n - 1) : ℕ) : ZMod n) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    reduce_mod_char
  have := h.1 n ⟨by norm_num,
    show ¬ Nat.Prime (m*m) from Nat.not_prime_mul (by decide) (by decide),
    Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e))⟩
    ⟨m, by norm_num⟩
  norm_num at this
