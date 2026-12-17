import OMAStatements.S_mo_311351
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Basic

private lemma poly_sub_pow_prime_pow {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ (p ^ n) - 1 = (Polynomial.X - 1) ^ (p ^ n) := by
  have : CharP (Polynomial R) p :=
    ⟨fun k => by
      rw [← map_natCast Polynomial.C, ← map_zero Polynomial.C, Polynomial.C_inj]
      exact CharP.cast_eq_zero_iff R p k⟩
  rw [sub_pow_char_pow, one_pow]

theorem OMA.solution : type_of% @OMA.S_mo_311351.main := by
  intro R _ p _ _
  refine ⟨?_, poly_sub_pow_prime_pow p, ?_⟩
  · simpa using poly_sub_pow_prime_pow (R := R) p 1
  · intro _ n a ha
    have h0 : (a - 1) ^ (p ^ n) = 0 := by
      rw [sub_pow_char_pow, one_pow, ha, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
