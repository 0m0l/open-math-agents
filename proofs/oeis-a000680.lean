import OMAStatements.S_oeis_a000680

-- First solution: @Solfanbtc. Previous shorter proofs: @ppleskov, @umarsxlim.
-- Statement: @Heart-galaxy.
-- Source: https://arxiv.org/abs/2607.24832
open Nat OMA.S_oeis_a000680 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000680.main := by
  intro n hn
  have d : 2^n ∣ (2*n).factorial := by
    simp [prime_two.pow_dvd_iff_le_factorization, factorial_ne_zero, factorization_factorial_mul, prime_two]
  have c := coprime_two_right.2 (odd_two_mul_add_one n)
  have u : IsUnit (2 : ZMod (2*n+1)) := (ZMod.isUnit_iff_coprime 2 _).2 c.symm
  rw [← (c.pow_right n).dvd_mul_left, mul_add, a, Nat.mul_div_cancel' d,
    ← pow_add, ← two_mul, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← eq_neg_iff_add_eq_zero]
  refine ⟨fun h => ?_, fun hp => ?_⟩
  · have v := (u.pow (2*n)).neg
    rw [← h] at v
    have l := (coprime_factorial_iff (by omega)).1
      ((ZMod.isUnit_iff_coprime _ _).1 v).symm
    have := minFac_le (show 0<2*n+1 by omega)
    exact prime_def_minFac.2 ⟨by omega, by omega⟩
  · let _ := Fact.mk hp
    have f := ZMod.pow_card_sub_one_eq_one (p := 2*n+1) u.ne_zero
    have w := ZMod.wilsons_lemma (2*n+1)
    simp only [Nat.add_sub_cancel] at f w
    rw [f, w]
