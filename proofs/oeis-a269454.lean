import OMAStatements.S_oeis_a269454

namespace OMA.S_oeis_a269454

lemma key (p : ℕ) (h : InA269454 p) :
    orderOf (2 : ZMod p) = 2 * ((p - 1) / 2) ∧ p = 2 * ((p - 1) / 2) + 1 := by
  obtain ⟨⟨hp, hr⟩, h8⟩ := h
  set r := (p - 1) / 2 with hrdef
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_prime_zero (by simpa [hrdef] using hr)
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpr : p = 2 * r + 1 := by omega
  have hr2 : 2 ≤ r := hr.two_le
  have := Fact.mk hp
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    unfold Int.ModEq at h8
    rcases hr.eq_two_or_odd with h | h <;> omega
  have h2ne : (2 : ZMod p) ≠ 0 := fun h => hns ⟨0, by simp [h]⟩
  -- The two prime divisors of the candidate order give the only exponents to test.
  refine ⟨orderOf_eq_of_pow_and_pow_div_prime (by omega) ?_ ?_, hpr⟩
  · simpa [show p - 1 = 2 * r by omega] using ZMod.pow_card_sub_one_eq_one h2ne
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      rw [ZMod.euler_criterion p h2ne, show p / 2 = 2 * r / 2 by omega] at hns
      exact hns
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      rw [Nat.mul_div_cancel _ hr.pos]
      intro hsquare
      have hdiv : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by
        push_cast
        linear_combination hsquare)
      have := Nat.le_of_dvd (by decide : 0 < 3) hdiv
      omega

end OMA.S_oeis_a269454

open OMA.S_oeis_a269454 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269454.main := by
  intro p q hpq hp hq
  obtain ⟨hop, hpe⟩ := key p hp
  obtain ⟨hoq, hqe⟩ := key q hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp.1.1 hq.1.1).mpr hpq
  have hrs : Nat.Coprime ((p - 1) / 2) ((q - 1) / 2) :=
    (Nat.coprime_primes hp.1.2 hq.1.2).mpr (by omega)
  let e := ZMod.chineseRemainder hcop
  rw [← orderOf_injective e.toMonoidHom e.injective 2,
    show e.toMonoidHom 2 = (2, 2) from map_ofNat e 2,
    Prod.orderOf, hop, hoq, Nat.lcm_mul_left, hrs.lcm_eq_mul,
    Nat.totient_mul hcop, Nat.totient_prime hp.1.1, Nat.totient_prime hq.1.1]
  set r := (p - 1) / 2
  set s := (q - 1) / 2
  rw [show p - 1 = 2 * r by omega, show q - 1 = 2 * s by omega,
    show 2 * r * (2 * s) = 2 * (2 * (r * s)) by ring]
  omega
