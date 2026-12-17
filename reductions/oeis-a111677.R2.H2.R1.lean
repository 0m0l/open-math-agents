import OMAReductions.R_oeis_a111677_R2

/-!
# Two primes with a prescribed decimal suffix

The prime suffix itself supplies the first prime. Count prime powers above
the suffix, then discard proper powers. The second estimate concerns only
roots modulo powers of ten and applies to every invertible residue class.
-/

namespace OMA.R_oeis_a111677_R2_H2_R1

/-- A lower bound for prime powers in the required part of the progression. -/
def H1 : Prop :=
  ∀ d r : ℕ, let q := 10 ^ d
    1000 < q → r < q → q ≤ 10 * r → r.Coprime 10 → r.Prime →
    7 * d + 13 < Set.ncard {m : ℕ | r < m ∧ 10 * m < q * q ∧ m % q = r ∧ IsPrimePow m}

/-- A proper power has a prime exponent below `7 * d`. For a unit residue
modulo `10 ^ d` the exceptional exponents 2 and 5 have at most 8 and 5
roots, respectively. Other prime exponents act bijectively on the units. -/
def H2 : Prop :=
  ∀ d r : ℕ, let q := 10 ^ d
    1000 < q → r < q → r.Coprime 10 →
    Set.ncard {m : ℕ | m < q * q ∧ m % q = r ∧
      ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m} ≤ 7 * d + 13

theorem main : H1 → H2 → OMA.R_oeis_a111677_R2.H2 := by
  intro lower upper d r q hlarge hr hsize hcop hprime
  obtain ⟨p, hrp, hbound, hmod, hp⟩ : ∃ p : ℕ,
      r < p ∧ 10 * p < q * q ∧ p % q = r ∧ p.Prime := by
    by_contra! h
    let A : Set ℕ := {m | r < m ∧ 10 * m < q * q ∧ m % q = r ∧ IsPrimePow m}
    let B : Set ℕ := {m | m < q * q ∧ m % q = r ∧
      ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b ^ e = m}
    have hAB : A ⊆ B := by
      rintro m ⟨hm, hlim, hres, b, e, hb, he, hpow⟩
      have hbp := Nat.prime_iff.mpr hb
      have hne : e ≠ 1 := by
        rintro rfl
        rw [pow_one] at hpow
        exact h m hm hlim hres (hpow ▸ hbp)
      exact ⟨by omega, hres, b, e, hbp.two_le, by omega, hpow⟩
    have hfin : B.Finite := (Set.finite_lt_nat (q * q)).subset fun _ hm => hm.1
    have hcount := Set.ncard_le_ncard hAB hfin
    exact (Nat.not_lt_of_ge (hcount.trans (upper d r hlarge hr hcop)))
      (lower d r hlarge hr hsize hcop hprime)
  exact ⟨r, p, hprime, hp, hrp, Nat.mod_eq_of_lt hr, hmod, hbound⟩

end OMA.R_oeis_a111677_R2_H2_R1
