import OMAReductions.R_oeis_a073411_R1

namespace OMA.R_oeis_a073411_R1.H1Proof

private lemma totient_prime_mul_self {p : ℕ} (hp : p.Prime) :
    Nat.totient (p * p) = p * (p - 1) := by
  have h := Nat.totient_prime_pow hp (by decide : 0 < 2)
  simpa [pow_two] using h

private lemma cototient_sub_one_sq {p : ℕ} (hp : p.Prime) :
    p * p - Nat.totient (p * p) - 1 = p - 1 := by
  rw [totient_prime_mul_self hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hmul : p * (p - 1) + p = p * p := by
    zify [hp1]
    ring
  omega

private lemma cototient_sub_one_mul_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p * q - Nat.totient (p * q) - 1 = p + q - 2 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  have hmul : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
    zify [hp1, hq1, show 1 ≤ p + q by omega]
    ring
  omega

private lemma odd_of_prime_ne_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Odd p := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact absurd rfl h2
  · exact Nat.odd_iff.mpr hodd

private lemma ne_two_of_add_eq_even_add_two {a b k : ℕ} (hb : b.Prime) (hab : a ≠ b)
    (he : Even k) (hsum : a + b = k + 2) : a ≠ 2 := by
  intro ha2
  have hbk : b = k := by omega
  have h2dvd : 2 ∣ b := by
    rw [hbk]
    exact even_iff_two_dvd.mp he
  have hb2 : b = 2 := by
    rcases hb.eq_one_or_self_of_dvd 2 h2dvd with h | h
    · omega
    · exact h.symm
  exact hab (by omega)

end OMA.R_oeis_a073411_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a073411_R1.H1 := by
  intro k hk he
  constructor
  · rintro ⟨x, ⟨_, p, q, hp, hq, rfl⟩, hx⟩
    by_cases hpq : p = q
    · subst q
      rw [OMA.R_oeis_a073411_R1.H1Proof.cototient_sub_one_sq hp] at hx
      left
      have hpeq : k + 1 = p := by
        have := hp.one_le
        omega
      rwa [hpeq]
    · rw [OMA.R_oeis_a073411_R1.H1Proof.cototient_sub_one_mul_ne hp hq hpq] at hx
      right
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      exact ⟨p, q, hp, hq, hpq, by omega⟩
  · rintro (hp | ⟨a, b, ha, hb, hab, hsum⟩)
    · refine ⟨(k + 1) * (k + 1), ⟨?_, k + 1, k + 1, hp, hp, rfl⟩, ?_⟩
      · have hodd : Odd (k + 1) := he.add_one
        exact hodd.mul hodd
      · rw [OMA.R_oeis_a073411_R1.H1Proof.cototient_sub_one_sq hp]
        omega
    · have ha2 : a ≠ 2 :=
        OMA.R_oeis_a073411_R1.H1Proof.ne_two_of_add_eq_even_add_two hb hab he hsum
      have hb2 : b ≠ 2 :=
        OMA.R_oeis_a073411_R1.H1Proof.ne_two_of_add_eq_even_add_two ha hab.symm he (by omega)
      refine ⟨a * b, ⟨?_, a, b, ha, hb, rfl⟩, ?_⟩
      · exact (OMA.R_oeis_a073411_R1.H1Proof.odd_of_prime_ne_two ha ha2).mul
          (OMA.R_oeis_a073411_R1.H1Proof.odd_of_prime_ne_two hb hb2)
      · rw [OMA.R_oeis_a073411_R1.H1Proof.cototient_sub_one_mul_ne ha hb hab]
        omega
