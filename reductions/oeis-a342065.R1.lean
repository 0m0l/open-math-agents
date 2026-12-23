import OMAStatements.S_oeis_a342065

-- Credit: @saphitv
-- Robert Israel records the conditional prime-tuple argument in OEIS A342065.
namespace OMA.R_oeis_a342065_R1

open Polynomial

private theorem four_prime_divisors {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (a * b * c * d).divisors.card = 16 := by
  have h₁ : a.Coprime b := (Nat.coprime_primes ha hb).2 hab.ne
  have h₂ : (a * b).Coprime c := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes ha hc, Nat.coprime_primes hb hc]
    exact ⟨(hab.trans hbc).ne, hbc.ne⟩
  have h₃ : (a * b * c).Coprime d := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_primes ha hd, Nat.coprime_primes hb hd,
      Nat.coprime_primes hc hd]
    exact ⟨⟨((hab.trans hbc).trans hcd).ne, (hbc.trans hcd).ne⟩, hcd.ne⟩
  rw [h₃.card_divisors_mul, h₂.card_divisors_mul, h₁.card_divisors_mul]
  simp [ha.divisors, hb.divisors, hc.divisors, hd.divisors, Ne.symm ha.ne_one,
    Ne.symm hb.ne_one, Ne.symm hc.ne_one, Ne.symm hd.ne_one]

/-- The instance of Schinzel's hypothesis H for these four polynomials. -/
def H1 : Prop :=
  ((let y : ℚ[X] := 2 * X + 1
   Irreducible (X : ℚ[X]) ∧ Irreducible y ∧
     Irreducible (y^2 + y + 1) ∧ Irreducible (y^6 + y^3 + 1)) ∧
  (∀ r : ℕ, r.Prime → ∃ t : ℕ,
    let p := 2*t+1
    ¬ r ∣ t*p*(p^2+p+1)*(p^6+p^3+1))) →
  ∀ N : ℕ, ∃ t : ℕ, N < t ∧
    let p := 2*t+1
    t.Prime ∧ p.Prime ∧ (p^2+p+1).Prime ∧ (p^6+p^3+1).Prime

/-- The four polynomials are irreducible over the rationals and have no fixed prime divisor
of their product. -/
def H2 : Prop :=
  (let y : ℚ[X] := 2 * X + 1
   Irreducible (X : ℚ[X]) ∧ Irreducible y ∧
     Irreducible (y^2 + y + 1) ∧ Irreducible (y^6 + y^3 + 1)) ∧
  (∀ r : ℕ, r.Prime → ∃ t : ℕ,
    let p := 2*t+1
    ¬ r ∣ t*p*(p^2+p+1)*(p^6+p^3+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342065.main := by
  intro primeValues polynomialChecks
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, htPrime, hp, hr, hs⟩ := primeValues polynomialChecks (max N 2)
  let p := 2*t+1
  have ht2 : 2 < t := (le_max_right _ _).trans_lt ht
  have htp : t < p := by dsimp [p]; omega
  have hpr : p < p^2+p+1 := by omega
  have hrs : p^2+p+1 < p^6+p^3+1 := by
    have h1 : 1 < p := by omega
    have h23 : p^2 < p^3 := Nat.pow_lt_pow_right h1 (by decide)
    have h16 : p^1 < p^6 := Nat.pow_lt_pow_right h1 (by decide)
    simp only [pow_one] at h16
    omega
  have hfactor : p^9 - 1 = 2*t*(p^2+p+1)*(p^6+p^3+1) := by
    have h : p^9 = 2*t*(p^2+p+1)*(p^6+p^3+1) + 1 := by
      dsimp [p]
      ring
    omega
  refine ⟨p, ⟨hp, ?_⟩, ((le_max_left _ _).trans_lt ht).trans htp⟩
  rw [hfactor]
  exact four_prime_divisors Nat.prime_two htPrime hr hs ht2 (htp.trans hpr) hrs

end OMA.R_oeis_a342065_R1
