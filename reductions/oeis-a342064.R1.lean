import OMAStatements.S_oeis_a342064

/-!
# Cyclotomic Schinzel-H Reduction for A342064

A342064 asks whether there are infinitely many primes `p` such that `p ^ 8 - 1` has exactly `384`
positive divisors.

Restricting to the congruence class `p = 120 * k + 19` gives the exact cyclotomic factorization
`p ^ 8 - 1 = 480 * (6 * k + 1) * (20 * k + 3) * (7200 * k ^ 2 + 2280 * k + 181) * (103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161)`,
where `480 = 2 ^ 5 * 3 * 5`. Whenever `6 * k + 1` is prime we have `k ≥ 1`, which forces the
strict chain
`5 < 6 * k + 1 < 20 * k + 3 < 7200 * k ^ 2 + 2280 * k + 181 < 103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161`.

At `k = 55` (`p = 6619`), all five polynomials take prime values
(`6619, 331, 1103, 21905581, 959708914083961`), certifying that the 5-tuple has no fixed prime
divisor (admissible for Schinzel Hypothesis H / Bateman-Horn).

This reduces A342064 to two independent steps:
* `H1`: Multiplicative divisor-count formula: for any four primes `5 < a < b < c < d`,
  `480 * a * b * c * d` has exactly `384` positive divisors.
* `H2`: Admissible 5-tuple Schinzel Hypothesis H / Bateman-Horn conjecture: there are infinitely
  many `k : ℕ` for which `120 * k + 19`, `6 * k + 1`, `20 * k + 3`,
  `7200 * k ^ 2 + 2280 * k + 181`, and
  `103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161`
  are all prime.
-/

namespace OMA.R_oeis_a342064_R1

private lemma cyclotomic_120 (k : ℕ) :
    (120 * k + 19) ^ 8 - 1 =
      480 * (6 * k + 1) * (20 * k + 3) *
        (7200 * k ^ 2 + 2280 * k + 181) *
        (103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161) := by
  apply Nat.sub_eq_of_eq_add
  ring

private lemma pos_of_prime_6k1 {k : ℕ} (h : (6 * k + 1).Prime) : 1 ≤ k := by
  rcases k with _ | k
  · exact absurd h (by norm_num)
  · omega

private lemma chain_lt {k : ℕ} (hk : 1 ≤ k) :
    5 < 6 * k + 1 ∧
    6 * k + 1 < 20 * k + 3 ∧
    20 * k + 3 < 7200 * k ^ 2 + 2280 * k + 181 ∧
    7200 * k ^ 2 + 2280 * k + 181 <
      103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161 := by
  refine ⟨by omega, by omega, by nlinarith, ?_⟩
  have h3 : 0 ≤ 103680000 * k ^ 4 + 65664000 * k ^ 3 := Nat.zero_le _
  nlinarith

/-- Multiplicative divisor-count formula: for any four primes `5 < a < b < c < d`,
the product `480 * a * b * c * d` has exactly `384` positive divisors. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, a.Prime → b.Prime → c.Prime → d.Prime →
    5 < a → a < b → b < c → c < d →
    (480 * a * b * c * d).divisors.card = 384

/-- Admissible 5-tuple Schinzel Hypothesis H instance: infinitely many `k : ℕ` make all five
irreducible polynomials `120 * k + 19`, `6 * k + 1`, `20 * k + 3`,
`7200 * k ^ 2 + 2280 * k + 181`, and
`103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161`
simultaneously prime. -/
def H2 : Prop :=
  {k : ℕ |
    (120 * k + 19).Prime ∧
    (6 * k + 1).Prime ∧
    (20 * k + 3).Prime ∧
    (7200 * k ^ 2 + 2280 * k + 181).Prime ∧
    (103680000 * k ^ 4 + 65664000 * k ^ 3 + 15595200 * k ^ 2 + 1646160 * k + 65161).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342064.main := by
  intro h1 h2
  have hinj : Function.Injective (fun k : ℕ => 120 * k + 19) := by
    intro a b hab
    dsimp only at hab
    omega
  refine (h2.image hinj.injOn).mono ?_
  rintro p ⟨k, ⟨hp, hq1, hq2, hq3, hq4⟩, rfl⟩
  refine ⟨hp, ?_⟩
  have hk : 1 ≤ k := pos_of_prime_6k1 hq1
  obtain ⟨h5, h12, h23, h34⟩ := chain_lt hk
  rw [cyclotomic_120 k]
  exact h1 _ _ _ _ hq1 hq2 hq3 hq4 h5 h12 h23 h34

end OMA.R_oeis_a342064_R1
