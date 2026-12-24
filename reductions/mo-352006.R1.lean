import OMAStatements.S_mo_352006

/-!
# Reduction mo-352006.R1: removing the radicals

If `q = √(p₁ + √(p₂ + q))` with `p₁, p₂` natural numbers, then `s = √(p₂ + q) = q² - p₁` is an integer,
so `p₁ = q² - s` and `p₂ = s² - q`. Conversely, `main` proves: if for some `u` both `q² - 4u` and
`16u² - q` are prime, then `p₁ = q² - 4u`, `p₂ = 16u² - q` work: the radicals collapse
(`√(p₂ + q) = 4u`, `√(p₁ + 4u) = q`) and the congruences `p₁ ≡ p₂ ≡ 1 (mod 4)` hold automatically for
`q ≡ 3 (mod 4)` (and `s ≡ 0 (mod 4)` is in fact forced by `p₁ ≡ 1 (mod 4)`). The case `q = 3` is
done in `main` (`u = 1`: `5` and `13`). What is left is a purely arithmetic question about two
polynomial values in `u`, for the two classes of primes `q > 3` with `q ≡ 3 (mod 4)`:

* `H1`: `q ≡ 7 (mod 12)`;
* `H2`: `q ≡ 11 (mod 12)`.
-/

namespace OMA.R_mo_352006_R1

/-- `q ≡ 7 (mod 12)`: some `u` makes `q² - 4u` and `16u² - q` both prime. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 12 = 7 → ∃ u : ℕ, (q ^ 2 - 4 * u).Prime ∧ (16 * u ^ 2 - q).Prime

/-- `q ≡ 11 (mod 12)`: some `u` makes `q² - 4u` and `16u² - q` both prime. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 12 = 11 → ∃ u : ℕ, (q ^ 2 - 4 * u).Prime ∧ (16 * u ^ 2 - q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_352006.main := by
  intro h1 h2 q hq hq4
  obtain ⟨u, hp1, hp2⟩ : ∃ u : ℕ, (q ^ 2 - 4 * u).Prime ∧ (16 * u ^ 2 - q).Prime := by
    by_cases h3 : q = 3
    · subst h3
      exact ⟨1, by norm_num, by norm_num⟩
    · have hn3 : ¬ 3 ∣ q := fun h =>
        h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
      rcases (by omega : q % 12 = 7 ∨ q % 12 = 11) with h | h
      · exact h1 q hq h
      · exact h2 q hq h
  have l1 : 4 * u < q ^ 2 := by
    have := hp1.two_le
    omega
  have l2 : q < 16 * u ^ 2 := by
    have := hp2.two_le
    omega
  have hsq : q ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod, hq4]
  refine ⟨q ^ 2 - 4 * u, 16 * u ^ 2 - q, hp1, hp2, by omega, by omega, ?_⟩
  have e2 : ((16 * u ^ 2 - q : ℕ) : ℝ) + (q : ℝ) = (4 * (u : ℝ)) ^ 2 := by
    rw [Nat.cast_sub l2.le]
    push_cast
    ring
  rw [e2, Real.sqrt_sq (by positivity)]
  have e1 : ((q ^ 2 - 4 * u : ℕ) : ℝ) + 4 * (u : ℝ) = (q : ℝ) ^ 2 := by
    rw [Nat.cast_sub l1.le]
    push_cast
    ring
  rw [e1, Real.sqrt_sq (Nat.cast_nonneg q)]

end OMA.R_mo_352006_R1
