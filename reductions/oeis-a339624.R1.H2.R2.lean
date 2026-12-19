import OMAReductions.R_oeis_a339624_R1

-- Reduction oeis-a339624.R1.H2.R2 of step oeis-a339624.R1.H2
-- Credit: @AaronChapman

/-!
# Digit-parity / elevens reduction of Simmons outside the finite box

Rather than enlarging the decidable box again, factor the exponent through a
minimal piece `e ∈ {primes ≥ 5} ∪ {6,8,9}` and split on the parity of the number
of decimal digits of the resulting power:

* odd length → open cores `H1` (prime exponents) and `H2` (`e ∈ {6,8,9}`);
* even length → every base-10 palindrome is divisible by 11, so the root is too,
  and the remaining obstruction is `H3`.

The exponent-divisor lemma and the even-length / elevens glue are proved here;
`H1`–`H3` are the residual open cores (same shape as `OeisA83753.conjecture.R1`).
Together they imply the assigned residual `R1.H2`.
-/

namespace OMA.R_oeis_a339624_R1_H2_R2

open OMA.S_oeis_a339624

/-- Odd-length palindromes are impossible at prime exponents `≥ 5`. -/
def H1 : Prop :=
  ∀ x p : ℕ, 1 < x → p.Prime → 5 ≤ p →
    Odd (Nat.digits 10 (x ^ p)).length → ¬ Pal (x ^ p)

/-- Odd-length palindromes are impossible at the three minimal composite exponents. -/
def H2 : Prop :=
  ∀ x e : ℕ, 1 < x → (e = 6 ∨ e = 8 ∨ e = 9) →
    Odd (Nat.digits 10 (x ^ e)).length → ¬ Pal (x ^ e)

/-- Even-length palindromes with an elevens-divisible root are impossible at those exponents. -/
def H3 : Prop :=
  ∀ x e : ℕ, 1 < x → 11 ∣ x →
    ((e.Prime ∧ 5 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) →
    Even (Nat.digits 10 (x ^ e)).length → ¬ Pal (x ^ e)

lemma exponent_divisor (k : ℕ) (hk : 5 ≤ k) :
    ∃ e, e ∣ k ∧ ((Nat.Prime e ∧ 5 ≤ e) ∨ e = 6 ∨ e = 8 ∨ e = 9) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hp : k.Prime
    · exact ⟨k, dvd_refl _, Or.inl ⟨hp, hk⟩⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
    by_cases h₁ : 5 ≤ a
    · obtain ⟨e, hd, he⟩ := ih a ha h₁
      exact ⟨e, dvd_mul_of_dvd_left hd _, he⟩
    by_cases h₂ : 5 ≤ b
    · obtain ⟨e, hd, he⟩ := ih b hb h₂
      exact ⟨e, dvd_mul_of_dvd_right hd _, he⟩
    have : a ≤ 4 := by omega
    have : b ≤ 4 := by omega
    interval_cases a <;> interval_cases b <;> norm_num at * <;>
      first | exact ⟨6, by decide, Or.inr (Or.inl rfl)⟩
            | exact ⟨8, by decide, Or.inr (Or.inr (Or.inl rfl))⟩
            | exact ⟨9, by decide, Or.inr (Or.inr (Or.inr rfl))⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339624_R1.H2 := by
  intro h₁ h₂ h₃ n k hn hk _hrest
  intro hpal
  obtain ⟨e, ⟨q, rfl⟩, he⟩ := exponent_divisor k hk
  rw [Nat.mul_comm e q, pow_mul] at hpal
  set y := n ^ q
  have hqpos : 0 < q := by
    by_contra hq
    have : q = 0 := Nat.eq_zero_of_not_pos hq
    subst this
    exact (Nat.not_succ_le_zero 4) (by simpa using hk)
  have hy : 1 < y := one_lt_pow₀ hn hqpos.ne'
  change Pal (y ^ e) at hpal
  have hpal' : (Nat.digits 10 (y ^ e)).reverse = Nat.digits 10 (y ^ e) := hpal
  rcases Nat.even_or_odd (Nat.digits 10 (y ^ e)).length with hl | hl
  · have hd := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal') hl
    have hy11 : 11 ∣ y := Nat.prime_eleven.dvd_of_dvd_pow hd
    exact h₃ y e hy hy11 he hl hpal
  · rcases he with ⟨hp, hge⟩ | hc
    · exact h₁ y e hy hp hge hl hpal
    · exact h₂ y e hy hc hl hpal

end OMA.R_oeis_a339624_R1_H2_R2
