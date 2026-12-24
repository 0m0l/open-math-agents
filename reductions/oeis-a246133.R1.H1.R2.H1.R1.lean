import OMAReductions.R_oeis_a246133_R1_H1_R2

-- Reduction oeis-a246133.R1.H1.R2.H1.R1 of step oeis-a246133.R1.H1.R2.H1
-- Credit: @Pampasgras

/-!
# The zero case of A246133 R1.H1.R2 lives on Wolstenholme primes

The parent proves `prime_digit_test`: for a prime p ≥ 7, p⁶ divides C(2p,p) - 2 exactly when
the first moment equals p³ times the second digit of the second moment. In the zero case the
second moment is divisible by p², so that digit is 0, and a vanishing first moment forces
p⁶ ∣ C(2p,p) - 2. By Glaisher's congruence this makes p a Wolstenholme prime.

* `H1`: Glaisher's direction: p⁴ ∣ C(2p,p) - 2 implies p divides the numerator of B_{p-3}.
* `H2`: a finite certificate for the two known Wolstenholme primes 16843 and 2124679.
* `H3`: the parent step itself, restricted to the remaining (unknown) Wolstenholme primes.
-/

namespace OMA.R_oeis_a246133_R1_H1_R2_H1_R1

open Finset

/-- Glaisher's congruence, forward direction: p⁴ ∣ C(2p,p) - 2 makes p a Wolstenholme prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p ^ 4 ∣ Nat.centralBinom p - 2 → (p : ℤ) ∣ (bernoulli (p - 3)).num

/-- The two known Wolstenholme primes do not satisfy the sixth-power congruence. -/
def H2 : Prop := ∀ p : ℕ, p = 16843 ∨ p = 2124679 → ¬ p ^ 6 ∣ Nat.centralBinom p - 2

/-- Open core: the zero case for any further Wolstenholme prime. -/
def H3 : Prop :=
  ∀ prime : ℕ, prime.Prime → 7 ≤ prime → (prime : ℤ) ∣ (bernoulli (prime - 3)).num →
    prime ≠ 16843 → prime ≠ 2124679 →
    let digits := Ico 1 (prime / 2 + 1)
    let weight := fun digit : ℕ => ((digit * (prime - digit) : ℕ) : ZMod (prime ^ 4))⁻¹
    let first := (∑ digit ∈ digits, weight digit).val
    let second := (∑ digit ∈ digits, (weight digit) ^ 2).val
    prime ^ 2 ∣ second → first ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246133_R1_H1_R2.H1 := by
  intro h1 h2 h3 p hp h7 digits weight first second hs hz
  have h6 : p ^ 6 ∣ Nat.centralBinom p - 2 :=
    (OMA.R_oeis_a246133_R1_H1_R2.prime_digit_test p hp h7).2 (by
      obtain ⟨k, hk⟩ := hs
      change first = p ^ 3 * (second / p % p)
      rw [hz, hk, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_mod_right, mul_zero])
  have hb := h1 p hp h7 ((pow_dvd_pow p (by norm_num)).trans h6)
  by_cases hk : p = 16843 ∨ p = 2124679
  · exact h2 p hk h6
  · exact h3 p hp h7 hb (fun e => hk (.inl e)) (fun e => hk (.inr e)) hs hz

end OMA.R_oeis_a246133_R1_H1_R2_H1_R1
