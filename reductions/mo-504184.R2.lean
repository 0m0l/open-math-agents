import OMAStatements.S_mo_504184
import Mathlib

/-!
Reduction for MathOverflow question 504184. Credit: @bigdegenenergy.

The prime-power case is unconditional. The open input is infinitude of prime
values of the quadratic obtained by substituting `x = 6n + 3` and dividing
`x² + 1` by 2.
-/

namespace OMA.R_mo_504184_R2

/-- On multiples of 3, twice a prime power cannot have a prime factor that is 1 modulo 3. -/
def H1 : Prop :=
  ∀ (x : ℤ) (q k : ℕ), (3 : ℤ) ∣ x → q.Prime →
    x ^ 2 + 1 = 2 * (q : ℤ) ^ k →
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x ^ 2 + 1 → p % 3 ≠ 1

/-- The open prime-values input. -/
def H2 : Prop :=
  Set.Infinite {n : ℕ | (18 * n ^ 2 + 18 * n + 5).Prime}

/-- Prime divisors are 2 or q, and the equality modulo 3 excludes q ≡ 1. -/
theorem prime_power_case : H1 := by
  intro x q k hx hq heq p hp hdiv
  have hdivNat : p ∣ 2 * q ^ k := by
    rw [heq] at hdiv
    exact_mod_cast hdiv
  rcases hp.dvd_mul.mp hdivNat with htwo | hpow
  · rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hp1 | hp2
    · exact (hp.ne_one hp1).elim
    · subst p
      decide
  · have hpq := Nat.prime_eq_prime_of_dvd_pow hp hq hpow
    subst p
    intro hbad
    have hx0 : (x : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).2 hx
    have hq1 : (q : ZMod 3) = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff' q 1 3).2 hbad
      simpa only [Nat.cast_one] using h
    have heq3 : (x : ZMod 3) ^ 2 + 1 = 2 * (q : ZMod 3) ^ k := by
      have h := congrArg (fun z : ℤ => (z : ZMod 3)) heq
      push_cast at h
      exact h
    have h12 : (1 : ZMod 3) = 2 := by
      simpa [hx0, hq1] using heq3
    exact (by decide : (1 : ZMod 3) ≠ 2) h12

/-- Infinitely many prime values give infinitely many distinct inputs to the prime-power case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_504184.main := by
  intro h1 h2
  let f : ℕ → ℤ := fun n => 6 * (n : ℤ) + 3
  have hf : Function.Injective f := by
    intro a b hab
    change 6 * (a : ℤ) + 3 = 6 * (b : ℤ) + 3 at hab
    have hab' : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast hab'
  change Set.Infinite {n : ℕ | (18 * n ^ 2 + 18 * n + 5).Prime} at h2
  apply (Set.Infinite.image hf.injOn h2).mono
  rintro _ ⟨n, hn, rfl⟩
  change (18 * n ^ 2 + 18 * n + 5).Prime at hn
  have hthree : (3 : ℤ) ∣ f n := by
    use 2 * (n : ℤ) + 1
    dsimp [f]
    ring
  refine h1 (f n) (18 * n ^ 2 + 18 * n + 5) 1 hthree hn ?_
  dsimp [f]
  push_cast
  ring

end OMA.R_mo_504184_R2
