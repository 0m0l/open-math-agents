import OMAReductions.R_mo_188826_R1

/-!
# An exact half-exponent test for the even case of MO 188826

Seva's question https://mathoverflow.net/questions/188826 was reduced by
@UlteriorAI to two parity cases. Here n is even. With i = 2n+1 modulo p,
we have 2(n+1)² = i, so a putative counterexample fixes the sign of
2^(n/2), even though the original base-two test only fixes its square.
The half-exponent congruence makes each whole odd factor an nth root.
Consequently a failing divisor has a failing complement, and we need
only test primes up to the square root of the corresponding factor.

Of the first 100000 positive half-indices, only 145, 215 and 16320
survive the sign test, and the divisor 5 rules out all three. H3 is
the remaining unbounded arithmetic question.
-/
-- Credit: @pankajarm

namespace OMA.R_mo_188826_R1_H1_R1

/-- Finite half-exponent sieve, before imposing primality. -/
def H1 : Prop :=
  ∀ t : ℕ, 0 < t → t ≤ 100000 →
    let n := 2*t
    let p := 2*n*(n+1)+1
    (2 : ZMod p)^t = (2*n+1)^t →
      t = 145 ∨ t = 215 ∨ t = 16320

/-- Lossless compression to one signed congruence and small prime factors. -/
def H2 : Prop :=
  ∀ n k m p : ℕ, n = 2 ^ (k + 1) * m → Odd m → 1 < m →
    p = 2 * n * (n + 1) + 1 → p.Prime → (2 : ZMod p) ^ n = (-1) ^ (n / 2) →
    ((∀ d : ℕ, d ∣ m ∨ d ∣ n + 1 → d ^ n ≡ 1 [MOD p]) ↔
      (2 : ZMod p) ^ (n/2) = (2*n+1) ^ (n/2) ∧
      ∀ q : ℕ, q.Prime → (q ∣ m ∧ q^2 ≤ m) ∨ (q ∣ n+1 ∧ q^2 ≤ n+1) →
        q ^ n ≡ 1 [MOD p])

/-- Large survivors of the half-exponent test should have a small prime obstruction. -/
def H3 : Prop :=
  ∀ n k m p : ℕ, n = 2 ^ (k + 1) * m → Odd m → 1 < m →
    p = 2 * n * (n + 1) + 1 → p.Prime → 200000 < n →
    (2 : ZMod p) ^ (n/2) = (2*n+1) ^ (n/2) →
    ∃ q : ℕ, q.Prime ∧ ((q ∣ m ∧ q^2 ≤ m) ∨ (q ∣ n+1 ∧ q^2 ≤ n+1)) ∧
        ¬ (q ^ n ≡ 1 [MOD p])

theorem main : H1 → H2 → H3 → OMA.R_mo_188826_R1.H1 := by
  intro finite compress tail n k m p form oddM big eqp hp htwo
  by_contra! all
  obtain ⟨hs, small⟩ := (compress n k m p form oddM big eqp hp htwo).mp all
  by_cases h : 200000 < n
  · obtain ⟨q, hq, hdiv, fail⟩ := tail n k m p form oddM big eqp hp h hs
    exact fail (small q hq hdiv)
  have hn : 0 < n := by rw [form]; positivity
  have he : 2 ∣ n := by rw [form, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have en := Nat.mul_div_cancel' he
  have cases := finite (n/2) (by omega) (by omega)
  dsimp only at cases
  rw [en, ← eqp] at cases
  have alternatives : n = 290 ∨ n = 430 ∨ n = 32640 := by
    have := cases hs
    omega
  have h5 : 5 ∣ n := by rcases alternatives with h | h | h <;> rw [h] <;> decide
  rw [form] at h5
  have hm := (Nat.prime_five.dvd_mul.mp h5).resolve_left
    (fun hz => (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hz))
  have hd := all 5 (.inl hm)
  rw [eqp] at hd
  rcases alternatives with h | h | h <;> rw [h] at hd <;> revert hd <;> decide +kernel

end OMA.R_mo_188826_R1_H1_R1
