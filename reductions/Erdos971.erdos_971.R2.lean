import FormalConjectures.ErdosProblems.«971»

/-!
# Erdős 971 via earlier primes in the same class

For a prime p, k(d,p) counts smaller primes q with d dividing p - q.
The sum of k counts pairs. The sum of k² counts pairs plus twice the
number of triples. Both sums stop at the original scale φ(d) log d.
A repeat prime there cannot represent a new class even at a larger cutoff.
-/

namespace OMA.R_Erdos971_erdos_971_R2

open Filter Finset Real Erdos971

/-- Two-cutoff collision bound. The witness r counts repeat primes up to x. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ x y : ℝ, x ≤ y →
    let k := fun p : ℕ => (#{q < p | q.Prime ∧ q ≡ p [MOD d]} : ℝ)
    ∃ r : ℕ,
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, k p) ^ 2 ≤
        (r : ℝ) * ∑ p ∈ Nat.primesLE ⌊x⌋₊, (k p) ^ 2 ∧
      d.totient + r ≤
        #{a < d | a.Coprime d ∧ (leastCongruentPrime a d : ℝ) > y} +
          Nat.primeCounting ⌊y⌋₊

/-- A uniform lower bound for prime pairs with positive gap divisible by d. -/
def H2 : Prop :=
  ∃ δ > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    let k := fun p : ℕ => (#{q < p | q.Prime ∧ q ≡ p [MOD d]} : ℝ)
    δ * d.totient ≤ ∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, k p

/-- A sieve upper bound for the second moment of the earlier-prime count. -/
def H3 : Prop :=
  ∃ B > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    let k := fun p : ℕ => (#{q < p | q.Prime ∧ q ≡ p [MOD d]} : ℝ)
    (∑ p ∈ Nat.primesLE ⌊(d.totient : ℝ) * log d⌋₊, (k p) ^ 2) ≤ B * d.totient

/-- Ordinary prime counting at a slightly enlarged cutoff. -/
def H4 : Prop :=
  ∀ c > (0 : ℝ), ∀ᶠ d : ℕ in atTop,
    (Nat.primeCounting ⌊(1 + c) * d.totient * log d⌋₊ : ℝ) ≤ (1 + 2 * c) * d.totient

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos971.erdos_971 := by
  rintro hcount ⟨δ, hδ, hpairs⟩ ⟨B, hB, hsieve⟩ hpi
  let c := δ ^ 2 / (3 * B)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, c, hc, ?_⟩
  filter_upwards [hpairs, hsieve, hpi c hc, eventually_ge_atTop 1] with d hp hs ht hd
  have hf : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : 0 ≤ log d := Real.log_nonneg (by exact_mod_cast hd)
  have hxy : (d.totient : ℝ) * log d ≤ (1 + c) * d.totient * log d := by
    rw [add_mul, one_mul, add_mul]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨r, hsq, hcard⟩ := hcount d hd _ _ hxy
  have hr : 3 * c * d.totient ≤ (r : ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hB hf)
    calc
      _ = (δ * d.totient) ^ 2 := by unfold c; field_simp
      _ ≤ _ := (pow_le_pow_left₀ (by positivity) hp 2).trans
        (hsq.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg r)))
  have hreal := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hreal
  linarith only [hreal, hr, ht]

end OMA.R_Erdos971_erdos_971_R2
