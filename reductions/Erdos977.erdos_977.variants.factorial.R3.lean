import FormalConjectures.ErdosProblems.«977»
import Mathlib.NumberTheory.Primorial

/-!
# A multiplicity-one prime past every linear threshold

For c = n! + 1, it suffices that rad(c)²/c outgrows every geometric sequence.
This only needs a supergeometric saving over the square-root exponent, with
no fixed power saving required. The stronger R1 factorial abc estimate implies
this condition by the calculation in factorial_estimate below.

H2 is an independent elementary valuation bound. In its contrapositive form
it forces a prime of multiplicity one, a restriction absent from the target.
Compare Murty and Wong (2002) and the preceding LTS factorial R1 by @LordMike.
M. V. Prizmic (Zenodo 25134529) also treats the unrestricted limit using abc.
-/

namespace OMA.R_Erdos977_erdos_977_variants_factorial_R3
open Filter Finset Nat

/-- Radical growth beyond the square-root scale on factorial successors. -/
def H1 : Prop := ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
  let c := n.factorial + 1
  K ^ n * c < (∏ p ∈ c.primeFactors, p) ^ 2

/-- If primes larger than L are all repeated then only primes up to L can
contribute excess factors to the square of the radical. -/
def H2 : Prop := ∀ x L : ℕ, 0 < x → (∀ p ∈ x.primeFactors, L < p → p ^ 2 ∣ x) →
  (∏ p ∈ x.primeFactors, p) ^ 2 ≤ x * primorial L

theorem factorial_estimate (C : ℕ) (h : ∀ n : ℕ,
    let c := n.factorial + 1
    c ^ 2 ≤ C * (primorial n * (∏ p ∈ c.primeFactors, p)) ^ 3) : H1 := by
  intro K
  filter_upwards [Nat.eventually_mul_pow_lt_factorial_sub (C^2) (4^6 * K^3) 0] with n hn
  let c := n.factorial + 1
  let r := ∏ p ∈ c.primeFactors, p
  change K^n * c < r^2
  by_contra! hc
  have bound : c * c^3 ≤ C^2 * (4^6 * K^3)^n * c^3 := by
    calc
      _ = (c^2)^2 := by ring
      _ ≤ (C * (primorial n * r)^3)^2 := Nat.pow_le_pow_left (h n) 2
      _ = C^2 * primorial n ^ 6 * (r^2)^3 := by ring
      _ ≤ C^2 * (4^n)^6 * (K^n * c)^3 := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (primorial_le_four_pow _) _))
        (Nat.pow_le_pow_left hc _)
      _ = _ := by
        rw [mul_pow (4^6) (K^3), mul_pow (K^n), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm n 6, mul_comm n 3]
        ring
  have hle := Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (show 0 < c by exact Nat.succ_pos _))
  exact hn.not_ge (le_trans (show n.factorial - 0 ≤ c by dsimp [c]; omega) hle)

theorem simple_large (growth : H1) (squares : H2) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ (n.factorial + 1).primeFactors,
      A * n < p ∧ ¬ p ^ 2 ∣ n.factorial + 1 := by
  filter_upwards [growth (4 ^ A)] with n hn
  by_contra! hall
  apply hn.not_ge
  refine (squares _ _ (Nat.succ_pos _) hall).trans ?_
  rw [← pow_mul, mul_comm (4 ^ (A*n))]
  exact Nat.mul_le_mul_left _ (primorial_le_four_pow _)

theorem main : H1 → H2 → type_of% @Erdos977.erdos_977.variants.factorial := by
  intro growth squares
  rw [tendsto_atTop]
  intro b
  obtain ⟨A,hA⟩ := exists_nat_ge b
  filter_upwards [simple_large growth squares A, eventually_gt_atTop 0] with n hn hn0
  obtain ⟨p,hp,hpA,_⟩ := hn
  have hP := hpA.le.trans (Nat.le_maxPrimeFac (Nat.succ_ne_zero _)
    (prime_of_mem_primeFactors hp) (dvd_of_mem_primeFactors hp))
  exact hA.trans ((le_div_iff₀ (Nat.cast_pos.mpr hn0)).mpr (by exact_mod_cast hP))

end OMA.R_Erdos977_erdos_977_variants_factorial_R3
