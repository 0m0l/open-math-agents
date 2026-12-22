import OMAReductions.R_oeis_a185046_R2

/-!
# A185046, prime values of a linear and a cubic polynomial
Credit: @Falcury

First retain inputs with prime linear value and cubic value m > 1
having no prime factor up to its fourth root. Such an m has at most
three prime factors counted with multiplicity. Estimate the first
moments of the distinct factors in two size ranges on this set.
The bounds below are conjectural. In particular no distribution
estimate for the balanced factors is assumed to follow from sieving.

The finite argument gives at least a tenth of each sufficiently late
surviving block as simultaneous primes, including when a least factor
is repeated or exactly on either upper boundary.
-/

namespace OMA.R_oeis_a185046_R2_H2_R1

open Polynomial Finset

/-- Fourth-root sieve with arbitrarily late nonempty dyadic blocks. -/
def H1 : Prop := ∀ f : Polynomial ℤ, f.natDegree = 3 → 0 < f.leadingCoeff →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ ell : ℕ, ell.Prime → ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
      (¬ (ell : ℤ) ∣ f.eval t)) →
    let v := fun t : ℕ => (f.eval (t : ℤ)).toNat
    let block := fun X : ℕ => (Ioc X (2 * X)).filter fun t =>
      (2*t+1).Prime ∧ 1 < v t ∧ v t < (v t).minFac ^ 4
    ∀ B : ℕ, ∃ X : ℕ, B < X ∧ (block X).Nonempty

/-- Incidences with a prime up to the cube root on the surviving inputs. -/
def H2 : Prop := ∀ f : Polynomial ℤ, f.natDegree = 3 → 0 < f.leadingCoeff →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ ell : ℕ, ell.Prime → ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
      (¬ (ell : ℤ) ∣ f.eval t)) →
    let v := fun t : ℕ => (f.eval (t : ℤ)).toNat
    let block := fun X : ℕ => (Ioc X (2 * X)).filter fun t =>
      (2*t+1).Prime ∧ 1 < v t ∧ v t < (v t).minFac ^ 4
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      5 * (∑ t ∈ block X, ((v t).primeFactors.filter fun p => p^3 ≤ v t).card)
        ≤ 2 * (block X).card

/-- Incidences above the cube root through the square root. -/
def H3 : Prop := ∀ f : Polynomial ℤ, f.natDegree = 3 → 0 < f.leadingCoeff →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    (∀ ell : ℕ, ell.Prime → ∃ t : ℤ, (¬ (ell : ℤ) ∣ 2 * t + 1) ∧
      (¬ (ell : ℤ) ∣ f.eval t)) →
    let v := fun t : ℕ => (f.eval (t : ℤ)).toNat
    let block := fun X : ℕ => (Ioc X (2 * X)).filter fun t =>
      (2*t+1).Prime ∧ 1 < v t ∧ v t < (v t).minFac ^ 4
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      2 * (∑ t ∈ block X, ((v t).primeFactors.filter fun p =>
        v t < p^3 ∧ p^2 ≤ v t).card) ≤ (block X).card

private lemma charge (m : ℕ) (hm : 1 < m) :
    1 ≤ (if m.Prime then 1 else 0) +
      (m.primeFactors.filter fun p => p^3 ≤ m).card +
      (m.primeFactors.filter fun p => m < p^3 ∧ p^2 ≤ m).card := by
  by_cases hp : m.Prime
  · rw [if_pos hp]
    omega
  have hf : m.minFac ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩
  rcases le_or_gt (m.minFac ^ 3) m with h | h
  · have hpos : 0 < (m.primeFactors.filter fun p => p^3 ≤ m).card :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨hf, h⟩⟩
    omega
  · have hpos : 0 < (m.primeFactors.filter fun p => m < p^3 ∧ p^2 ≤ m).card :=
      card_pos.mpr ⟨_, mem_filter.mpr ⟨hf, h, Nat.minFac_sq_le_self (by omega) hp⟩⟩
    omega

private lemma tenth (v : ℕ → ℕ) (S : Finset ℕ) (hv : ∀ t ∈ S, 1 < v t)
    (ha : 5 * (∑ t ∈ S, ((v t).primeFactors.filter fun p => p^3 ≤ v t).card)
      ≤ 2 * S.card)
    (hb : 2 * (∑ t ∈ S, ((v t).primeFactors.filter fun p =>
      v t < p^3 ∧ p^2 ≤ v t).card) ≤ S.card) :
    S.card ≤ 10 * (S.filter fun t => (v t).Prime).card := by
  have h := sum_le_sum (s := S) (fun t ht => charge (v t) (hv t ht))
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← sum_filter, sum_const, smul_eq_mul, mul_one] at h
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a185046_R2.H2 := by
  intro h1 h2 h3 f hd hc hi hl B
  obtain ⟨N, ha⟩ := h2 f hd hc hi hl
  obtain ⟨M, hb⟩ := h3 f hd hc hi hl
  obtain ⟨X, hX, hx⟩ := h1 f hd hc hi hl (B + N + M)
  let v := fun t : ℕ => (f.eval (t : ℤ)).toNat
  let S := (Ioc X (2 * X)).filter fun t =>
    (2*t+1).Prime ∧ 1 < v t ∧ v t < (v t).minFac ^ 4
  have h := tenth v S (fun _ ht => (mem_filter.mp ht).2.2.1)
    (ha X (by omega)) (hb X (by omega))
  have hs : 0 < S.card := card_pos.mpr hx
  have hp : 0 < (S.filter fun t => (v t).Prime).card := by omega
  obtain ⟨t, ht⟩ := card_pos.mp hp
  obtain ⟨hts, htp⟩ := mem_filter.mp ht
  obtain ⟨htx, hlin, _⟩ := mem_filter.mp hts
  exact ⟨t, lt_trans (by omega : B < X) (mem_Ioc.mp htx).1, hlin, htp⟩

end OMA.R_oeis_a185046_R2_H2_R1
