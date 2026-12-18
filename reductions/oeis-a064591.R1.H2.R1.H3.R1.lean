import OMAReductions.R_oeis_a064591_R1_H2_R1
import Mathlib

-- Reduction target: https://lefttosolve.com/p/oeis-a064591.R1.H2.R1.H3
-- The split is by divisibility by four. Both cases retain the restriction on primes of exponent one.

-- Credit: @TheBeems
/-!
# Parity restrictions on the nonunitary divisor sum

When four divides a possible solution, the block belonging to two has
sum `2*σ(n/4)`. An odd repeated prime supplies an additional positive
divisor outside that block, making `n/4` strictly deficient.

Each prime `p` that divides a possible solution exactly once divides
every quotient in the inclusion-exclusion sum exactly once. Its
divisor sum contributes `p+1`, which must then divide the solution.
For `n` two modulo four this first forces divisibility by three, and
forces its exponent to be at least two because `3+1` cannot divide `n`.
-/

namespace OMA.R_oeis_a064591_R1_H2_R1_H3_R1

open Finset ArithmeticFunction OMA.S_oeis_a064591
open OMA.R_oeis_a064591_R1_H2_R1

private theorem repeated_odd_prime {n : ℕ}
    (h : 3 ≤ (n.primeFactors.filter (fun p => p*p ∣ n)).card) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q*q ∣ n := by
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  have hex : ∃ q ∈ S, q ≠ 2 := by
    by_contra hno
    push_neg at hno
    have hsub : S ⊆ ({2} : Finset ℕ) := by
      intro q hq
      exact Finset.mem_singleton.mpr (hno q hq)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    change 3 ≤ S.card at h
    omega
  obtain ⟨q,hq,hq₂⟩ := hex
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp (show q ∈ n.primeFactors.filter (fun p => p*p ∣ n) from hq)
  exact ⟨q,Nat.prime_of_mem_primeFactors hf,hq₂,hs⟩

private theorem fourth_deficient {n : ℕ} (hn : 0 < n) (hfour : 4 ∣ n)
    (hcard : 3 ≤ (n.primeFactors.filter (fun p => p*p ∣ n)).card)
    (hs : nonunitarySigma n = n) : sigma 1 (n/4) < 2*(n/4) := by
  obtain ⟨q,hq,hq₂,hqSquare⟩ := repeated_odd_prime hcard
  have hdiv : 4*(n/4) = n := Nat.mul_div_cancel' hfour
  have hm : 0 < n/4 := by omega
  have hqSquare' : q*q ∣ 4*(n/4) := hdiv.symm ▸ hqSquare
  have hle := extra_odd_prime hm hq hq₂ hqSquare'
  rw [hdiv, hs] at hle
  have hqpos := hq.pos
  omega

private theorem exact_factor_quotient {n r p : ℕ} (hp : p.Prime) (hpd : p ∣ n)
    (hps : ¬ p*p ∣ n) (hd : r*r ∣ n) : p ∣ n/(r*r) ∧ ¬ p*p ∣ n/(r*r) := by
  have hr : ¬ p ∣ r := by
    intro h
    exact hps ((Nat.mul_dvd_mul h h).trans hd)
  have hrSquare : ¬ p ∣ r*r := fun h => hr ((hp.dvd_mul.mp h).elim id id)
  have hn := Nat.mul_div_cancel' hd
  have hd' : p ∣ (r*r)*(n/(r*r)) := hn.symm ▸ hpd
  refine ⟨(hp.dvd_mul.mp hd').resolve_left hrSquare, ?_⟩
  intro h
  apply hps
  rw [← hn]
  exact dvd_mul_of_dvd_right h (r*r)

private theorem successor_dvd_sigma {n p : ℕ} (hp : p.Prime) (hpd : p ∣ n)
    (hps : ¬ p*p ∣ n) : p+1 ∣ sigma 1 n := by
  obtain ⟨a,ha⟩ := hpd
  have hnot : ¬ p ∣ a := by
    intro h
    have hmul := Nat.mul_dvd_mul_left p h
    exact hps (ha.symm ▸ hmul)
  have hc : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hnot
  rw [ha, isMultiplicative_sigma.map_mul_of_coprime hc, prime_sigma hp]
  exact dvd_mul_of_dvd_left (dvd_refl _) _

private theorem successor_dvd_inclusion {n p : ℕ} (hp : p.Prime) (hpd : p ∣ n)
    (hps : ¬ p*p ∣ n) :
    let S := n.primeFactors.filter (fun p => p*p ∣ n)
    ((p+1 : ℕ) : ℤ) ∣ ∑ T : S.powerset.filter (·.Nonempty),
      let r := ∏ p ∈ T.1,p
      (-1:ℤ)^(T.1.card+1) * (r*sigma 1 (n/(r*r)) : ℕ) := by
  dsimp only
  apply Finset.dvd_sum
  intro T _
  let S := n.primeFactors.filter (fun p => p*p ∣ n)
  let r := ∏ p ∈ T.1,p
  have hsub : T.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp T.2).1
  have hprimes : ∀ p ∈ T.1, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsub hp)).1
  have hsquares : ∀ p ∈ T.1, p*p ∣ n := fun p hp => (Finset.mem_filter.mp (hsub hp)).2
  have hd : r*r ∣ n := product_of_squares hprimes hsquares
  obtain ⟨he,hne⟩ := exact_factor_quotient hp hpd hps hd
  have hdiv : p+1 ∣ r*sigma 1 (n/(r*r)) := dvd_mul_of_dvd_right (successor_dvd_sigma hp he hne) r
  have hcast : ((p+1 : ℕ) : ℤ) ∣ ((r*sigma 1 (n/(r*r)) : ℕ) : ℤ) := by exact_mod_cast hdiv
  exact dvd_mul_of_dvd_right hcast _

/-- A multiple of four would have a strictly deficient quarter. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let S := n.primeFactors.filter (fun p => p*p ∣ n)
    3 ≤ S.card → (Even n ∨ IsSquare n) → 2*n ≤ sigma 1 n →
    (∀ p q m : ℕ, p.Prime → q.Prime → p < q → 0 < m → n=(p*q)*(p*q)*m →
      p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m) ≤ n + p*q*sigma 1 m) →
    4 ∣ n → sigma 1 (n/4) < 2*(n/4) →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬ p*p ∣ n → p+1 ∣ n) →
    (∑ T : S.powerset.filter (·.Nonempty),
      let r := ∏ p ∈ T.1,p
      (-1:ℤ)^(T.1.card+1) * (r*sigma 1 (n/(r*r)) : ℕ)) ≠ (n:ℤ)

/-- A solution outside the multiples of four is odd or divisible by eighteen. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let S := n.primeFactors.filter (fun p => p*p ∣ n)
    3 ≤ S.card → (Even n ∨ IsSquare n) → 2*n ≤ sigma 1 n →
    (∀ p q m : ℕ, p.Prime → q.Prime → p < q → 0 < m → n=(p*q)*(p*q)*m →
      p*sigma 1 (q*q*m) + q*sigma 1 (p*p*m) ≤ n + p*q*sigma 1 m) →
    ¬ 4 ∣ n → (Even n → 18 ∣ n) →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬ p*p ∣ n → p+1 ∣ n) →
    (∑ T : S.powerset.filter (·.Nonempty),
      let r := ∏ p ∈ T.1,p
      (-1:ℤ)^(T.1.card+1) * (r*sigma 1 (n/(r*r)) : ℕ)) ≠ (n:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H2_R1.H3 := by
  intro h1 h2 n hn
  dsimp only
  intro hcard hpar habun hpairs he
  have hsucc : ∀ p : ℕ, p.Prime → p ∣ n → ¬ p*p ∣ n → p+1 ∣ n := by
    intro p hp hpd hps
    have hd := successor_dvd_inclusion hp hpd hps
    dsimp only at hd
    rw [he] at hd
    exact_mod_cast hd
  by_cases hfour : 4 ∣ n
  · have hs : nonunitarySigma n = n := by
      have h := (inclusion_formula hn).trans he
      exact_mod_cast h
    exact h1 n hn hcard hpar habun hpairs hfour (fourth_deficient hn hfour hcard hs) hsucc he
  · have heighteen : Even n → 18 ∣ n := by
      intro hEven
      have hTwo : 2 ∣ n := even_iff_two_dvd.mp hEven
      have hThree : 3 ∣ n := hsucc 2 Nat.prime_two hTwo hfour
      have hNine : 9 ∣ n := by
        by_contra hnot
        exact hfour (hsucc 3 (by decide) hThree hnot)
      exact (show Nat.Coprime 2 9 by decide).mul_dvd_of_dvd_of_dvd hTwo hNine
    exact h2 n hn hcard hpar habun hpairs hfour heighteen hsucc he

end OMA.R_oeis_a064591_R1_H2_R1_H3_R1
