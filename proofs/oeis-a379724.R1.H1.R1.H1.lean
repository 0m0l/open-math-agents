import OMAReductions.R_oeis_a379724_R1_H1_R1
import Mathlib

/-!
Let `σ(k) = 2k - 1` with at most two prime factors; write `(p - 1) σ(p^a) = p^(a+1) - 1`.
* `k = p^a`: then `(p - 2)(p^a - 1) = 0`, so `p = 2`.
* `k = p^a q^b`, `p < q`: multiplicativity gives `(p-1)(q-1)(2PQ - 1) = (pP - 1)(qQ - 1)` with
  `P = p^a`, `Q = q^b`. For `p = 2` this is `(Q - 1)(q - 2P) = 0`, impossible for odd `q`. For
  `p ≥ 3`, `q ≥ 5` one has `2(p-1)(q-1) ≥ pq + 1`, and the left side exceeds the right.
-/

namespace Q25A379724

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `(p - 1) σ(p^a) = p^(a+1) - 1`, over `ℤ`. -/
theorem geom (p a : ℕ) (hp : p.Prime) :
    ((σ 1 (p ^ a) : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  exact geom_sum_mul _ _

theorem one_prime {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : σ 1 (p ^ a) = 2 * p ^ a - 1) : p = 2 := by
  have g := geom p a hp
  have h1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  have h2 : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hz : ((σ 1 (p ^ a) : ℕ) : ℤ) = 2 * (p : ℤ) ^ a - 1 := by rw [h]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * p ^ a)]; ring
  rw [hz, pow_succ] at g
  have key : ((p : ℤ) - 2) * ((p : ℤ) ^ a - 1) = 0 := by linear_combination g
  rcases mul_eq_zero.mp key with h3 | h3
  · omega
  · have : ((p : ℤ) ^ a) = 1 := by linarith
    have h4 : (p : ℤ) ≤ (p : ℤ) ^ a := by exact_mod_cast h2
    have := hp.two_le
    omega

theorem two_primes {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : σ 1 (p ^ a) * σ 1 (q ^ b) = 2 * (p ^ a * q ^ b) - 1) : False := by
  have gp := geom p a hp
  have gq := geom q b hq
  set P := p ^ a with hP
  set Q := q ^ b with hQ
  have hPp : p ≤ P := Nat.le_self_pow (by omega) p
  have hQq : q ≤ Q := Nat.le_self_pow (by omega) q
  have h2 := hp.two_le
  have hPQ : 1 ≤ P * Q := Nat.mul_pos (by omega) (by omega)
  have hz : ((σ 1 P : ℕ) : ℤ) * ((σ 1 Q : ℕ) : ℤ) = 2 * (P : ℤ) * Q - 1 := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Nat.cast_mul] at this
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  have hPz' : (P : ℤ) = (p : ℤ) ^ a := by rw [hP]; push_cast; ring
  have hQz' : (Q : ℤ) = (q : ℤ) ^ b := by rw [hQ]; push_cast; ring
  have gp' : ((σ 1 P : ℕ) : ℤ) * ((p : ℤ) - 1) = p * P - 1 := by rw [gp, hPz', pow_succ]; ring
  have gq' : ((σ 1 Q : ℕ) : ℤ) * ((q : ℤ) - 1) = q * Q - 1 := by rw [gq, hQz', pow_succ]; ring
  have E : ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (P : ℤ) * Q - 1) = (p * P - 1) * (q * Q - 1) := by
    linear_combination (-((p : ℤ) - 1) * ((q : ℤ) - 1)) * hz +
      (((σ 1 P : ℕ) : ℤ) * ((p : ℤ) - 1)) * gq' + ((q : ℤ) * Q - 1) * gp'
  have hPz : (p : ℤ) ≤ P := by exact_mod_cast hPp
  have hQz : (q : ℤ) ≤ Q := by exact_mod_cast hQq
  have hpz : (2 : ℤ) ≤ p := by exact_mod_cast h2
  have hpqz : (p : ℤ) < q := by exact_mod_cast hpq
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · -- p = 2: then q = 2 P, impossible for an odd prime q
    have hp2 : p = 2 := by omega
    subst hp2
    have hq2 : q ≠ 2 := by omega
    have hqo : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left hq2
    have key : ((Q : ℤ) - 1) * ((q : ℤ) - 2 * P) = 0 := by
      push_cast at E
      linear_combination E
    rcases mul_eq_zero.mp key with h3 | h3
    · omega
    · have : (q : ℤ) = 2 * P := by linarith
      have : q = 2 * P := by exact_mod_cast this
      omega
  · have hq5 : (5 : ℤ) ≤ q := by
      have : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
      have : (4 : ℕ) ≤ q := by omega
      have : (5 : ℕ) ≤ q := by omega
      exact_mod_cast this
    have hp3z : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    have hc : 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) ≥ p * q + 1 := by nlinarith
    have hPQ' : (p : ℤ) * q ≤ P * Q := mul_le_mul hPz hQz (by linarith) (by linarith)
    have hPQ0 : (0 : ℤ) < P * Q := by nlinarith
    have h3 : (2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) - (p * q + 1)) * (P * Q) ≥ 0 :=
      mul_nonneg (by linarith) hPQ0.le
    nlinarith

theorem h1 : ∀ k : ℕ, 2 ≤ k → k.primeFactors.card ≤ 2 →
    OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q := by
  intro k hk hc hs
  have hs' : σ 1 k = 2 * k - 1 := by
    rw [sigma_one_apply]; exact hs
  have hk0 : k ≠ 0 := by omega
  have hprod : k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk0]
    rfl
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hc1 : 1 ≤ k.primeFactors.card := Finset.card_pos.mpr hne
  have pos : ∀ p ∈ k.primeFactors, 1 ≤ k.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  rcases (show k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 by omega) with h1 | h2
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ k.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    rw [hp, Finset.prod_singleton] at hprod
    rw [hprod] at hs'
    have := one_prime hpp (pos p hpm) hs'
    subst this
    exact ⟨_, hprod⟩
  · obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.mp h2
    have hxm : x ∈ k.primeFactors := by rw [hxy']; simp
    have hym : y ∈ k.primeFactors := by rw [hxy']; simp
    have hxp := Nat.prime_of_mem_primeFactors hxm
    have hyp := Nat.prime_of_mem_primeFactors hym
    rw [hxy', Finset.prod_pair hxy] at hprod
    have hcop : Nat.Coprime (x ^ k.factorization x) (y ^ k.factorization y) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hxp hyp).2 hxy)
    rw [hprod, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs'
    exfalso
    rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
    · exact two_primes hxp hyp hlt (pos x hxm) (pos y hym) hs'
    · rw [mul_comm, mul_comm (x ^ _)] at hs'
      exact two_primes hyp hxp hlt (pos y hym) (pos x hxm) hs'

end Q25A379724

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := Q25A379724.h1
