import OMAReductions.R_oeis_a349500_R1
import Mathlib

-- Reduction oeis-a349500.R1.H2.R1 of step oeis-a349500.R1.H2
-- Credit: @chinwas

/-!
# Odd harmonic numbers with at least three prime factors, split by shape

The parent step `oeis-a349500.R1.H2` says that an odd harmonic number `n` (Ore: `σ(n) ∣ n τ(n)`)
that is not squarefree has at most two distinct prime factors. This reduction splits it by the
shape of `n`:

* `H1`: `n = p^a q r` with distinct primes `p, q, r` and `a ≥ 2`, that is, three prime factors, two
  of them to the first power;
* `H2`: `n = p^a q^b r^c` with distinct primes `p, q, r`, `a, b ≥ 2` and `c ≥ 1`, that is, three
  prime factors, at least two of them repeated;
* `H3`: `n` has fewer than four distinct prime factors.

`main` derives the parent step. If `n` is not squarefree and has exactly three prime factors, then
some exponent is at least `2`; either it is the only one (`H1`, after reordering the primes) or there
is a second one (`H2`). Otherwise `n` has at least four prime factors, which `H3` excludes.

`H1` is the case that a finite computation settles: `σ(n) ∣ n τ(n)` bounds `p` and `a`, and then `q`
and `r` come from short lists of divisors. `H2` and `H3` remain open. Every odd perfect number is
harmonic and is not squarefree, so `H3` contains the odd perfect number problem.
-/

namespace OMA.R_oeis_a349500_R1_H2_R1

open Finset

/-- No odd `p^a q r`, with distinct primes `p, q, r` and `a ≥ 2`, is harmonic. -/
def H1 : Prop :=
  ∀ p q r a : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a →
    Odd (p ^ a * q * r) → ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q * r)

/-- No odd `p^a q^b r^c`, with distinct primes `p, q, r`, `a, b ≥ 2` and `c ≥ 1`, is harmonic. -/
def H2 : Prop :=
  ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r → 2 ≤ a → 2 ≤ b →
    1 ≤ c → Odd (p ^ a * q ^ b * r ^ c) →
      ¬ OMA.S_oeis_a349500.IsHarmonic (p ^ a * q ^ b * r ^ c)

/-- An odd harmonic number that is not squarefree has fewer than four distinct prime factors. -/
def H3 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a349500.IsHarmonic n → Odd n → ¬ Squarefree n → n.primeFactors.card < 4

section Proof

/-- A number whose prime factors are exactly `x, y, z` is `x^e₁ y^e₂ z^e₃`. -/
theorem eq_three {n x y z : ℕ} (hn : n ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : n.primeFactors = {x, y, z}) :
    n = x ^ n.factorization x * y ^ n.factorization y * z ^ n.factorization z := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, hs, Finset.prod_insert (by simp [hxy, hxz]),
    Finset.prod_insert (by simp [hyz]), Finset.prod_singleton, mul_assoc]

end Proof

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349500_R1.H2 := by
  intro h1 h2 h3 n hn hodd hsq
  have h4 := h3 n hn hodd hsq
  by_contra hge
  have hc : n.primeFactors.card = 3 := by omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.1 hc
  have hn0 : n ≠ 0 := by
    have := hn.1
    omega
  have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have hz : z.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
  have e1 : 1 ≤ n.factorization x :=
    hx.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (by rw [hs]; simp))
  have e2 : 1 ≤ n.factorization y :=
    hy.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (by rw [hs]; simp))
  have e3 : 1 ≤ n.factorization z :=
    hz.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (by rw [hs]; simp))
  -- `n` is not squarefree, so some exponent is at least `2`
  have hbig : 2 ≤ n.factorization x ∨ 2 ≤ n.factorization y ∨ 2 ≤ n.factorization z := by
    by_contra hne
    apply hsq
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · rw [hs] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> omega
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      omega
  have hfac := eq_three hn0 hxy hxz hyz hs
  generalize n.factorization x = a at e1 hbig hfac
  generalize n.factorization y = b at e2 hbig hfac
  generalize n.factorization z = c at e3 hbig hfac
  subst hfac
  rcases Nat.lt_or_ge a 2 with ha | ha <;> rcases Nat.lt_or_ge b 2 with hb | hb <;>
    rcases Nat.lt_or_ge c 2 with hc' | hc'
  · omega
  · -- only `c ≥ 2`
    have e : z ^ c * x * y = x ^ a * y ^ b * z ^ c := by
      rw [show a = 1 by omega, show b = 1 by omega]
      ring
    have := h1 z x y c hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy hc'
    rw [e] at this
    exact this hodd hn
  · -- only `b ≥ 2`
    have e : y ^ b * x * z = x ^ a * y ^ b * z ^ c := by
      rw [show a = 1 by omega, show c = 1 by omega]
      ring
    have := h1 y x z b hy hx hz (Ne.symm hxy) hyz hxz hb
    rw [e] at this
    exact this hodd hn
  · -- `b, c ≥ 2`
    have e : y ^ b * z ^ c * x ^ a = x ^ a * y ^ b * z ^ c := by ring
    have := h2 y z x b c a hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) hb hc' e1
    rw [e] at this
    exact this hodd hn
  · -- only `a ≥ 2`
    have e : x ^ a * y * z = x ^ a * y ^ b * z ^ c := by
      rw [show b = 1 by omega, show c = 1 by omega]
      ring
    have := h1 x y z a hx hy hz hxy hxz hyz ha
    rw [e] at this
    exact this hodd hn
  · -- `a, c ≥ 2`
    have e : x ^ a * z ^ c * y ^ b = x ^ a * y ^ b * z ^ c := by ring
    have := h2 x z y a c b hx hz hy hxz hxy (Ne.symm hyz) ha hc' e2
    rw [e] at this
    exact this hodd hn
  · -- `a, b ≥ 2`
    exact h2 x y z a b c hx hy hz hxy hxz hyz ha hb e3 hodd hn
  · exact h2 x y z a b c hx hy hz hxy hxz hyz ha hb e3 hodd hn

end OMA.R_oeis_a349500_R1_H2_R1
