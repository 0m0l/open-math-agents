import OMAReductions.R_oeis_a064807_R1_H1_R1_H3_R1
import Mathlib

/-!
Parity. If every prime exponent of `m` were even, `m` would be a square (`isSquare_of_even_exps`),
but squares are `0` or `1` mod `3` while `m ≡ 2 (mod 3)`. So some prime `p ∣ m` has odd exponent
`e`; `p` is odd because `m` is. By multiplicativity `σ(m) = σ(p^e) σ(m / p^e)`, and
`σ(p^e) = 1 + p + ⋯ + p^e` is a sum of `e + 1` (an even number of) odd terms, hence even
(`even_geom`). So `σ(m)` is even, while `3m` is odd.
-/

namespace OMA.A064807SigmaAux

open ArithmeticFunction

/-- If every prime exponent of `m ≠ 0` is even, then `m` is a square. -/
theorem isSquare_of_even_exps (m : ℕ) (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, Even (m.factorization p)) : IsSquare m := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_add]
  congr 1
  obtain ⟨k, hk⟩ := h p hp
  omega

/-- The sum `1 + p + ⋯ + p^e` is even for odd `p` and odd `e`. -/
theorem even_geom (p e : ℕ) (hp : Odd p) (he : Odd e) : Even (∑ k ∈ Finset.range (e + 1), p ^ k) := by
  rw [Nat.even_iff, Finset.sum_nat_mod]
  have h1 : ∀ k ∈ Finset.range (e + 1), p ^ k % 2 = 1 := by
    intro k _
    simp [Nat.pow_mod, Nat.odd_iff.mp hp]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  obtain ⟨k, hk⟩ := he
  omega

theorem sigma_ne (m : ℕ) (hm0 : 0 < m) (hodd : Odd m) (h3 : m % 3 = 2) : sigma 1 m ≠ 3 * m := by
  have hm : m ≠ 0 := hm0.ne'
  -- some prime divides `m` to an odd power
  obtain ⟨p, hp, hpe⟩ : ∃ p ∈ m.primeFactors, ¬ Even (m.factorization p) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ := isSquare_of_even_exps m hm hcon
    have : (r * r) % 3 = 2 := hr ▸ h3
    have hr3 : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases hr3 with h | h | h <;> simp [Nat.mul_mod, h] at this
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpodd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  set e := m.factorization p with he
  have heodd : Odd e := Nat.not_even_iff_odd.mp hpe
  have hsplit : m = p ^ e * (m / p ^ e) := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hcop : Nat.Coprime (p ^ e) (m / p ^ e) :=
    (Nat.coprime_ordCompl hpp hm).pow_left e
  have hsig : sigma 1 m = sigma 1 (p ^ e) * sigma 1 (m / p ^ e) := by
    conv_lhs => rw [hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have heven : Even (sigma 1 m) := by
    rw [hsig, sigma_one_apply_prime_pow hpp]
    exact (even_geom p e hpodd heodd).mul_right _
  intro hcontra
  rw [hcontra] at heven
  have : Odd (3 * m) := Odd.mul (by decide) hodd
  exact (Nat.not_even_iff_odd.mpr this) heven

end OMA.A064807SigmaAux

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a064807_R1_H1_R1_H3_R1.H1 := by
  intro m hm0 hodd h3
  exact OMA.A064807SigmaAux.sigma_ne m hm0 hodd h3
