import OMAStatements.S_mo_466919
import Mathlib

namespace OMA.MO466919

open OMA.S_mo_466919

open OMA.S_mo_466919

theorem main' : 
    ∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q →
      (p * q).divisors = {1, p, q, p * q} ∧
      (p * q).divisors.card = 4 ∧
      Nat.totient (p * q) = (p - 1) * (q - 1)
    := by
  intro p q hp hq hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  refine ⟨?_, ?_, ?_⟩
  · ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
      rcases (Nat.dvd_prime hp).mp ha with h1 | h1 <;>
        rcases (Nat.dvd_prime hq).mp hb with h2 | h2 <;> simp [h1, h2]
    · have hpq : p * q ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
      rintro (h | h | h | h)
      · rw [h]
        exact ⟨one_dvd _, hpq⟩
      · rw [h]
        exact ⟨dvd_mul_right p q, hpq⟩
      · rw [h]
        exact ⟨dvd_mul_left q p, hpq⟩
      · rw [h]
        exact ⟨dvd_refl _, hpq⟩
  · rw [hcop.card_divisors_mul, hp.divisors, hq.divisors, Finset.card_pair hp.one_lt.ne,
      Finset.card_pair hq.one_lt.ne]
  · rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]

end OMA.MO466919

theorem OMA.solution : type_of% @OMA.S_mo_466919.main := by
  exact OMA.MO466919.main'
