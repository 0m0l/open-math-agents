import OMAStatements.S_oeis_a053624
import Mathlib

open OMA.S_oeis_a053624

theorem OMA.solution : type_of% @OMA.S_oeis_a053624.main := by
  intro n ⟨o, r⟩ h1 h3 h9
  have := Nat.odd_iff.mp o
  by_cases f : 5 ∣ n
  · omega
  have P (p : ℕ) (h : p.Prime) : p.divisors.card = 2 := by rw [h.divisors, Finset.card_pair h.one_lt.ne]
  have Q := P 5 Nat.prime_five
  obtain ⟨_ | _ | _ | b, rfl⟩ : ∃ a, n = 3 ^ a := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd o.pos.ne' (by
    rintro d h ⟨k, rfl⟩
    rw [Nat.prime_five.dvd_mul, not_or] at f
    obtain ⟨u, v⟩ := Nat.odd_mul.mp o
    have := Nat.odd_iff.mp u
    by_contra
    have := (Nat.divisors_mul d k ▸ r (5 * k) (Nat.odd_mul.2 ⟨by decide, v⟩)
      (Nat.mul_lt_mul_of_pos_right (by have := h.two_le; omega) v.pos)).trans_le Finset.card_mul_le
    rw [Nat.Coprime.card_divisors_mul (Nat.prime_five.coprime_iff_not_dvd.2 f.2), P d h, Q] at this
    omega)⟩
  iterate 3 simp_all
  have := r (3 ^ (b + 1) * 5) ((Odd.pow (by decide)).mul (by decide)) (by have : 0 < 3 ^ b := (by positivity); ring_nf; omega)
  rw [Nat.Coprime.card_divisors_mul (.pow_left _ (by decide)), Q] at this
  simp [Nat.divisors_prime_pow Nat.prime_three] at this <;> omega
