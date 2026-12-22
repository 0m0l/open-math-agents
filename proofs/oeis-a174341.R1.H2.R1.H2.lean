import OMAReductions.R_oeis_a174341_R1_H2_R1
import Mathlib

/-!
From Mathlib's von Staudt–Clausen theorem, `B_n + ∑_{q ∈ P} 1/q` is an integer, where `P` is the set
of primes `q` with `q - 1 ∣ n`. Multiplying by `∏_{q ∈ P} q` shows that the denominator of `B_n`
divides that product, so each prime divisor of the denominator lies in `P`. For such a prime `p`,
multiplying `B_n + 1/p` by `∏_{q ∈ P, q ≠ p} q` gives an integer, so `p ∣ num + d` when the
denominator is `p * d`.
-/

open Finset

namespace Q25VSC

theorem prod_mul_sum_inv (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q ≠ 0) :
    ∃ m : ℕ, ((∏ q ∈ Q, (q : ℚ)) * ∑ q ∈ Q, (1 : ℚ) / q) = m := by
  refine ⟨∑ q ∈ Q, ∏ r ∈ Q.erase q, r, ?_⟩
  rw [mul_sum]; push_cast
  apply sum_congr rfl; intro q hq
  rw [← mul_prod_erase Q (fun r => (r : ℚ)) hq]
  have : (q : ℚ) ≠ 0 := by exact_mod_cast hQ q hq
  field_simp

/-- The von Staudt–Clausen primes for index `n`. -/
abbrev P (n : ℕ) : Finset ℕ := (range (n + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ n

theorem vsc (n : ℕ) (hn : Even n) : ∃ z : ℤ, (z : ℚ) = bernoulli' n + ∑ q ∈ P n, (1 : ℚ) / q := by
  obtain ⟨k, rfl⟩ := hn
  rw [← two_mul]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  refine ⟨z, ?_⟩
  rw [hz]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [P]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]

theorem den_dvd_of_mul (x : ℚ) (D : ℕ) (hD : D ≠ 0) (w : ℤ) (h : (D : ℚ) * x = w) :
    (x.den : ℤ) ∣ D := by
  have hx : x = (w : ℚ) / (D : ℚ) := by
    field_simp; linarith
  have := Rat.den_dvd w D
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  rwa [← hx] at this

theorem mem_P {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : (p - 1) ∣ n) : p ∈ P n := by
  simp only [mem_filter, mem_range]
  refine ⟨?_, hp, hd⟩
  have := Nat.le_of_dvd hn hd
  omega

theorem h1 : ∀ n p : ℕ, 0 < n → Even n → p.Prime → p ∣ (bernoulli' n).den → (p - 1) ∣ n := by
  intro n p hn he hp hdvd
  obtain ⟨z, hz⟩ := vsc n he
  have hne : ∀ q ∈ P n, q ≠ 0 := fun q hq => (mem_filter.mp hq).2.1.ne_zero
  obtain ⟨m, hm⟩ := prod_mul_sum_inv (P n) hne
  set D := ∏ q ∈ P n, q with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.mpr hne
  have key : (D : ℚ) * bernoulli' n = ((D : ℤ) * z - m : ℤ) := by
    push_cast
    rw [hz, mul_add, hD]; push_cast; rw [hm]; ring
  have h2 := den_dvd_of_mul _ D hD0 _ key
  have h3 : p ∣ D := Nat.dvd_trans hdvd (Int.natCast_dvd_natCast.mp h2)
  rw [hD] at h3
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h3
  have hq' := mem_filter.mp hq
  rw [(Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hpq]
  exact hq'.2.2

theorem h2 : ∀ n p : ℕ, 0 < n → Even n → p.Prime → ∀ d : ℤ,
    ((bernoulli' n).den : ℤ) = (p : ℤ) * d → (p : ℤ) ∣ (bernoulli' n).num + d := by
  intro n p hn he hp d hden
  have hpd : p ∣ (bernoulli' n).den := by
    have : (p : ℤ) ∣ (bernoulli' n).den := ⟨d, hden⟩
    exact_mod_cast this
  have hpP : p ∈ P n := mem_P hn hp (h1 n p hn he hp hpd)
  obtain ⟨z, hz⟩ := vsc n he
  set Q := (P n).erase p with hQ
  have hne : ∀ q ∈ Q, q ≠ 0 := fun q hq =>
    (mem_filter.mp (mem_of_mem_erase hq)).2.1.ne_zero
  obtain ⟨m, hm⟩ := prod_mul_sum_inv Q hne
  set D := ∏ q ∈ Q, q with hD
  have hsplit : ∑ q ∈ P n, (1 : ℚ) / q = 1 / p + ∑ q ∈ Q, (1 : ℚ) / q :=
    (add_sum_erase _ _ hpP).symm
  have hd0 : d ≠ 0 := by
    rintro rfl; have := (bernoulli' n).den_pos; omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hB : bernoulli' n = ((bernoulli' n).num : ℚ) / ((p : ℚ) * d) := by
    conv_lhs => rw [← Rat.num_div_den (bernoulli' n)]
    congr 1; exact_mod_cast hden
  -- D * (num + d) = (D z - m) * p * d
  have key : ((D : ℤ) * ((bernoulli' n).num + d) : ℤ) = ((D : ℤ) * z - m) * p * d := by
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    have e1 : (D : ℚ) * (bernoulli' n + 1 / p) = ((D : ℤ) * z - m : ℤ) := by
      push_cast; rw [hz, hsplit, hD]; push_cast; rw [← hm]; ring
    rw [hB] at e1
    have e2 : (D : ℚ) * (((bernoulli' n).num : ℚ) + d) = (((D : ℤ) * z - m : ℤ) : ℚ) * p * d := by
      rw [← e1]; field_simp
    exact_mod_cast e2
  have hdiv : (p : ℤ) ∣ (D : ℤ) * ((bernoulli' n).num + d) :=
    ⟨((D : ℤ) * z - m) * d, by rw [key]; ring⟩
  rcases (Int.Prime.dvd_mul' hp hdiv) with h | h
  · exfalso
    have h' : p ∣ D := by exact_mod_cast h
    rw [hD] at h'
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h'
    have hq' := mem_filter.mp (mem_of_mem_erase hq)
    exact (ne_of_mem_erase hq) ((Nat.prime_dvd_prime_iff_eq hp hq'.2.1).mp hpq).symm
  · exact h

end Q25VSC

theorem OMA.solution : OMA.R_oeis_a174341_R1_H2_R1.H2 := Q25VSC.h2
