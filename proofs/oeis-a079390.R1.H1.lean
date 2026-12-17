import OMAReductions.R_oeis_a079390_R1
import Mathlib
open OMA.S_oeis_a079390 in
theorem OMA.solution : OMA.R_oeis_a079390_R1.H1 := by
  intro n hn
  have e (x : ℕ) (h : x % 2 = 0) : x.minFac = 2 := (Nat.minFac_eq_two_iff _).2 (by omega)
  have l (x) (h : 0 < x) := Nat.minFac_le h
  constructor
  · rintro ⟨hp, hq⟩ m hm hmn
    have := hp.eq_two_or_odd
    simp only [a, hp.minFac_eq, hq.minFac_eq, e (n + 1) (by omega)]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [e (2 * k) (by omega), e (2 * k + 2) (by omega)]; nlinarith [l (2 * k + 1) (by omega)]
    · rw [e (2 * k + 1 + 1) (by omega)]; nlinarith [Nat.mul_le_mul (l (2 * k + 1) (by omega)) (l (2 * k + 1 + 2) (by omega))]
  intro h
  by_contra g
  have := h (n - 1) (by omega) (by omega)
  simp only [a, show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, e n (by omega)] at this
  nlinarith [(Nat.minFac_prime (show n - 1 ≠ 1 by omega)).two_le, e (n + 2) (by omega)]
