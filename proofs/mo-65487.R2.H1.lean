import OMAReductions.R_mo_65487_R2
import Mathlib

/-! Step mo-65487.R2.H1: hypothesis H1 of reduction mo-65487.R2
Credit: @nunukim
If `s = p ^ a` with `p ≥ 3` then `2 σ(p ^ k) + 1 ≤ 3 p ^ k`, so `2 σ(s²) < 3 (s² + 1)`. -/

namespace OMA.MO65487H1

open ArithmeticFunction

lemma geom (p : ℕ) (hp : 3 ≤ p) (k : ℕ) :
    2 * ∑ i ∈ Finset.range (k + 1), p ^ i + 1 ≤ 3 * p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [Nat.pow_pos (n := k) (by omega : 0 < p)]

theorem main : ∀ s : ℕ, Odd s → s.primeFactors.card = 1 →
    2 * sigma 1 (s ^ 2) ≠ 3 * (s ^ 2 + 1) := by
  intro s hodd hcard
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff s).1
    ((isPrimePow_iff_card_primeFactors_eq_one).2 hcard)
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with rfl | hpo
    · exact absurd hodd (by
        rw [Nat.not_odd_iff_even]
        exact (Nat.even_pow.2 ⟨even_two, by omega⟩))
    · have := hp.two_le
      rcases hpo with ⟨t, ht⟩
      omega
  rw [← pow_mul, sigma_one_apply_prime_pow hp]
  have := geom p hp3 (a * 2)
  omega

end OMA.MO65487H1

theorem OMA.solution : OMA.R_mo_65487_R2.H1 := OMA.MO65487H1.main
