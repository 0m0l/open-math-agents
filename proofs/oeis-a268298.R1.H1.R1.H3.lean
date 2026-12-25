import OMAReductions.R_oeis_a268298_R1_H1_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators

-- Each Euler factor of the divisor sum is at most twice the corresponding
-- prime power, even though the full divisor sum can exceed twice its input.
private lemma sigma_factor_bounds (q : ℕ) (hq : q.Prime) (e : ℕ) :
    0 < ∑ j ∈ range (e+1), q^j ∧ (∑ j ∈ range (e+1), q^j) ≤ 2*q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ]
    have h : 2 * q^e ≤ q^(e+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hq.two_le
    omega

private theorem sigmaUnit (p L : ℕ) (hp : p.Prime) (hL : 0 < L) (hlt : 2*L < p) :
    ¬ p ∣ ∑ t ∈ L.divisors, t := by
  rw [Nat.sum_divisors hL.ne', hp.prime.dvd_finsetProd_iff]
  rintro ⟨q, hq, hd⟩
  obtain ⟨hpos, hub⟩ := sigma_factor_bounds q (Nat.prime_of_mem_primeFactors hq) (L.factorization q)
  have hpow : q^(L.factorization q) ≤ L := Nat.le_of_dvd hL (Nat.ordProj_dvd L q)
  exact hlt.not_ge ((Nat.le_of_dvd hpos hd).trans (hub.trans (Nat.mul_le_mul_left 2 hpow)))

theorem OMA.solution : OMA.R_oeis_a268298_R1_H1_R1.H3 :=
  sigmaUnit
