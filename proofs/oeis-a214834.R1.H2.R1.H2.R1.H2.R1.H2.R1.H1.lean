import OMAReductions.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
For each k from 651 to 950, one of eleven choices for i gives the
required pair with j = k - i - 1. Both primes lie between 64 and 64².
-/

-- Every possible proper factor up to the square root divides 64!.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 64^2 ∧ Nat.gcd n (Nat.factorial 64) = 1)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hd
  have lt : m < 64 := hs.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) lt.le)
  rw [h.2.2, Nat.dvd_one] at dv
  omega

private def fits (k a : ℕ) : Bool :=
  decide (a < k) && smallPrime (4*a+3) && smallPrime (4*(k-a-1)+3)

private def choices : List ℕ := [544, 566, 535, 560, 382, 584, 362, 247, 40, 455, 31]

private theorem cover :
    (List.range 300).all (fun i => choices.any (fits (651+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a214834_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi _
  have h := List.all_eq_true.mp cover (k-651) (List.mem_range.mpr (by omega))
  rw [show 651 + (k-651) = k by omega] at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨a, k-a-1, by omega, prime_of_small ha.1.2, prime_of_small ha.2⟩
