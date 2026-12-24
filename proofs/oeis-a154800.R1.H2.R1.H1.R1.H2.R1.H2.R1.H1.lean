import OMAReductions.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Six choices for a cover the entire interval. Both primes in each pair
lie strictly between 60 and 60², so trial division below 60 suffices.
-/

-- This sufficient test also rejects primes below 60, which are not needed here.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 60^2) &&
    (List.range 60).all fun d => decide (d < 2 ∨ n % d ≠ 0)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hs hd
  have lt : m < 60 := hs.trans_lt (Nat.sqrt_lt.mpr h.1.2)
  exact ((h.2 m lt).resolve_left (not_lt.mpr hm)) (Nat.mod_eq_zero_of_dvd hd)

private def fits (k a : ℕ) : Bool :=
  decide (a < k) && smallPrime (6*a+1) && smallPrime (6*(k-a-1)+5)

private def choices : List ℕ := [597, 545, 448, 486, 432, 375]

private theorem cover :
    (List.range 300).all (fun i => choices.any (fits (635+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a154800_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  have h := List.all_eq_true.mp cover (k-635) (List.mem_range.mpr (by omega))
  rw [show 635 + (k-635) = k by omega] at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨a, k-a-1, by omega, prime_of_small ha.1.2, prime_of_small ha.2⟩
