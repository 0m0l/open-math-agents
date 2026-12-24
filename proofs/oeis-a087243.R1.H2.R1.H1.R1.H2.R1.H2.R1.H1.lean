import OMAReductions.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
Eight possible starting primes suffice to cover all 300 differences.
Both endpoints are below 70², so testing divisors below 70 suffices.
-/

-- This sufficient test also rejects primes below 70, so all starts exceed 70.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 70^2) &&
    (List.range 70).all fun d => decide (d < 2 ∨ n % d ≠ 0)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro m hm hs hd
  have lt : m < 70 := hs.trans_lt (Nat.sqrt_lt.mpr h.1.2)
  exact ((h.2 m lt).resolve_left (not_lt.mpr hm)) (Nat.mod_eq_zero_of_dvd hd)

private def pairAt (k p : ℕ) : Bool :=
  decide (p % 6 = 1 ∨ p % 6 = 5) && smallPrime p && smallPrime (p + 6*k)

private def starts : List ℕ := [193, 241, 197, 229, 293, 137, 89, 149]

private theorem cover :
    (List.range 300).all (fun i => starts.any (pairAt (467+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  have h := List.all_eq_true.mp cover (k-467) (List.mem_range.mpr (by omega))
  rw [show 467 + (k-467) = k by omega] at h
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  simp only [pairAt, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨p / 6, p % 6, hp.1.1, ?_, ?_⟩
  · rw [show 6 * (p / 6) + p % 6 = p by omega]
    exact prime_of_small hp.1.2
  · rw [show 6 * (p / 6 + k) + p % 6 = p + 6*k by omega]
    exact prime_of_small hp.2
