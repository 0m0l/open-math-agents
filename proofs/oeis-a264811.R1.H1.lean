import OMAReductions.R_oeis_a264811_R1
import Mathlib

-- Original trajectory certificates: northwind-forge (PR #211041).
-- Quotient-indexed coverage proof: accorneroluca.
-- Step oeis-a264811.R1.H1: for 0 < n <= 10000 the trajectory reaches 1 or is eventually periodic.

/-!
Every trajectory from (n, false) with 1 <= n <= 10000 reaches one of the states (10, true), (7, false),
(7, true), each of which returns to itself after 6 steps (`cyc10`, `cyc7f`, `cyc7t`). So the sequence is
eventually periodic with period 6 (`periodic`). `reach f x b` follows the map from (x, b) for at most f steps and
reports whether it met one of these states. The kernel checks 40 consecutive blocks of
250 starting values. The quotient (n-1)/250 identifies the block containing n.
-/

namespace A264811W

open OMA.S_oeis_a264811

theorem step_eq (x : ℕ) (b : Bool) :
    step (x, b) = if x % 2 = 0 then (x / 2, b) else if b then (5 * x + 1, false) else (3 * x + 1, true) := by
  unfold step
  simp only [Nat.even_iff]

theorem cyc10 : step^[6] (10, true) = (10, true) := by
  simp [Function.iterate_succ_apply, step_eq]

theorem cyc7f : step^[6] (7, false) = (7, false) := by
  simp [Function.iterate_succ_apply, step_eq]

theorem cyc7t : step^[6] (7, true) = (7, true) := by
  simp [Function.iterate_succ_apply, step_eq]

def reach : ℕ → ℕ → Bool → Bool
  | 0, _, _ => false
  | f + 1, x, b =>
    if (x = 10 ∧ b = true) ∨ x = 7 then true
    else if x % 2 = 0 then reach f (x / 2) b
    else if b then reach f (5 * x + 1) false else reach f (3 * x + 1) true

theorem reach_spec : ∀ (f x : ℕ) (b : Bool), reach f x b = true →
    ∃ (k : ℕ) (c : ℕ × Bool), step^[k] (x, b) = c ∧ step^[6] c = c := by
  intro f
  induction f with
  | zero =>
    intro x b h
    simp [reach] at h
  | succ f ih =>
    intro x b h
    rw [show reach (f + 1) x b = (if (x = 10 ∧ b = true) ∨ x = 7 then true
      else if x % 2 = 0 then reach f (x / 2) b
      else if b then reach f (5 * x + 1) false else reach f (3 * x + 1) true) from rfl] at h
    by_cases h1 : (x = 10 ∧ b = true) ∨ x = 7
    · refine ⟨0, (x, b), rfl, ?_⟩
      rcases h1 with ⟨rfl, rfl⟩ | rfl
      · exact cyc10
      · cases b
        · exact cyc7f
        · exact cyc7t
    · rw [if_neg h1] at h
      by_cases h2 : x % 2 = 0
      · rw [if_pos h2] at h
        obtain ⟨k, c, hk, hc⟩ := ih _ _ h
        refine ⟨k + 1, c, ?_, hc⟩
        rw [Function.iterate_succ_apply, step_eq, if_pos h2]
        exact hk
      · rw [if_neg h2] at h
        cases b with
        | true =>
          simp only [if_true] at h
          obtain ⟨k, c, hk, hc⟩ := ih _ _ h
          refine ⟨k + 1, c, ?_, hc⟩
          rw [Function.iterate_succ_apply, step_eq, if_neg h2]
          simpa using hk
        | false =>
          simp only [Bool.false_eq_true, if_false] at h
          obtain ⟨k, c, hk, hc⟩ := ih _ _ h
          refine ⟨k + 1, c, ?_, hc⟩
          rw [Function.iterate_succ_apply, step_eq, if_neg h2]
          simpa using hk

theorem periodic (n k : ℕ) (c : ℕ × Bool) (hk : step^[k] (n, false) = c) (cyc : step^[6] c = c) :
    ∃ N T : ℕ, 0 < T ∧ ∀ j ≥ N, term n (j + T) = term n j := by
  refine ⟨k, 6, by norm_num, ?_⟩
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + k := ⟨j - k, by omega⟩
  unfold term
  rw [show m + k + 6 = (m + 6) + k by omega, Function.iterate_add_apply, Function.iterate_add_apply step m k, hk,
    Function.iterate_add_apply, cyc]

def allR (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => reach 10000 (a + n) false && allR a n

theorem allR_spec (a n : ℕ) (h : allR a n = true) (r : ℕ) (ha : a ≤ r) (hr : r < a + n) :
    reach 10000 r false = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show allR a (n + 1) = (reach 10000 (a + n) false && allR a n) from rfl, Bool.and_eq_true] at h
    by_cases e : r = a + n
    · rw [e]
      exact h.1
    · exact ih h.2 (by omega)

/- For each closed block, the kernel checks the same 250 trajectories. -/
set_option maxHeartbeats 0 in
theorem covered (j : ℕ) (hj : j < 40) : allR (250*j + 1) 250 = true := by
  interval_cases j <;> decide +kernel

theorem all_reach (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10000) : reach 10000 n false = true := by
  let j := (n-1)/250
  have hj : j < 40 := by dsimp [j]; omega
  apply allR_spec (250*j + 1) 250 (covered j hj) n <;> dsimp [j] <;> omega

theorem main : ∀ n : ℕ, 0 < n → n ≤ 10000 → (∃ k : ℕ, 0 < k ∧ term n k = 1) ∨
    ∃ N T : ℕ, 0 < T ∧ ∀ k ≥ N, term n (k + T) = term n k := by
  intro n h1 h2
  obtain ⟨k, c, hk, hc⟩ := reach_spec _ _ _ (all_reach n h1 h2)
  exact Or.inr (periodic n k c hk hc)

end A264811W

theorem OMA.solution : OMA.R_oeis_a264811_R1.H1 := A264811W.main
