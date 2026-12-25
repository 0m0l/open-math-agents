import OMAReductions.R_oeis_a131280_R2_H2_R1
import Mathlib

-- Credit: @pankajarm
open Finset
open scoped BigOperators
open OMA.R_oeis_a131280_R2_H2_R1

private def oct (n : ℕ) := n * (2 * n ^ 2 + 1) / 3
private def repOct (k n : ℕ) : Prop := ∃ f : Fin k → ℕ, ∑ i, oct (f i) = n

private theorem oct_gap (k : ℕ) :
    oct (k+1) = oct k + (2*k*(k+1)+1) := by
  unfold oct
  rw [show (k + 1) * (2 * (k + 1) ^ 2 + 1) =
    k * (2 * k ^ 2 + 1) + 3 * (2*k*(k+1)+1) by ring]
  omega

/-- Overlapping translates of a covered interval supply an extra summand. -/
private theorem extend (j L U K : ℕ) (hK : 2 * K^2 + L ≤ U)
    (base : ∀ n : ℕ, L ≤ n → n ≤ U → repOct j n) :
    ∀ n : ℕ, L ≤ n → n ≤ oct K + U → repOct (j+1) n := by
  have step (k n : ℕ) (hl : oct k + L ≤ n) (hu : n ≤ oct k + U) : repOct (j+1) n := by
    obtain ⟨f, hf⟩ := base (n - oct k) (by omega) (by omega)
    refine ⟨Fin.cons k f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hf]
    omega
  induction K with
  | zero =>
    intro n hl hu
    apply step 0 n _ hu
    simpa [oct]
  | succ k ih =>
    intro n hl hu
    by_cases h : n ≤ oct k + U
    · exact ih (by nlinarith [Nat.zero_le k]) n hl h
    · apply step (k+1) n _ hu
      rw [oct_gap]
      nlinarith

theorem OMA.solution : OMA.R_oeis_a131280_R2_H2_R1.H2 :=
  extend
