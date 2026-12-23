import OMAReductions.R_arxiv_1810_01210_R1
import Mathlib

/-!
Reduction of `arxiv-1810.01210.R1.H2` (Grytczuk's `(k + 2)`-conjecture on `k`-Thue sequences for
`2 ≤ k` and `k + 2 < n`) by proving unconditionally that the periodic sequence `i ↦ i mod (k + 2)`
is `k`-Thue for every length satisfying `2 * n ≤ 3 * k + 7` (strictly extending `n ≤ k + 2`), then
splitting `2 ≤ k ≤ 8` (`H1`) from `9 ≤ k` (`H2`) on `3 * k + 8 ≤ 2 * n`.
-/

namespace OMA.R_arxiv_1810_01210_R1_H2_R1

open OMA.S_arxiv_1810_01210

private lemma isKThue_of_two_mul_le {k n : ℕ} (hk : 2 ≤ k) (hle : 2 * n ≤ 3 * k + 7) :
    ∃ x : ℕ → Fin (k + 2), IsKThue k n x := by
  refine ⟨fun i => ⟨i % (k + 2), Nat.mod_lt i (by omega)⟩, ?_⟩
  intro d hd i hi t ht hbound hrep
  rw [Finset.mem_Icc] at hd ht
  rw [Finset.mem_range] at hi
  have h0 : (0 : ℕ) ∈ Finset.range t := Finset.mem_range.mpr (by omega)
  have hEq := hrep 0 h0
  have hval := congrArg Fin.val hEq
  simp only [zero_mul, add_zero, zero_add] at hval
  have hq1 := Nat.div_add_mod i (k + 2)
  have hq2 := Nat.div_add_mod (i + t * d) (k + 2)
  have htd_pos : 0 < t * d := Nat.mul_pos (by omega) (by omega)
  have hq_lt : i / (k + 2) < (i + t * d) / (k + 2) := by
    by_contra hnot
    push Not at hnot
    have hmul : (k + 2) * ((i + t * d) / (k + 2)) ≤ (k + 2) * (i / (k + 2)) :=
      Nat.mul_le_mul_left (k + 2) hnot
    omega
  have htd_ge : k + 2 ≤ t * d := by
    have hmul : (k + 2) * (i / (k + 2) + 1) ≤ (k + 2) * ((i + t * d) / (k + 2)) :=
      Nat.mul_le_mul_left (k + 2) hq_lt
    linarith
  by_cases ht1 : t = 1
  · subst ht1
    simp only [one_mul] at htd_ge
    omega
  · have ht2 : 2 ≤ t := by omega
    have h32 : 3 * (t * d) ≤ 2 * ((2 * t - 1) * d) := by
      calc
        3 * (t * d) = (3 * t) * d := by ring
        _ ≤ (2 * (2 * t - 1)) * d := Nat.mul_le_mul_right d (by omega)
        _ = 2 * ((2 * t - 1) * d) := by ring
    omega

/-- Small-step range `2 ≤ k ≤ 8` with length `3 * k + 8 ≤ 2 * n`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 8 → ∀ n : ℕ, 3 * k + 8 ≤ 2 * n →
    ∃ x : ℕ → Fin (k + 2), IsKThue k n x

/-- Open frontier `9 ≤ k` with length `3 * k + 8 ≤ 2 * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → ∀ n : ℕ, 3 * k + 8 ≤ 2 * n →
    ∃ x : ℕ → Fin (k + 2), IsKThue k n x

theorem main : H1 → H2 → OMA.R_arxiv_1810_01210_R1.H2 := by
  intro h1 h2 k hk n _
  by_cases hle : 2 * n ≤ 3 * k + 7
  · exact isKThue_of_two_mul_le hk hle
  · by_cases hk8 : k ≤ 8
    · exact h1 k hk hk8 n (by omega)
    · exact h2 k (by omega) n (by omega)

end OMA.R_arxiv_1810_01210_R1_H2_R1
