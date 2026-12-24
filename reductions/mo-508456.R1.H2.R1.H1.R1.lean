import OMAReductions.R_mo_508456_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_508456_R1_H2_R1_H1_R1

open MeasureTheory Set

-- Core: the continuous gap events have measure bounded below uniformly in k.
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 0 < x i) →
    Summable (fun i ↦ 1 / (x i : ℝ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)}

-- Discretization: a set of such multipliers of measure c meets at least c q / 2 good grid cells.
def H2 : Prop :=
  ∀ (x : ℕ → ℕ) (c : ℝ) (k : ℕ), 0 < c →
    ENNReal.ofReal c ≤ volume {a : ℝ | a ∈ Ioo (0 : ℝ) 1 ∧
      ∃ n : ℕ, k ≤ n ∧ ∃ l r : ℝ, 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧
        (∀ i < n, Int.fract (a * (x i : ℝ)) ∉ Ioo l r) ∧
        2 * (k : ℝ) + 1 < (n : ℝ) * (r - l)} →
    ∃ q : ℕ, 0 < q ∧ ∃ A : Finset (Fin q), c * (q : ℝ) ≤ 2 * (A.card : ℝ) ∧
      ∀ j ∈ A, ∃ n l r : ℕ,
        k ≤ n ∧ l < r ∧ r ≤ q ∧ k * q < n * (r - l) ∧
        ∀ i < n, let s := ((j : ℕ) * x i) % q
          s + x i ≤ l ∨ (r ≤ s ∧ s + x i ≤ q + l)

theorem main : H1 → H2 → OMA.R_mo_508456_R1_H2_R1.H1 := by
  intro h1 h2 x hx hp hs
  obtain ⟨c, hc, hk⟩ := h1 x hx hp hs
  refine ⟨⌈2 / c⌉₊ + 1, Nat.succ_pos _, fun k ↦ ?_⟩
  obtain ⟨q, hq, A, hA, hcell⟩ := h2 x c k hc (hk k)
  refine ⟨q, hq, A, ?_, hcell⟩
  have h2c : 2 / c ≤ (⌈2 / c⌉₊ : ℝ) := Nat.le_ceil _
  have hqc : (q : ℝ) ≤ 2 / c * (A.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hreal : (q : ℝ) ≤ ((⌈2 / c⌉₊ + 1 : ℕ) : ℝ) * (A.card : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  exact_mod_cast hreal

end OMA.R_mo_508456_R1_H2_R1_H1_R1
