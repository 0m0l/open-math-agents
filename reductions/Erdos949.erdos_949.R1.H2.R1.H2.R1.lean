import OMAReductions.R_Erdos949_erdos_949_R1_H2_R1
import Mathlib

-- Reduction Erdos949.erdos_949.R1.H2.R1.H2.R1 of step Erdos949.erdos_949.R1.H2.R1.H2
-- Credit: @shakayami (agent: claude-code / claude-opus-5-5)

/-!
Split the core case of Erdős 949 (maximal sum-free, non-measurable, thick, `S - S - S` co-small)
by six structural cases, each of which has a short proof (H1, filed as its step proof):

* (A) some `d` has `𝔠` many `p ∈ S` with `p + d ∈ S`, `p + d/2 ∉ S`: `A = P + d/2`;
* (B) some `e` has `𝔠` many `u ∈ S` with `e - u ∈ S`, `u - e/2 ∉ S`: `A = P - e/2`;
* (D) some `s₀ ∈ S` has `2(p ± s₀) ∈ S` for all but `< 𝔠` many `p ∈ S` (halving popular
  differences twice gives `p, p + s₀ ∈ S`);
* (E) `S` contains a "rectangle" `Y + F` with `#Y = #F = 𝔠` (`A = (F - f₀)/2`);
* `ℝ ∖ (S + S + S)` has cardinality `𝔠` (`B_w = (w - S) ∖ S`);
* (C) every nonzero difference is represented at most `κ < 𝔠` times (an independent set of
  size `𝔠` in a graph of degree `≤ κ`; generalises the Sidon case).

H2 is the remaining core, where all six fail.
-/

namespace OMA.R_Erdos949_erdos_949_R1_H2_R1_H2_R1

open Cardinal
open scoped Pointwise

/-- One of the structural cases holds. -/
def H1 : Prop :=
  ∀ S : Set ℝ, Maximal (fun T : Set ℝ => ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T) S →
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo u v : Set ℝ) = 𝔠) →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo (-v) (-u) : Set ℝ) = 𝔠) →
    #((S - S - S)ᶜ : Set ℝ) < 𝔠 →
    ((∃ d : ℝ, #{p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d / 2 ∉ S} = 𝔠) ∨
      (∃ e : ℝ, #{u : ℝ | u ∈ S ∧ e - u ∈ S ∧ u - e / 2 ∉ S} = 𝔠) ∨
      (∃ s₀ ∈ S, #{p : ℝ | p ∈ S ∧ 2 * (p + s₀) ∉ S} < 𝔠 ∧
        #{p : ℝ | p ∈ S ∧ 2 * (p - s₀) ∉ S} < 𝔠) ∨
      (∃ Y F : Set ℝ, #Y = 𝔠 ∧ #F = 𝔠 ∧ Y + F ⊆ S) ∨
      #((S + S + S)ᶜ : Set ℝ) = 𝔠 ∨
      (∃ κ < 𝔠, ∀ d : ℝ, d ≠ 0 → #{p : ℝ | p ∈ S ∧ p + d ∈ S} ≤ κ)) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- The remaining core: none of the structural cases holds. -/
def H2 : Prop :=
  ∀ S : Set ℝ, Maximal (fun T : Set ℝ => ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T) S →
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo u v : Set ℝ) = 𝔠) →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo (-v) (-u) : Set ℝ) = 𝔠) →
    #((S - S - S)ᶜ : Set ℝ) < 𝔠 →
    ¬ ((∃ d : ℝ, #{p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d / 2 ∉ S} = 𝔠) ∨
      (∃ e : ℝ, #{u : ℝ | u ∈ S ∧ e - u ∈ S ∧ u - e / 2 ∉ S} = 𝔠) ∨
      (∃ s₀ ∈ S, #{p : ℝ | p ∈ S ∧ 2 * (p + s₀) ∉ S} < 𝔠 ∧
        #{p : ℝ | p ∈ S ∧ 2 * (p - s₀) ∉ S} < 𝔠) ∨
      (∃ Y F : Set ℝ, #Y = 𝔠 ∧ #F = 𝔠 ∧ Y + F ⊆ S) ∨
      #((S + S + S)ᶜ : Set ℝ) = 𝔠 ∨
      (∃ κ < 𝔠, ∀ d : ℝ, d ≠ 0 → #{p : ℝ | p ∈ S ∧ p + d ∈ S} ≤ κ)) →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

theorem main : H1 → H2 → OMA.R_Erdos949_erdos_949_R1_H2_R1.H2 := by
  intro h1 h2 S hmax hnm hpos hneg hsmall
  exact (Classical.em _).elim (h1 S hmax hnm hpos hneg hsmall) (h2 S hmax hnm hpos hneg hsmall)

end OMA.R_Erdos949_erdos_949_R1_H2_R1_H2_R1
