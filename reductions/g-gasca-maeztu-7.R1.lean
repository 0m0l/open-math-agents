import OMAStatements.S_g_gasca_maeztu_7
import Mathlib

namespace OMA.R_g_gasca_maeztu_7_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      6 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card)

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      6 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card) →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      7 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card)

def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      7 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card) →
    (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      8 ≤ (X.filter fun p => a*p.1 + b*p.2 + c = 0).card)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_g_gasca_maeztu_7.main := by
  intro six seven eight X h
  exact eight X h (seven X h (six X h))

end OMA.R_g_gasca_maeztu_7_R1
