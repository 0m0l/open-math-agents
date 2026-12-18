import FormalConjectures.GreensOpenProblems.«23»
import Mathlib.Tactic

namespace OMA.R_Green23_green_23_R3

-- Credit to @bigdegenenergy for the odd-cycle reduction.

/-- The Pythagorean pair assertion for colour palettes of size at most two. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c : ℕ → Fin k), k ≤ 2 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2 + y^2)

/-- The remaining Pythagorean pair assertion for palettes of size at least three. -/
def H2 : Prop :=
  ∀ (k : ℕ) (c : ℕ → Fin k), 3 ≤ k →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ c x = c y ∧ IsSquare (x^2 + y^2)

/-- Distinct colours in a palette of size at most two have labels summing to one. -/
private theorem label_sum {k : ℕ} (hk : k ≤ 2) {a b : Fin k} (hne : a ≠ b) :
    a.val + b.val = 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have huv : a.val ≠ b.val := fun e => hne (Fin.ext e)
  omega

theorem two_colour_case : H1 := by
  intro k c hk
  by_cases h₁ : c 40 = c 9
  · exact ⟨40, 9, by decide, by decide, h₁, ⟨41, by decide⟩⟩
  by_cases h₂ : c 9 = c 12
  · exact ⟨9, 12, by decide, by decide, h₂, ⟨15, by decide⟩⟩
  by_cases h₃ : c 12 = c 16
  · exact ⟨12, 16, by decide, by decide, h₃, ⟨20, by decide⟩⟩
  by_cases h₄ : c 16 = c 30
  · exact ⟨16, 30, by decide, by decide, h₄, ⟨34, by decide⟩⟩
  by_cases h₅ : c 30 = c 40
  · exact ⟨30, 40, by decide, by decide, h₅, ⟨50, by decide⟩⟩
  -- If all cycle edges joined distinct colours, the five equations below
  -- would force twice the sum of the five labels to equal five.
  have e₁ := label_sum hk h₁
  have e₂ := label_sum hk h₂
  have e₃ := label_sum hk h₃
  have e₄ := label_sum hk h₄
  have e₅ := label_sum hk h₅
  omega

theorem main : H1 → H2 → type_of% @Green23.green_23 := by
  intro hsmall hlarge k c
  by_cases hk : k ≤ 2
  · exact hsmall k c hk
  · exact hlarge k c (by omega)

end OMA.R_Green23_green_23_R3
