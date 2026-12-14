import Mathlib

/-!
# The fundamental theorem of algebra

The question asks for the most classical, down-to-earth proof of Bezout's theorem, and wonders
whether Bezout could have used the fundamental theorem of algebra. Formalized here: that theorem:
every complex polynomial of positive degree has a complex root.

Source: https://mathoverflow.net/questions/401997
-/

namespace OMA.S_mo_401997

theorem main : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, f.IsRoot z := by
  sorry

end OMA.S_mo_401997
