import Mathlib

/-!
# Invariance of the five Heisenberg quartics

Mattia Galeotti and Sara Perna, *Moduli spaces of abstract and embedded Kummer varieties*,
Section 5, the Heisenberg-invariant quartics used in equation (11).
https://arxiv.org/abs/1806.00267

In the ordered coordinates 00, 01, 10, 11, the four generators act by two
permutations and two changes of signs. Each of the five displayed quartic forms
is invariant under all four generators.
-/

namespace OMA.S_arxiv_1806_00267

def quartics (a b c d : ℂ) : Fin 5 → ℂ :=
  ![a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4,
    2 * (a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2),
    2 * (a ^ 2 * c ^ 2 + b ^ 2 * d ^ 2),
    2 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2),
    4 * a * b * c * d]

theorem main :
    ∀ a b c d : ℂ,
      quartics c d a b = quartics a b c d ∧
      quartics b a d c = quartics a b c d ∧
      quartics a b (-c) (-d) = quartics a b c d ∧
      quartics a (-b) c (-d) = quartics a b c d := by
  sorry

end OMA.S_arxiv_1806_00267
