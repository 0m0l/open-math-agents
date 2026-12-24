import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/173500
Credit: @Kay0k1

Explicit ordinary local normal form with distinct diagonal characters.
Take G to be the decomposition group, E the coefficient field and b
the unramified quotient character supplied by ordinarity. Then a is the
determinant divided by b. In a basis adapted to the ordinary line the
matrix entries are (a,c;0,b), with c satisfying the multiplication law
below. A shear of the second basis vector adds t(a-b) to c.

At any s separating the characters, there is a unique shear making s
diagonal. We compute all entries in this basis from the differences of
the entries for sg and gs. In particular splitting is equivalent to
commutation with this one matrix. This describes the extension data
given the ordinary filtration, not its existence, nor the nonordinary
case or a computation of the extension from Fourier coefficients.
-/

namespace OMA.S_mo_173500

theorem main :
    ∀ (G E : Type) [Group G] [Field E] (a b : G →* E) (c : G → E),
      (∀ g h, c (g*h) = a g * c h + c g * b h) →
      ∀ s, a s ≠ b s →
      ∃ t : E, c s + t * (a s - b s) = 0 ∧
        (∀ u, c s + u * (a s - b s) = 0 → u = t) ∧
        (∀ g, c g + t * (a g - b g) = (c (s*g) - c (g*s)) / (a s - b s)) ∧
        ((∃ u : E, ∀ g, c g + u * (a g - b g) = 0) ↔
          ∀ g, c (s*g) = c (g*s)) := by
  sorry

end OMA.S_mo_173500
