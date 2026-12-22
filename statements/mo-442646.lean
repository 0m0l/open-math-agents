import Mathlib

/-!
# Definition of condensed C*-algebra

Source: https://mathoverflow.net/questions/442646
Credit: @vince-gonzalez

The post begins from the classical definition it wants to transport: a C*-algebra is a Banach
algebra carrying an isometric antilinear involution $a \mapsto a^{\star}$. It then asks what a good
definition of a *condensed* C*-algebra would be, and how to make sense of the analytic conditions in
the condensed setting.

Formalized here is only that classical starting point, for a unital complex C*-algebra: the
involution is isometric, it is antilinear over the complex numbers, it is an involution, and the
C*-identity holds, which is the condition separating a C*-algebra from a mere Banach *-algebra.
Nothing here concerns condensed or pyknotic mathematics, nothing here proposes or tests a definition
of a condensed C*-algebra, and the question the post asks is therefore NOT captured.
-/

namespace OMA.S_mo_442646

theorem main : ∀ (A : Type) [CStarAlgebra A],
    (∀ a : A, ‖star a‖ = ‖a‖) ∧
      (∀ (r : ℂ) (a : A), star (r • a) = star r • star a) ∧
        (∀ a : A, star (star a) = a) ∧
          (∀ a : A, ‖star a * a‖ = ‖a‖ * ‖a‖) := by
  sorry

end OMA.S_mo_442646
