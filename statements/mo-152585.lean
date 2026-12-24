import Mathlib

/-!
# The degree of a cyclotomic polynomial

The question asks for a fast way to list every cyclotomic polynomial `Φₙ` of a given degree `d`, which
it relates to inverting the totient. Formalized here: the link it uses: `Φₙ` has degree `φ(n)`.

Source: https://mathoverflow.net/questions/152585
-/

namespace OMA.S_mo_152585

theorem main : ∀ n : ℕ, (Polynomial.cyclotomic n ℚ).natDegree = n.totient := by
  sorry

end OMA.S_mo_152585
