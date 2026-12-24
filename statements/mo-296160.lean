import Mathlib

/-!
# Does this follow from a version of the Strong Approximation Theorem?
Source: https://mathoverflow.net/questions/296160

The question asks whether a residue tuple modulo an arbitrary power of an
irreducible quartic over the field of two elements lifts to a tuple in the
specified norm-power set, with the prescribed first two residues modulo X.
The answer is yes. The four residual congruences and the conditions defining
the target set are written as polynomial divisibilities and a norm identity.
The exponent in the lifted identity may differ from the input exponent,
as the asker allows. This addresses the main degree-four claim. The final
tentative generalization to other degrees is outside its scope.
A comment suggests strong approximation and does not supply a proof.
-/

namespace OMA.S_mo_296160

abbrev P := Polynomial (ZMod 2)

noncomputable def Q (a b c d : P) : P := (a ^ 2 + a * b + b ^ 2) +
  Polynomial.X * (c ^ 2 + c * d + d ^ 2)

theorem main :
    ∀ (h : P), Irreducible h → h.natDegree = 4 →
    ∀ (r l : ℕ) (a b c d : P), h ^ l ∣ Q a b c d - (Polynomial.X + 1) ^ r →
    ∃ (A B C D : P) (r' : ℕ), Q A B C D = (Polynomial.X + 1) ^ r' ∧
      Polynomial.X ∣ A - 1 ∧ Polynomial.X ∣ B ∧
      h ^ l ∣ A - a ∧ h ^ l ∣ B - b ∧ h ^ l ∣ C - c ∧ h ^ l ∣ D - d := by
  sorry

end OMA.S_mo_296160
