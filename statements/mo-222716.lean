import Mathlib

/-!
# Nonclosed range for a polynomial differential operator on Schwartz space
Source: https://mathoverflow.net/questions/222716

Must every polynomial-coefficient differential operator on real Euclidean space have
closed image on Schwartz space? No. On `ℂ × ℂ`, viewed as four-dimensional real space,
the two rotations with a suitable irrational ratio of speeds give a first-order
operator whose coefficients are real-linear coordinate functions. The statement asks
for its realization on Mathlib's Schwartz space and nonclosedness of its image in
the Schwartz topology. It leaves the one-dimensional special case open. The question
has no answer on the page, and the comment concerns easier classes of operators.
-/

namespace OMA.S_mo_222716

abbrev Domain := ℂ × ℂ

abbrev Schwartz := SchwartzMap Domain ℂ

def rotationField (a : ℝ) (z : Domain) : Domain :=
  (Complex.I * z.1, (a : ℂ) * Complex.I * z.2)

theorem main :
    ∃ (a : ℝ) (_ : 0 < a) (_ : Irrational a) (D : Schwartz →L[ℝ] Schwartz),
      (∀ (f : Schwartz) (z : Domain), D f z = fderiv ℝ (f : Domain → ℂ) z (rotationField a z)) ∧
      ¬ IsClosed (Set.range D) := by
  sorry

end OMA.S_mo_222716
