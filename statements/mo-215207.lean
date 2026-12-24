import Mathlib

/-!
# A crossed homomorphism on the power series group that is not a multiple of log(h/z) up to principal ones
Source: https://mathoverflow.net/questions/215207

The group of power series `h = a_1 z + a_2 z^2 + ...` with `a_1 != 0` acts on `C[[z]]` by
composition, and the asker conjectures that every crossed homomorphism
`beta(h2 o h1) = beta(h1) + beta(h2) o h1` is a scalar multiple of `log(h/z)` plus a principal
one `g o h - g`.  The claim below refutes this: there is a crossed homomorphism `beta`
(namely `h -> log(h' / a_1)`) such that for every scalar `c`, every `g`, and every choice `l` of
the "logarithm of the leading coefficient" (which cannot be a homomorphism for the complex
logarithm, so we allow an arbitrary function), `beta` is not
`c * (l(a_1) + log(h / (a_1 z))) + (g o h - g)`.
Here `logOf f = log (1 + (f - 1))` is Mathlib's logarithm of a series with constant term 1.
-/

namespace OMA.S_mo_215207

open PowerSeries

/-- The elements `a_1 z + a_2 z^2 + ...` with `a_1 != 0` of the group. -/
def IsGerm (h : ℂ⟦X⟧) : Prop := constantCoeff h = 0 ∧ coeff 1 h ≠ 0

/-- The series `h / (a_1 z)`, which has constant term `1`. -/
noncomputable def normQuot (h : ℂ⟦X⟧) : ℂ⟦X⟧ := mk fun n => coeff (n + 1) h / coeff 1 h

/-- The asker's candidate `log (h / z) = log a_1 + log (h / (a_1 z))`, where `l` is any function
standing for a choice of `log a_1`. -/
noncomputable def askerCocycle (l : ℂ → ℂ) (h : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  C (l (coeff 1 h)) + logOf (normQuot h)

theorem main : ∃ β : ℂ⟦X⟧ → ℂ⟦X⟧,
    (∀ h1 h2 : ℂ⟦X⟧, IsGerm h1 → IsGerm h2 → β (h2.subst h1) = β h1 + (β h2).subst h1) ∧
    ∀ (l : ℂ → ℂ) (c : ℂ) (g : ℂ⟦X⟧),
      ∃ h : ℂ⟦X⟧, IsGerm h ∧ β h ≠ c • askerCocycle l h + (g.subst h - g) := by
  sorry

end OMA.S_mo_215207
