import Mathlib

/-!
Source: https://mathoverflow.net/questions/372112
Credit: @kent234535

The question explicitly permits a closed interval, no potential, and one
interior point. We take arbitrary positions of the point and arbitrary
coupling, with Dirichlet exterior endpoints. The sets below concern the
eigenvalue problem, including complex eigenvalues. The two secular equations
differ by the explicitly displayed term.
-/

namespace OMA.S_mo_372112

open Set

/-- The two traces and their derivatives on each closed subinterval, with
derivatives at the endpoints taken from the corresponding side. -/
def FreeMode (a b c : ℝ) (α energy : ℂ) (plus : Bool) : Prop :=
  ∃ u p v q : ℝ → ℂ,
    (∀ x ∈ Icc a c, HasDerivWithinAt u (p x) (Icc a c) x ∧
      HasDerivWithinAt p (-energy * u x) (Icc a c) x) ∧
    (∀ x ∈ Icc c b, HasDerivWithinAt v (q x) (Icc c b) x ∧
      HasDerivWithinAt q (-energy * v x) (Icc c b) x) ∧
    u a = 0 ∧ v b = 0 ∧ p c = q c ∧
    v c + (if plus then u c else -u c) = α * p c ∧
    ((∃ x ∈ Icc a c, (u x ≠ 0 ∨ p x ≠ 0)) ∨ ∃ x ∈ Icc c b, (v x ≠ 0 ∨ q x ≠ 0))

/-- The sine solution with initial value zero and initial derivative one. -/
noncomputable def sineMode (k : ℂ) (a x : ℝ) : ℂ :=
  if k = 0 then (x : ℂ) - a else Complex.sin (k * ((x : ℂ) - a)) / k

noncomputable def cosineMode (k : ℂ) (a x : ℝ) : ℂ :=
  Complex.cos (k * ((x : ℂ) - a))

theorem main :
  ∀ (a c b : ℝ), a < c → c < b → ∀ (α k : ℂ) (plus : Bool),
    FreeMode a b c α (k ^ 2) plus ↔
      cosineMode k a c * sineMode k b c +
        cosineMode k b c * ((if plus then sineMode k a c else -sineMode k a c) -
          α * cosineMode k a c) = 0 := by
  sorry

end OMA.S_mo_372112
