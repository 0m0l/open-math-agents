import Mathlib

/-!
# Dependence on the Green current in Arakelov theory

Source: https://mathoverflow.net/questions/426437/green-currents-in-arakelov-theory

The author's follow-up asks why two choices of Green current for the same
divisor need not give the same Arakelov class. The answer considers equality
modulo arithmetic rational equivalence. The claim is that there can be one
divisor with two Green currents whose arithmetic divisor classes differ.

We use the arithmetic scheme `Spec ℤ` over the ring of integers of `ℚ`.
Its complex fiber is a point fixed by conjugation. Every finite divisor has
empty support on that fiber, and every real scalar gives a conjugation-invariant
smooth Green current of bidegree (0,0), with both `ddᶜ g` and `δ_D` zero.
Thus an arithmetic divisor here is a finite integer sum of positive primes
and a real scalar. A principal arithmetic divisor comes from a nonzero
rational number `f`. Its coefficients at the primes are the numerator
exponents minus the denominator exponents, and its Green current is
`-log |f|²`.
-/

namespace OMA.S_mo_426437

abbrev FiniteDivisor := {p : ℕ // Nat.Prime p} →₀ ℤ

abbrev ArithmeticDivisor := FiniteDivisor × ℝ

/-- The finite divisor of a nonzero rational function on `Spec ℤ`. -/
noncomputable def finitePrincipal (f : ℚˣ) : FiniteDivisor :=
  let q : ℚ := f
  Finsupp.comapDomain Subtype.val
    ((q.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) rfl) -
      (q.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) rfl))
    Subtype.val_injective.injOn

/-- The principal arithmetic divisor, including its Green current. -/
noncomputable def principal (f : ℚˣ) : ArithmeticDivisor :=
  (finitePrincipal f, -Real.log (|(f.val : ℝ)| ^ 2))

/-- Arithmetic rational equivalence means that the difference is principal. -/
def arithmeticallyEquivalent (a b : ArithmeticDivisor) : Prop :=
  ∃ f : ℚˣ, a - b = principal f

theorem main :
    ∃ (D : FiniteDivisor) (g g' : ℝ),
      g ≠ g' ∧ ¬ arithmeticallyEquivalent (D, g) (D, g') := by
  sorry

end OMA.S_mo_426437
