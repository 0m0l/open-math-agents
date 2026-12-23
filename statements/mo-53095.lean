import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Higher-dimensional analogs of the Farey sequence/Riemann hypothesis connection?

Source: https://mathoverflow.net/questions/53095

Use the radial projections `a / q` of the primitive lattice points `(q, a)` in the cone
`0 ≤ aᵢ < q`. The half-open unit cube gives one representative for each point on the
torus, with the denominator bound supplying the Farey order. A point belongs to the shell
of its least common denominator `q`.

For each nonzero integral frequency, test the discrepancy against the corresponding torus
character. Its integral against uniform measure is zero, so the shell discrepancy is the
sum of the character values on that shell. The uniformity criterion is holomorphic
continuation to `Re(s) > 1/2` of the Dirichlet series of these shell discrepancies.
The equivalence is stated in every dimension at least two and tests every nonzero frequency
in that dimension.
-/

namespace OMA.S_mo_53095

/-- An integer numerator vector in the half-open cube at denominator `q`. -/
abbrev Grid (d q : ℕ) := Fin d → Fin q

/-- The common divisor of the denominator and all numerator coordinates. -/
def gridGcd {d q : ℕ} (a : Grid d q) : ℕ :=
  q.gcd (Finset.univ.gcd fun i ↦ (a i).val)

/-- The torus character indexed by `h`, evaluated at the radial projection of `(q, a)`. -/
noncomputable def phase {d q : ℕ} (h : Fin d → ℤ) (a : Grid d q) : ℂ :=
  ∏ i, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((h i : ℂ) * ((a i).val : ℂ) / (q : ℂ)))

/-- The Fourier discrepancy of the counting measure on points of exact denominator `q`. -/
noncomputable def discrepancy {d : ℕ} (h : Fin d → ℤ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else ∑ a : Grid d q, if gridGcd a = 1 then phase h a else 0

/-- The discrepancy criterion for a fixed dimension and frequency. -/
def HasContinuation {d : ℕ} (h : Fin d → ℤ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 1 / 2 < s.re} ∧
    Set.EqOn F (LSeries (discrepancy h)) {s | (d : ℝ) + 1 < s.re}

theorem main : ∀ d : ℕ, 2 ≤ d →
    (RiemannHypothesis ↔ ∀ h : Fin d → ℤ, h ≠ 0 → HasContinuation h) := by
  sorry

end OMA.S_mo_53095
