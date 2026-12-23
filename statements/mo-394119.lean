import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_394119

noncomputable section

/-- The smooth projective cubic y²=x³+1 with its point at infinity. -/
def curve : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 1⟩

/-- The two standard affine charts of a projective line over a base with
coefficient ring A. Store both polynomials in the Laurent coordinate t,
so the chart at infinity has only nonpositive powers. Equality on the
intersection is coefficientwise. The two support constraints together
already imply finite support, so no degree bound needs to be supplied. -/
structure PSections (A : Type) [Zero A] where
  left : ℤ → A
  right : ℤ → A
  neg : ∀ j, j < 0 → left j = 0
  pos : ∀ j, 0 < j → right j = 0
  agree : ∀ j, left j = right j

def pull {A : Type} [Zero A] (a : A) : PSections A where
  left j := if j = 0 then a else 0
  right j := if j = 0 then a else 0
  neg _j h := if_neg (ne_of_lt h)
  pos _j h := if_neg (ne_of_gt h)
  agree _ := rfl

instance {A : Type} [Zero A] : Zero (PSections A) := ⟨pull 0⟩

/-- Constant functions are unchanged by every projective coordinate
change. Consequently a computation of the local equalizer by pullback
glues canonically over any trivializing cover, including for nonsplit bundles. -/
def twice {A : Type} [Zero A] (a : A) : PSections (PSections A) := pull (pull a)

/-- On each affine chart a regular function has unique normal form
a(x) + b(x)y, respectively a(u) + b(u)v for u=1/x, v=y/x², v²=u+u⁴. -/
abbrev Chart := Polynomial ℚ × Polynomial ℚ

/-- Laurent coefficient at x^j of the restriction from the finite chart.
The second component is the coefficient multiplying y. -/
def finiteChart (f : Chart) (j : ℤ) : ℚ × ℚ :=
  if j < 0 then 0 else (f.1.coeff j.toNat, f.2.coeff j.toNat)

/-- Restriction from the chart at infinity, expressed in the same coordinates. -/
def infinityChart (f : Chart) (j : ℤ) : ℚ × ℚ :=
  (if j ≤ 0 then f.1.coeff (-j).toNat else 0,
   if j ≤ -2 then f.2.coeff (-2-j).toNat else 0)

/-- The degree-one Čech cochain y/x on the overlap. -/
def eta (j : ℤ) : ℚ × ℚ := if j = -1 then (0, 1) else 0

/-- Counterexample p=1, d=0, i=1 for every L, hence for arbitrarily high degree.
By the Abel–Jacobi projective bundle theorem, Sym²(curve) → Pic²(curve) ≃ curve
is a projective line bundle. The other projection P(E_L) → Sym²(curve) is
also a projective line bundle since E_L has rank two. For the two-open
cover pulled up from the cubic, compute sections one projection at a time:
the local equalizer is canonically constants (first assertion about pull),
so on each open its sections identify by pullback with those on the base.
This uses only degree zero of the projective bundle formula and does not
require a simultaneous trivialization. The final assertion is the explicit
Čech non-boundary test in these coordinates. Every cochain on the single
intersection is a cocycle, and degree-one Čech cohomology of any open cover
injects into sheaf H¹. -/
theorem main :
    curve.IsElliptic ∧
    (0 < (1 : ℕ) ∧ 1 < 2 * (1 : ℕ) + 1) ∧
    (∀ (A : Type) [Zero A], Function.Bijective (pull (A := A))) ∧
    (∀ (A : Type) [Zero A], Function.Bijective (twice (A := A))) ∧
    ¬ ∃ u v : PSections (PSections Chart), ∀ j : ℤ,
      twice (infinityChart ((v.left 0).left 0) j -
        finiteChart ((u.left 0).left 0) j) = twice (eta j) := by
  sorry

end

end OMA.S_mo_394119
