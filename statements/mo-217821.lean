import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deforming point blowups of complex affine space

Source: https://mathoverflow.net/questions/217821 (student)
Credit: @Cameron-Lyons (Codex)

No for actual deformations of the complex manifold, for every finite
configuration in every positive dimension. The answer for first-order
deformations goes the other way. This distinction matters because the
manifold is noncompact. We give an analytic family even in the sense
requiring a differentiable product over the parameter.

## Manifolds and fibers

In V = ℂ^m use the incidence model with one projective direction for
each element of P. Away from p the direction at p is forced to be
[z-p]. Over p itself this direction is free. These are the closed
incidence equations (z-p) ∧ v_p = 0 in the product with projective
spaces. Over the complement we have ordinary coordinates. In an open
set containing just one center p, all other projective components
are graphs. Where the j-th coordinate of the p-direction is nonzero,
normalize it to 1. The free coordinates are s = z_j-p_j and the m-1
remaining direction entries r_k, with z_k=p_k+s r_k for k ≠ j.
These are exactly the smooth blowup charts, also for m=1.

Choose a coordinate i and real b strictly larger than Re p_i at every
center. In ℂ × X take the open set

    |t|² (Re z_i - b) < 1.

Projection is holomorphic and submersive by the product charts. The
central fiber is exactly X. Each other fiber is the blowup of the
indicated open half-space at the same centers. Openness of the base
condition and the chart formulas justify the open submanifold description.

## Smooth product, stationary around the exceptional set

Let e(x)=exp(-1/x) if x>0 and zero otherwise. The diffeomorphism

    L(x) = x + e(x-1/2)/(1-x),        x<1

onto the real line is the identity up to 1/2. The added term is
nondecreasing. Thus the derivative is at least 1, and L tends to
positive infinity at 1. Write H=L⁻¹. For q=|t|² replace r=Re z_i-b
by H(qr)/q if q≠0 and by r otherwise. This means adding the change in
r, as a real scalar, to all coordinates. The inverse replaces H by L.
Both maps are jointly smooth including at t=0, since they are locally
the identity wherever q r < 1/2. They are the identity over Re z_i<b.

The maps lift uniquely by the identity there and by ordinary coordinates
away from the centers. These two open sets cover, and the formulas
agree on their overlap. This gives the smooth product on the actual
blowups. The Lean statement records the two jointly smooth maps,
their inverses and the induced equivalences with exactly these local
descriptions. In particular the construction does not rely on a
submersion with uncontrolled differentiable fibers.

## Obstruction to triviality

Every affine complex line lifts to an entire curve on the central
blowup. At each center on the line take its constant direction. At
the remaining centers the difference vector never vanishes. These give
entire homogeneous representatives, so the incidence charts show
that all such lifts are holomorphic. All points over the complement
are thus connected by entire curves, and every exceptional point
lies on one meeting the complement. By Liouville a bounded holomorphic
function is constant on the whole central fiber.

Fix t≠0. The function 1/(2-|t|²(z_i-b)) on the corresponding fiber
is bounded by 1 and nonconstant, as one sees at z_i=b and z_i=b-1.
Its pullback would contradict this constancy even for a surjective
holomorphic map from X. The theorem uses only necessary holomorphy
tests for such a map. Every curve in lifted is holomorphic by its
nonvanishing homogeneous representatives, and the projection down is
holomorphic in the displayed charts. Ruling out surjections satisfying
these tests excludes every biholomorphism. Every neighborhood of zero
has nonzero parameters. In fact even the nearby fibers fail to be
biholomorphic to the original one.

## Why an infinitesimal test gives a different answer

Here is the additional sheaf argument, with the evaluation step proved
in Lean. For m=1 blowing up points is an isomorphism and the tangent
cohomology vanishes by Steinness. For m≥2 let π:X→V be blowdown.
The differential gives an exact sequence

    0 → T_X → O_X ⊗ V → ⨁ (i_p)_* Q_p → 0,

where i_p includes E_p = P(V) above p and Q_p is V modulo the
tautological line. Indeed, in the above chart the first derivative
column is the direction vector and the others are s times the coordinate
vectors with k≠j. This gives exactly that quotient, and the map is
injective as a sheaf map since it is so on a dense open. The sequence
for the tautological line and the vanishing of H⁰ and H¹ of O(-1)
give H⁰(Q_p)=V.

For clarity, H¹(X,O_X)=0. Extend π to the blowup of projective m-space
at P. Its structure sheaf pushes forward to the structure sheaf by
Hartogs extension. The compact blowup has no holomorphic one-forms
because they descend away from P and extend coefficientwise by Hartogs.
Projectivity and Hodge symmetry give H¹(O)=0 there. Low-degree Leray
and H²(O)=0 on projective space now give H⁰(R¹π_* O)=0 for the compact
map. This sheaf is supported at finitely many points, hence zero
(a section on a neighborhood of one point extends by zero). Restrict
to the affine chart and apply Leray and Cartan's theorem B.

The map to the sum of H⁰(Q_p) evaluates vector fields at P. Polynomial
interpolation makes it onto. Consequently H¹(X,T_X)=0, independently
of the number of points or any general-position condition. This is
compatible with the family above. On every relatively compact open the
product coordinates stay unchanged for all sufficiently small t, with
a bound depending on that open.

Moving the points alone really does give a trivial family. In dimension
at least two, make a fixed linear change so that the first coordinates
separate the original points and so do the second coordinates. Each
condition excludes finitely many proper hyperplanes of linear forms,
and the forms can be chosen independent. A triangular shear in the
first coordinate, interpolating in the second, moves the first coordinates
to the prescribed new ones. A second shear in the other coordinates,
interpolating in the now distinct new first coordinates, does the rest.
For small holomorphic motions the coefficients are holomorphic in the
parameter by the Lagrange formula and both shears start at the identity.
They therefore lift to an isomorphism of the blowup families.
-/

namespace OMA.S_mo_217821
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter
variable {I : Type} [Fintype I]

abbrev Space (I : Type) := I → ℂ

/-- Product of the incidence models at distinct centers. At p itself
the p-th direction is unrestricted. -/
abbrev Blow (P : Finset (Space I)) :=
  {z : Space I × (↥P → Projectivization ℂ (Space I)) //
    ∀ (p : ↥P) (h : z.1 - p.val ≠ 0),
      Projectivization.mk ℂ (z.1 - p.val) h = z.2 p}

def down {P : Finset (Space I)} (z : Blow P) : Space I := z.val.1

def direction {P : Finset (Space I)} (z : Blow P) (p : ↥P) :
    Projectivization ℂ (Space I) := z.val.2 p

/-- Entire curves with global nonvanishing entire homogeneous lifts in
each projective factor. A testing class of actual holomorphic curves. -/
def lifted {P : Finset (Space I)} (γ : ℂ → Blow P) : Prop :=
  Differentiable ℂ (fun t => down (γ t)) ∧
    ∀ p : ↥P, ∃ d : ℂ → Space I, Differentiable ℂ d ∧
      ∀ t, ∃ h : d t ≠ 0, Projectivization.mk ℂ (d t) h = direction (γ t) p

def inside (i : I) (b : ℝ) (t : ℂ) (z : Space I) : Prop :=
  Complex.normSq t * ((z i).re - b) < 1

/-- Fiber of the open subfamily in ℂ × Blow P. -/
def part (P : Finset (Space I)) (i : I) (b : ℝ) (t : ℂ) : Set (Blow P) :=
  {z | inside i b t (down z)}

/-- Smooth trivialization data in the blowdown coordinates, including
a family of equivalences upstairs. The ambient diffeomorphism and its
inverse are jointly smooth. They lift by the identity on an open set
containing every center, and by the blowdown coordinates elsewhere. -/
def smoothProduct (P : Finset (Space I)) (i : I) (b : ℝ) : Prop :=
  ∃ F G : ℂ × Space I → Space I,
    ContDiff ℝ ∞ F ∧
    (∀ t z, inside i b t z → ContDiffAt ℝ ∞ G (t,z)) ∧
    (∀ t z, inside i b t (F (t,z)) ∧ G (t,F (t,z)) = z) ∧
    (∀ t z, inside i b t z → F (t,G (t,z)) = z) ∧
    (∀ z, F (0,z) = z) ∧
    (∀ t z, (z i).re < b → F (t,z) = z ∧ G (t,z) = z) ∧
    ∀ t : ℂ, ∃ E : Blow P ≃ ↥(part P i b t),
      (∀ z, down (E z).val = F (t,down z)) ∧
      (∀ z, (down z i).re < b → (E z).val = z) ∧
      (∀ w, down (E.symm w) = G (t,down w.val))

/-- No surjection even under the necessary test that the projected map
is holomorphic on lifted entire curves. Every biholomorphism passes it. -/
def noSurjection (P : Finset (Space I)) (i : I) (b : ℝ) (t : ℂ) : Prop :=
  ¬ ∃ f : Blow P → Blow P, Set.range f = part P i b t ∧
    ∀ γ : ℂ → Blow P, lifted γ → Differentiable ℂ (fun z => down (f (γ z)))

/-- Evaluation on a set of centers by entire vector fields. -/
def evaluationOnto (P : Finset (Space I)) : Prop :=
  ∀ values : ↥P → Space I, ∃ field : Space I → Space I,
    Differentiable ℂ field ∧ ∀ p : ↥P, field p.val = values p

theorem main :
    ∀ (I : Type) [Fintype I] (P : Finset (Space I)) (i : I),
      evaluationOnto P ∧
      ∃ b : ℝ, (∀ p ∈ P, (p i).re < b) ∧
        IsOpen {q : ℂ × Space I | inside i b q.1 q.2} ∧
        part P i b 0 = Set.univ ∧ smoothProduct P i b ∧
        ∀ t : ℂ, t ≠ 0 → noSurjection P i b t := by
  sorry

end
end OMA.S_mo_217821
