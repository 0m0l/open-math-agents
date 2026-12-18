import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Geometric meaning of a conformal surface Lagrangian and its stress

Source: https://mathoverflow.net/questions/265272
Credit: @samuelkahessay

We answer the clarification in the comments for a general surface in the
displayed conformal coordinates. A Lagrangian is not unique. We give one
choice, with the mean curvature H and traceless second form prescribed
as coefficient fields. All identities are pointwise identities of jets,
so they apply to arbitrary smooth data, including nonconstant H.

Write m = 4 exp u, g = m I, and take the second form to have diagonal
entries mH+a, mH−a and off-diagonal b. Subscripts denote derivatives.
The Gauss equation is −Δu/(2m) = det S for S the shape operator g⁻¹ II.
The Codazzi equations in these coordinates are ax+by=m Hx, bx−ay=m Hy.
We use a real multiplier z on the sum of their squared residuals. Vary
only u and z. The z equation imposes both constraints, where the extra
term and its first variation vanish. Thus the multiplier does not change
the stress on solutions. This is a constrained variational formulation,
not a claim that varying u alone produces all of Codazzi.

Write p=ux and q=uy. In the normalized coordinate frame the Levi-Civita
connection form ⟨∇e₁,e₂⟩ is ω=(−q dx+p dy)/2 by the Christoffel formula.
Its squared norm and the squared norm of the shape operator give the
two terms of the density relative to surface area. The canonical stress,
evaluated twice on any vector (X,Y), is an isotropic term minus 4ω⊗ω.
In particular the interpretation depends on the chosen frame. It need
not define an invariant of an unframed immersion.

We also handle the sign in the question explicitly. With H=1/2 and
a²+b²=4|A|², multiplying the printed equation by four gives sign −1
in our notation, whereas the Euclidean Gauss equation has sign +1.
For the printed sign the geometric potential is twice det S instead.
No Codazzi constraint is needed for the scalar equation or its stress
when z=0. No conservation law is assumed for varying coefficients.
-/
noncomputable section
namespace OMA.S_mo_265272

structure Data where
  H : ℝ
  a : ℝ
  b : ℝ
  Hx : ℝ
  Hy : ℝ
  ax : ℝ
  ay : ℝ
  bx : ℝ
  by' : ℝ

def m (u : ℝ) := 4 * Real.exp u

def detS (d : Data) (u : ℝ) :=
  ((m u*d.H+d.a)*(m u*d.H-d.a) - d.b^2) / (m u)^2

def shapeSq (d : Data) (u : ℝ) :=
  ((m u*d.H+d.a)^2 + 2*d.b^2 + (m u*d.H-d.a)^2) / (m u)^2

def codazzi (d : Data) (u : ℝ) : Prop :=
  d.ax + d.by' = m u*d.Hx ∧ d.bx - d.ay = m u*d.Hy

def L (d : Data) (e u p q z : ℝ) :=
  (p^2+q^2)/2 - (2*m u*d.H^2 + e*2*(d.a^2+d.b^2)/m u) +
  z*((d.ax + d.by' - m u*d.Hx)^2 + (d.bx - d.ay - m u*d.Hy)^2)

def px (d : Data) (e u p q z : ℝ) := deriv (fun r => L d e u r q z) p
def py (d : Data) (e u p q z : ℝ) := deriv (fun r => L d e u p r z) q

def stress (d : Data) (e u p q z X Y : ℝ) :=
  (px d e u p q z*X + py d e u p q z*Y)*(p*X+q*Y) - (X^2+Y^2)*L d e u p q z

def spinSq (u p q : ℝ) := ((-q/2)^2+(p/2)^2)/m u

def meaning (d : Data) (e u p q z W : ℝ) : Prop :=
  L d e u p q z = m u*(2*spinSq u p q - W) ∧
  ∀ X Y, stress d e u p q z X Y =
    (2*spinSq u p q + W)*m u*(X^2+Y^2) - 4*((-q*X+p*Y)/2)^2

theorem main : ∀ (d : Data) (u p q z lap : ℝ),
    (∀ e, px d e u p q z = p ∧ py d e u p q z = q) ∧
    ((deriv (fun r => L d 1 r p q z) u = lap ∧ deriv (L d 1 u p q) z = 0) ↔
      -lap / (2*m u) = detS d u ∧ codazzi d u) ∧
    ((codazzi d u ∨ z = 0) →
      meaning d 1 u p q z (shapeSq d u) ∧ meaning d (-1) u p q z (2*detS d u)) ∧
    (∀ A2, d.H = 1/2 → d.a^2 + d.b^2 = 4*A2 →
      ∀ e, deriv (fun r => L d e r p q 0) u = lap ↔
        lap/4 + (Real.exp u - e*A2*Real.exp (-u))/2 = 0) := by
  sorry

end OMA.S_mo_265272
