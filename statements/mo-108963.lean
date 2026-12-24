import Mathlib

/-!
# Smooth functions tangent to the leaves of a foliation (sufficiency of the proposed test at a compact circle leaf)

Source: https://mathoverflow.net/questions/108963 (HYL, 5 October 2012)
Credit: @sobrien032

Question (MathOverflow 108963).
"Is $C^\infty_{\mathcal{F}}(M,N)$ still a Fréchet manifold? If it is the case, what is its tangent space at a point?"
"If it is too general to answer, can we at least say something about the case where $\mathcal{F}$ is a foliation of codimension $1$?"

Question 108963 has a proposed tangent-space test in Michael Bächtold's answer
(https://mathoverflow.net/a/109085): $L_X\alpha=0$ for every smooth one-form $\alpha$
that annihilates the leaf directions. He conjectures that this necessary condition suffices
for $X$ to be the velocity of a smooth family of leaf-tangent maps through $f$.

Scope: narrower than the question. main states sufficiency of the proposed tangent-space test at the unit-circle inclusion for the specified codimension-one foliation of the punctured plane. The necessity direction, other maps and foliations, and existence of a Fréchet manifold structure are outside this statement.

`main` states that every smooth relative field at this inclusion that passes the test
is the initial velocity of some smooth family of leaf-tangent maps.

Conventions:
* The source is $\mathbb R/(2\pi\mathbb Z)$ and maps and relative fields are represented
  by smooth $2\pi$-periodic functions on its covering line. The target is the plane
  with the origin removed. Its tangent bundle is trivialized by the ambient plane
  coordinates. The base map is $f(x)=(\cos x,\sin x)$.
* For $s=|p|^2$ and $J(p_1,p_2)=(-p_2,p_1)$, the leaf directions are the real span of
  the smooth vector field $T(p)=(s-1)^2p+sJp$. It is nowhere zero on the target, so
  its local flow gives a smooth codimension-one foliation. At $s=1$ its leaf is the
  unit circle. On the connected source, pointwise tangency to these directions
  is equivalent to each map having image in one leaf, as clarified by the asker.
* A one-form is represented by its two smooth coefficient functions on the open
  punctured plane, paired with a vector by the dot product. Values at the origin
  can be assigned arbitrarily. On the angular coordinate vector, Cartan's formula
  for $L_X\alpha$ gives $Db(f(x))[X(x)]\cdot f'(x)+b(f(x))\cdot X'(x)$.
  The terms $Db(f(x))[f'(x)]\cdot X(x)$ from the two Cartan summands cancel.
* A deformation is smooth jointly in time and angle on $U\times\mathbb R$, for
  some open real neighborhood $U$ of zero. Its slices are periodic with values
  in the target and their angular derivatives lie in the respective leaf directions.
  The leaf containing the image may depend on time. All smoothness indices are $C^\infty$.
-/

open Set
open scoped ContDiff

namespace OMA.S_mo_108963

abbrev Point := ℝ × ℝ

def radiusSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

def punctured : Set Point := {p | 0 < radiusSq p}

def dot (p v : Point) : ℝ := p.1 * v.1 + p.2 * v.2

def rotate (p : Point) : Point := (-p.2, p.1)

def field (p : Point) : Point :=
  ((radiusSq p - 1)^2 * p.1 - radiusSq p * p.2,
    (radiusSq p - 1)^2 * p.2 + radiusSq p * p.1)

noncomputable def period : ℝ := 2 * Real.pi

noncomputable def base (x : ℝ) : Point := (Real.cos x, Real.sin x)

/-- The coordinate coefficients of a smooth one-form annihilating the leaves. -/
def SmoothAnnihilator (b : Point → Point) : Prop :=
  ContDiffOn ℝ ∞ b punctured ∧ ∀ p ∈ punctured, dot (b p) (field p) = 0

/-- Vanishing of the relative Lie derivative for every smooth annihilating form. -/
def PassesTest (X : ℝ → Point) : Prop :=
  ∀ b : Point → Point, SmoothAnnihilator b → ∀ x : ℝ,
    dot (fderiv ℝ b (base x) (X x)) (deriv base x) +
      dot (b (base x)) (deriv X x) = 0

/-- Realizability as the initial velocity of a local smooth family through the base map. -/
def IsDeformationVelocity (X : ℝ → Point) : Prop :=
  ∃ (U : Set ℝ) (F : Point → Point),
    IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)) ∧
    (∀ x, F (0, x) = base x) ∧
    (∀ t ∈ U, Function.Periodic (fun x => F (t, x)) period) ∧
    (∀ t ∈ U, ∀ x : ℝ, F (t, x) ∈ punctured ∧
      ∃ a : ℝ, fderiv ℝ F (t, x) (0, 1) = a • field (F (t, x))) ∧
    (∀ x, HasDerivAt (fun t => F (t, x)) (X x) 0)

theorem main : ∀ X : ℝ → Point, ContDiff ℝ ∞ X → Function.Periodic X period →
    PassesTest X → IsDeformationVelocity X := by
  sorry

end OMA.S_mo_108963
