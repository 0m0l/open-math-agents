import Mathlib

/-!
# A convergent logarithmic expansion at the collision of the two branch points

Source: https://mathoverflow.net/questions/499712
Credit: @Cameron-Lyons

We use the six roots and u exactly as printed in the question, treating their
expressions as exact functions. In particular e₆ = −e₁ here. In the cited paper
(https://arxiv.org/abs/hep-th/9505150, Appendix A, pp. 47–48) the roots are
approximations, the two coefficients in e₆ are interchanged, and the displayed
period has an additional normalization. The quoted real constant −3 is not
the value of the unnormalized integral for arbitrary c₀ and c₁.

A path and a sheet are necessary for a complex Abelian integral. Write v=(p,q)
for (δ₊,δ₋), put h²=−p/3 and label e₂=m−h, e₃=m+h. Thus the choice of h records
the sign of the first square root. The other pair enters only through its
quadratic factor. For h small positive and q small real we take the straight
interval e₁ to e₂ with the positive imaginary square root of the sextic inside.
For complex parameters we specify its continuation below using Log h on the
chosen sheet. The two parameterizations meet at x=m−(1+h²)/2. The tip path is
traversed backwards. Both integrals use the ordinary derivative of the path.
We verify endpoints, continuous matching square roots, their squares, nonvanishing
in the interiors, and integrability up to both branch points.

The result is an exact all-orders asymptotic formula. After multiplication by i
the answer is A(v) − B(v) Log h. A and B are holomorphic at (0,0) and are given
by explicit nonsingular integrals on a fixed interval and circle. Thus their
ordinary convergent Taylor series supply every coefficient, also when the two
parameters approach zero at very different rates. We give the leading log
coefficient and the constant at c₀=3 as checks on normalization.
-/

namespace OMA.S_mo_499712

open Set MeasureTheory
open scoped Real

noncomputable section

abbrev V := ℂ × ℂ

def a (v : V) := -v.1 / 3
def e₁ (v : V) := -2 * (1 - v.1/12 - v.2/36)
def m (v : V) := -1 + v.1/36 + v.2/12
def b (v : V) := 1 - v.1/12 - v.2/36
def e₆ (v : V) := 2 * (1 - v.1/12 - v.2/36)
def d (v : V) := m v - e₁ v
def r (v : V) := (1 + a v)/2
def spanX (v : V) := d v - r v

def num (c₀ c₁ : ℂ) (v : V) (x : ℂ) :=
  3*x^3 - x * (c₀ + c₁ * (v.1 + v.2))

def sextic (v : V) (x : ℂ) :=
  (x - e₁ v) * ((x - m v)^2 + v.1/3) * ((x - b v)^2 + v.2/3) * (x - e₆ v)

def other (v : V) (t : ℂ) :=
  Complex.sqrt (e₆ v - m v + t) * Complex.sqrt ((b v - m v + t)^2 + v.2/3)

def root (v : V) (u : ℂ) :=
  u * Complex.sqrt (1 - a v / u^2)

def outerX (v : V) (s : ℂ) := e₁ v + spanX v * s^2
def outerT (v : V) (s : ℂ) := m v - outerX v s
def outerY (v : V) (s : ℂ) :=
  Complex.I * (Complex.sqrt (spanX v) * s) * other v (outerT v s) * root v (outerT v s)

def radial (h : ℂ) (s : ℝ) := Complex.exp ((1 - (s : ℂ)) * Complex.log h)
def tipT (v : V) (h : ℂ) (s : ℝ) := (radial h s + a v / radial h s)/2
def tipX (v : V) (h : ℂ) (s : ℝ) := m v - tipT v h s
def tipY (v : V) (h : ℂ) (s : ℝ) :=
  Complex.I * Complex.sqrt (d v - tipT v h s) * other v (tipT v h s) *
    ((radial h s - a v / radial h s)/2)

def pull (c₀ c₁ : ℂ) (v : V) (X Y : ℝ → ℂ) (s : ℝ) :=
  num c₀ c₁ v (X s) / Y s * deriv X s

def branch (v : V) (X Y : ℝ → ℂ) : Prop :=
  DifferentiableOn ℝ X (Icc 0 1) ∧ ContinuousOn Y (Icc 0 1) ∧
  (∀ s ∈ Icc (0:ℝ) 1, Y s ^ 2 = sextic v (X s)) ∧
  ∀ s ∈ Ioc (0:ℝ) 1, Y s ≠ 0

def pathOK (c₀ c₁ : ℂ) (v : V) (h : ℂ) : Prop :=
  let X := fun s : ℝ => outerX v s
  let Y := fun s : ℝ => outerY v s
  X 0 = e₁ v ∧ tipX v h 0 = m v - h ∧ X 1 = tipX v h 1 ∧ Y 1 = tipY v h 1 ∧
    branch v X Y ∧ branch v (tipX v h) (tipY v h) ∧
    IntegrableOn (pull c₀ c₁ v X Y) (Ioc 0 1) ∧
    IntegrableOn (pull c₀ c₁ v (tipX v h) (tipY v h)) (Ioc 0 1)

def period (c₀ c₁ : ℂ) (v : V) (h : ℂ) :=
  (∫ s in Ioc (0:ℝ) 1,
    pull c₀ c₁ v (fun t => outerX v t) (fun t => outerY v t) s) -
  ∫ s in Ioc (0:ℝ) 1, pull c₀ c₁ v (tipX v h) (tipY v h) s

def outer (c₀ c₁ : ℂ) (v : V) (s : ℂ) :=
  2 * Complex.sqrt (spanX v) * num c₀ c₁ v (outerX v s) /
    (other v (outerT v s) * root v (outerT v s))

def profile (c₀ c₁ : ℂ) (v : V) (t : ℂ) :=
  num c₀ c₁ v (m v - t) / (Complex.sqrt (d v - t) * other v t)

def adjust (v : V) (u : ℂ) :=
  Complex.log (1 - a v / (u + root v u)) - Complex.log (1 - 1 / (u + root v u))

def avg (f : ℂ → ℂ) := (2 * Real.pi * Complex.I)⁻¹ * ∮ u in C(0, 3/4), f u

def regular (c₀ c₁ : ℂ) (v : V) :=
  (∫ s in Ioc (0:ℝ) 1, outer c₀ c₁ v s) +
  avg (fun u => profile c₀ c₁ v u / root v u * adjust v u)

def residue (c₀ c₁ : ℂ) (v : V) :=
  avg (fun u => profile c₀ c₁ v u / root v u)

theorem main :
    ∀ c₀ c₁ : ℂ, ∃ ε : ℝ, 0 < ε ∧
      DifferentiableOn ℂ (regular c₀ c₁) (Metric.ball 0 ε) ∧
      DifferentiableOn ℂ (residue c₀ c₁) (Metric.ball 0 ε) ∧
      residue c₀ c₁ 0 = (c₀-3) / (2 * Complex.sqrt 3) ∧
      regular 3 c₁ 0 = -3 * Complex.sqrt 3 ∧
      ∀ v ∈ Metric.ball (0 : V) ε, ∀ h : ℂ, h ≠ 0 → h^2 = a v →
        pathOK c₀ c₁ v h ∧
        Complex.I * period c₀ c₁ v h = regular c₀ c₁ v - residue c₀ c₁ v * Complex.log h := by
  sorry

end

end OMA.S_mo_499712
