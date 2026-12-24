import Mathlib

open Set Filter Topology
open scoped ContDiff

namespace OMA.S_mo_132847

/-- Smooth embedded circle R/Z in contact three-space. u and v are the
velocity coordinates in the frame (∂x + y∂z, ∂y) of the contact plane. -/
structure Knot where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  sx : ContDiff ℝ ∞ x
  sy : ContDiff ℝ ∞ y
  sz : ContDiff ℝ ∞ z
  su : ContDiff ℝ ∞ u
  sv : ContDiff ℝ ∞ v
  px : Function.Periodic x 1
  py : Function.Periodic y 1
  pz : Function.Periodic z 1
  pu : Function.Periodic u 1
  pv : Function.Periodic v 1
  dx : ∀ t, HasDerivAt x (u t) t
  dy : ∀ t, HasDerivAt y (v t) t
  contact : ∀ t, HasDerivAt z (y t * u t) t
  regular : ∀ t, u t = 0 → v t ≠ 0
  embedded : ∀ a b, x a = x b → y a = y b → z a = z b → ∃ n : ℤ, a - b = n

/-- Smooth families of Legendrian embeddings, with time restricted to [0,1].
Smoothness is required jointly in time and the circle parameter on this strip. -/
def Step (K L : Knot) : Prop :=
  ∃ F : ℝ → Knot, F 0 = K ∧ F 1 = L ∧
    ∀ f ∈ ({Knot.x, Knot.y, Knot.z} : Set (Knot → ℝ → ℝ)),
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (F p.1) p.2) (Icc (0:ℝ) 1 ×ˢ univ)

def Isotopic := Relation.EqvGen Step

/-- Ordinary semicubical cusps. Crossings do not cut the parametrized arcs. -/
def Ordinary (K : Knot) : Prop := ∀ t, K.u t = 0 → deriv K.u t ≠ 0

/-- At regular parameters p is the arc label. At a cusp p records the
lower incident label. The upper germ is precisely the one with u*v(c)>0:
the two slopes dz/dx = y separate in the order given by v(c) on a
right-opening cusp and the height order reverses on a left-opening one.
Equivalently the cubic coefficient of z-y(c)x is u'(c)v(c)/3. -/
def Potential (K : Knot) (p : ℝ → ℤ) : Prop :=
  Function.Periodic p 1 ∧
  (∀ t, K.u t ≠ 0 → ∀ᶠ r in 𝓝 t, p r = p t) ∧
  (∀ t, K.u t = 0 → ∀ᶠ r in 𝓝 t, K.u r ≠ 0 →
    p r = p t + if 0 < K.u r * K.v t then 1 else 0)

def Binary (K : Knot) : Prop :=
  ∃ p, Potential K p ∧ (∀ t, p t = 0 ∨ p t = 1) ∧
    ∀ t, K.u t = 0 → p t = 0

/-- The integer lift criterion for rotation zero from the question. -/
def RotationZero (K : Knot) : Prop :=
  ∃ L, Isotopic K L ∧ Ordinary L ∧ ∃ p, Potential L p

/-- The directed tangent of the Lagrangian projection misses an open arc
of the unit circle. Parametrize rays off the horizontal by (-b,1) and
(b,-1), using the sign of s to select which of these two rays is omitted. -/
def Gap (K : Knot) : Prop :=
  ∃ (s a d : ℝ), s ≠ 0 ∧ a < d ∧ ∀ b ∈ Ioo a d, ∀ t,
    K.u t + b * K.v t = 0 → 0 < s * K.v t



theorem main : ∀ K : Knot,
    (RotationZero K ∧ ∃ L, Isotopic K L ∧ Ordinary L ∧ Binary L) ↔
    (∃ M, Isotopic K M ∧ Gap M) := by sorry

end OMA.S_mo_132847
