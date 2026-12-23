import Mathlib

open scoped ContDiff Manifold Topology
namespace OMA.S_mo_159713
namespace AH

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

-- Tangent vectors are expressed in the preferred chart at their base point.
noncomputable def reg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) (x : M) : Prop :=
  ContDiffAt ℝ ∞ (f ∘ (chartAt E x).symm) (chartAt E x x)

noncomputable def diff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (f : M → ℂ) (x : M) : E →L[ℝ] ℂ :=
  fderiv ℝ (f ∘ (chartAt E x).symm) (chartAt E x x)

-- Scalar test for a smooth germ of a vector field (local coordinates suffice).
noncomputable def FieldAt (X : M → E) (x : M) : Prop :=
  ∀ f : M → ℂ, reg E f x → reg E (fun y => diff E f y (X y)) x

-- Darboux presentation: the preferred charts have constant symplectic form
-- locally. The differential below moves from x-chart to y-chart coordinates.
structure Base (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  form : M → E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  alt : ∀ x v, form x v v = 0
  nd : ∀ x v, (∀ w, form x v w = 0) → v = 0
  darboux : ∀ x, ∀ᶠ y in 𝓝 x,
    let t := fderiv ℝ (chartAt E y ∘ (chartAt E x).symm) (chartAt E x y)
    ∀ v w, form y (t v) (t w) = form x v w

structure Almost (B : Base E M) where
  J : M → E →ₗ[ℝ] E
  sq : ∀ x v, J x (J x v) = -v
  symp : ∀ x v w, B.form x (J x v) (J x w) = B.form x v w
  pos : ∀ x v, v ≠ 0 → 0 < B.form x v (J x v)
  smooth : ∀ x X, FieldAt X x → FieldAt (fun y => J y (X y)) x

noncomputable def area (z w : ℂ) := z.re * w.im - z.im * w.re

-- Real symplectic plane bundle by descent. One chart centered at each
-- point, with no finiteness assumption. T i j sends j-coordinates to i.
structure Plane (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  U : M → Set M
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i
  T : M → M → M → ℂ ≃ₗ[ℝ] ℂ
  smooth : ∀ i j x, x ∈ U i → x ∈ U j → ∀ z, reg E (fun y => T i j y z) x
  symp : ∀ i j x, x ∈ U i → x ∈ U j → ∀ z w, area (T i j x z) (T i j x w) = area z w
  cocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ∀ z,
    T i j x (T j k x z) = T i k x z

noncomputable def logD (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    (s : M → ℂ) (x : M) (v : E) := diff E s x v / s x

-- A compatible J_L is multiplication by I in these symplectic frames.
-- Shrinking at each point permits arbitrary local witnesses.
structure Reduction (L : Plane E M) where
  V : M → Set M
  op : ∀ i, IsOpen (V i)
  mem : ∀ i, i ∈ V i
  sub : ∀ i, V i ⊆ L.U i
  P : M → M → ℂ ≃ₗ[ℝ] ℂ
  smooth : ∀ i x, x ∈ V i → ∀ z, reg E (fun y => P i y z) x
  symp : ∀ i x, x ∈ V i → ∀ z w, area (P i x z) (P i x w) = area z w
  g : M → M → M → ℂ
  coord : ∀ i j x, x ∈ V i → x ∈ V j → ∀ z,
    L.T i j x (P j x z) = P i x (g i j x * z)
  regular : ∀ i j x, x ∈ V i → x ∈ V j → reg E (g i j) x
  unitary : ∀ i j x, x ∈ V i → x ∈ V j → ‖g i j x‖ = 1

variable {B : Base E M} {L : Plane E M}

-- In unitary frames ∇ = d + I A, with A a real one-form.
structure Connection (R : Reduction L) where
  A : M → M → E →ₗ[ℝ] ℝ
  smooth : ∀ i x, x ∈ R.V i → ∀ X, FieldAt X x → reg E (fun y => A i y (X y)) x
  glue : ∀ i j x, x ∈ R.V i → x ∈ R.V j → ∀ v,
    A j x v = A i x v + (logD E (R.g i j) x v).im

noncomputable def cov {R : Reduction L} (C : Connection R) (i : M) (s : M → ℂ) (x : M) (v : E) :=
  diff E s x v + Complex.I * C.A i x v * s x

noncomputable def unitsOn (R : Reduction L) (s : M → M → ℂ) :=
  ∀ i x, x ∈ R.V i → reg E (s i) x ∧ s i x ≠ 0

noncomputable def ExistsAH (B : Base E M) (L : Plane E M) : Prop :=
  ∃ (J : Almost B) (R : Reduction L) (C : Connection R) (s : M → M → ℂ),
    unitsOn R s ∧ ∀ i x, x ∈ R.V i → ∀ v,
      (cov C i (s i) x v + Complex.I * cov C i (s i) x (J.J x v)) / 2 = 0

-- Čech image condition, written with representatives, without a connection.
-- The smooth coboundary changes the unitary transitions to a cocycle
-- of nowhere-zero J-holomorphic functions.
noncomputable def InImage (B : Base E M) (L : Plane E M) : Prop :=
  ∃ (J : Almost B) (R : Reduction L) (b : M → M → ℂ), unitsOn R b ∧
    ∀ i j x, x ∈ R.V i → x ∈ R.V j →
      let h := fun y => R.g i j y * b j y / b i y
      reg E h x ∧ h x ≠ 0 ∧ ∀ v, diff E h x v + Complex.I * diff E h x (J.J x v) = 0

end AH

-- Descent on T² × ℝ⁶ in the coordinates of its universal cover.
-- Coordinates 0 and 2 have period one.
namespace Torus
noncomputable section
abbrev D := Fin 8 → ℝ
def e (i : Fin 8) : D := Pi.single i 1
def shift (m n : ℤ) (p : D) := p + (m : ℝ) • e 0 + (n : ℝ) • e 2
def dr (f : D → ℝ) (p v : D) := fderiv ℝ f p v
def jj (p a : D) : D :=
  ![-a 1 - p 6 * (a 5 + p 6 * a 1), a 0 - p 6 * a 4, -a 3, a 2,
    -a 5 - p 6 * a 1, a 4 - p 6 * (a 0 - p 6 * a 4), -a 7, a 6]
def omega (a b : D) : ℝ :=
  a 0 * b 1 - a 1 * b 0 + (a 2 * b 3 - a 3 * b 2) +
  (a 4 * b 5 - a 5 * b 4) + (a 6 * b 7 - a 7 * b 6)
def Compatible (w : D → D → ℝ) (J : D → D → D) : Prop :=
  (∀ a, IsLinearMap ℝ (w a)) ∧ (∀ a b, w a b = -w b a) ∧
  (∀ a, (∀ b, w a b = 0) → a = 0) ∧ (∀ p, IsLinearMap ℝ (J p)) ∧
  ContDiff ℝ ∞ (Function.uncurry J) ∧ (∀ p a, J p (J p a) = -a) ∧
  (∀ p a b, w (J p a) (J p b) = w a b) ∧ ∀ p a, a ≠ 0 → 0 < w a (J p a)

-- The frame at p+(m,n) equals the frame at p times exp(i θ).
-- Angles are real lifts, so composition is modulo 2πℤ.
abbrev Angles := ℤ → ℤ → D → ℝ
def theta : Angles := fun m _ p => 2 * Real.pi * m * p 2
def Bundle (t : Angles) : Prop :=
  (∀ m n, ContDiff ℝ ∞ (t m n)) ∧ ∀ m n r s p, ∃ k : ℤ,
    t m n p + t r s (shift m n p) = t (m+r) (n+s) p + 2 * Real.pi * k

abbrev Potential := D → D → ℝ
def Unitary (t : Angles) (A : Potential) : Prop :=
  (∀ p, IsLinearMap ℝ (A p)) ∧ (∀ a, ContDiff ℝ ∞ (fun p => A p a)) ∧
  ∀ m n p a, A (shift m n p) a = A p a + dr (t m n) p a

-- On every injective sheet use the nowhere-zero local section exp(u).
-- Dividing ∇s by s gives du + i A. These are the two components of 2 ∇^{0,1}s/s.
def LocalFrames (J : D → D → D) (t : Angles) : Prop :=
  ∃ (A : Potential) (u : D → ℝ), Unitary t A ∧ ContDiff ℝ ∞ u ∧
    ∀ p a, dr u p a - A p (J p a) = 0 ∧ A p a + dr u p (J p a) = 0

-- Chern-Weil description of all representatives: for d+iA normalized
-- curvature is -dA/(2π). Adding any global real one-form to A preserves
-- descent and ranges over all exact changes.
def Has11 (J : D → D → D) (t : Angles) : Prop :=
  ∃ (A β : Potential) (F : D → D →ₗ[ℝ] D →ₗ[ℝ] ℝ), Unitary t A ∧
    (∀ p, IsLinearMap ℝ (β p)) ∧ (∀ a, ContDiff ℝ ∞ (fun p => β p a)) ∧
    (∀ m n p, β (shift m n p) = β p) ∧
    (∀ p a b, F p a b = -F p b a) ∧
    (∀ a b, ContDiff ℝ ∞ (fun p => F p a b)) ∧
    (∀ m n p, F (shift m n p) = F p) ∧
    (∀ p a b c, dr (fun q => F q b c) p a + dr (fun q => F q c a) p b +
      dr (fun q => F q a b) p c = 0) ∧
    (∀ p a b, F p (J p a) (J p b) = F p a b) ∧
    ∀ p a b, -2 * Real.pi * F p a b =
      dr (fun q => A q b + β q b) p a - dr (fun q => A q a + β q a) p b
end
end Torus

open Torus

theorem main : (∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (B : AH.Base E M) (L : AH.Plane E M), AH.ExistsAH B L ↔ AH.InImage B L) ∧
    Compatible omega jj ∧ (∀ m n p, jj (shift m n p) = jj p) ∧
    Bundle theta ∧ LocalFrames jj theta ∧ ¬ Has11 jj theta := by sorry

end OMA.S_mo_159713
