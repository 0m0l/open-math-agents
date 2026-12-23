import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Holomorphic canonical sections on compact HKT manifolds

Source: https://mathoverflow.net/questions/330182
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The first question asks whether a nontrivial canonical bundle of a compact
HKT manifold can have a nonzero holomorphic section. We state the vanishing
alternative. On complex coordinate charts for I, the quaternionic structure
is specified by an anticommuting J, with K = IJ. The HKT condition is
∂(ω_J + i ω_K) = 0. Canonical sections are represented by their holomorphic
coefficients relative to the coordinate volume forms.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_330182

abbrev Coordinates (n : ℕ) := Fin (2 * n) → ℂ

abbrev Chart (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] :=
  {e : OpenPartialHomeomorph M (Coordinates n) // e ∈ ChartedSpace.atlas (H := Coordinates n) (M := M)}

abbrev Endomorphism (n : ℕ) := Coordinates n →L[ℝ] Coordinates n

abbrev Bilinear (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ

/-- The Nijenhuis tensor evaluated on the constant vector fields u and v. -/
noncomputable def nijenhuis {n : ℕ} (A : Coordinates n → Coordinates n → Coordinates n)
    (x u v : Coordinates n) : Coordinates n :=
  fderiv ℝ (fun y => A y v) x (A x u) - fderiv ℝ (fun y => A y u) x (A x v) +
    A x (fderiv ℝ (fun y => A y u) x v) - A x (fderiv ℝ (fun y => A y v) x u)

/-- Twice the derivative in the (1,0) direction represented by v. -/
noncomputable def holomorphicDirection {n : ℕ} (f : Coordinates n → ℂ)
    (x v : Coordinates n) : ℂ :=
  fderiv ℝ f x v - Complex.I * fderiv ℝ f x (Complex.I • v)

/-- The local (2,0)-form given by the J and K fundamental forms. -/
noncomputable def omega {n : ℕ} (J : Coordinates n → Endomorphism n)
    (g : Coordinates n → Bilinear n) (x u v : Coordinates n) : ℂ :=
  (g x (J x u) v : ℂ) + Complex.I * (g x (Complex.I • J x u) v : ℂ)

/-- A hyperhermitian metric with ∂-closed HKT form in the complex atlas. -/
structure HKT (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] where
  J : Chart n M → Coordinates n → Endomorphism n
  g : Chart n M → Coordinates n → Bilinear n
  smoothJ (e : Chart n M) : ContDiffOn ℝ ∞ (J e) e.val.target
  smoothMetric (e : Chart n M) : ContDiffOn ℝ ∞ (g e) e.val.target
  transition (e f : Chart n M) (p : M) (u v : Coordinates n) :
    p ∈ e.val.source → p ∈ f.val.source →
      let T := fderiv ℂ (f.val ∘ e.val.symm) (e.val p)
      T (J e (e.val p) u) = J f (f.val p) (T u) ∧
        g e (e.val p) u v = g f (f.val p) (T u) (T v)
  quaternionic (e : Chart n M) (x u : Coordinates n) : x ∈ e.val.target →
    J e x (J e x u) = -u ∧ J e x (Complex.I • u) = -(Complex.I • J e x u)
  hermitian (e : Chart n M) (x u v : Coordinates n) : x ∈ e.val.target →
    g e x u v = g e x v u ∧
      (u ≠ 0 → 0 < g e x u u) ∧
      g e x (Complex.I • u) (Complex.I • v) = g e x u v ∧
      g e x (J e x u) (J e x v) = g e x u v
  integrable (e : Chart n M) (x u v : Coordinates n) : x ∈ e.val.target →
    nijenhuis (fun y w => J e y w) x u v = 0 ∧
      nijenhuis (fun y w => Complex.I • J e y w) x u v = 0
  closedForm (e : Chart n M) (x u v w : Coordinates n) : x ∈ e.val.target →
    holomorphicDirection (fun y => omega (J e) (g e) y v w) x u +
      holomorphicDirection (fun y => omega (J e) (g e) y w u) x v +
      holomorphicDirection (fun y => omega (J e) (g e) y u v) x w = 0

/-- Holomorphic coefficients of a global section of the complex canonical bundle. -/
def IsCanonicalSection {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] (s : Chart n M → Coordinates n → ℂ) : Prop :=
  (∀ e, DifferentiableOn ℂ (s e) e.val.target) ∧
  ∀ (e f : Chart n M) (p : M), p ∈ e.val.source → p ∈ f.val.source →
    s e (e.val p) = (fderiv ℂ (f.val ∘ e.val.symm) (e.val p)).toLinearMap.det * s f (f.val p)

/-- If the canonical bundle is holomorphically nontrivial, its section space vanishes. -/
theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M],
      Nonempty (HKT n M) →
      (¬ ∃ s, IsCanonicalSection (n := n) (M := M) s ∧
        ∀ e, ∀ x ∈ e.val.target, s e x ≠ 0) →
      ∀ s, IsCanonicalSection (n := n) (M := M) s → ∀ e, ∀ x ∈ e.val.target, s e x = 0 := by
  sorry

end OMA.S_mo_330182
