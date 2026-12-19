import Mathlib

/-!
Source: https://mathoverflow.net/questions/446459

Can the normal-bundle obstruction detect a half-dimensional submanifold that is
Lagrangian for no symplectic form on its ambient manifold? We give an affirmative
example: the unit two-sphere in the first three coordinates of real four-space.
The ambient space admits a symplectic form. The normal bundle has the radial and
fourth-coordinate frame, while the tangent bundle has no continuous nowhere-zero
section. Even a continuous field of nondegenerate alternating forms along the
sphere cannot make its tangent planes isotropic.
-/

namespace OMA.S_mo_446459
open scoped ContDiff

/-- Real four-space, with its first two coordinates written as one complex coordinate. -/
abbrev Ambient := (ℂ × ℝ) × ℝ

/-- The unit two-sphere in the first three coordinates. Its embedding appends zero. -/
abbrev Sphere := {p : ℂ × ℝ // Complex.normSq p.1 + p.2 ^ 2 = 1}

/-- The Euclidean scalar product in the first three coordinates. -/
def dot (p q : ℂ × ℝ) : ℝ := p.1.re * q.1.re + p.1.im * q.1.im + p.2 * q.2

/-- The tangent plane of the embedded sphere at a point. -/
def Tangent (p : Sphere) (u : Ambient) : Prop := u.2 = 0 ∧ dot p.val u.1 = 0

abbrev TwoForm := Ambient [⋀^Fin 2]→L[ℝ] ℝ

noncomputable def pairing (σ : TwoForm) (u v : Ambient) : ℝ := σ ![u, v]

def Nondegenerate (σ : TwoForm) : Prop :=
  ∀ u : Ambient, (∀ v : Ambient, pairing σ u v = 0) → u = 0

theorem main :
    (∃ σ : Ambient → TwoForm,
      ContDiff ℝ ∞ σ ∧ (∀ x, extDeriv σ x = 0) ∧ ∀ x, Nondegenerate (σ x)) ∧
    (∀ p : Sphere, ∀ v : Ambient, ∃! c : ℝ × ℝ,
      Tangent p (v - (c.1 • ((p.val, 0) : Ambient) + c.2 • ((0, 1) : Ambient)))) ∧
    (¬ ∃ V : Sphere → Ambient, Continuous V ∧ ∀ p, Tangent p (V p) ∧ V p ≠ 0) ∧
    (¬ ∃ σ : Sphere → TwoForm,
      Continuous σ ∧ (∀ p, Nondegenerate (σ p)) ∧
        ∀ p u v, Tangent p u → Tangent p v → pairing (σ p) u v = 0) := by
  sorry

end OMA.S_mo_446459
