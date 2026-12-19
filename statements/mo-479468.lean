import Mathlib

open scoped Bundle Manifold ContDiff

namespace Mo479468Flat
noncomputable section

def coord {x : ℝ} (u : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x) : ℝ :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) x u

/-- The chart's constant unit vector, transported to the actual tangent fiber. -/
def unitSection (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1

/-- The flat connection expressed as a covariant derivative in the canonical frame
along a curve. The fiber over a parameter is the tangent space at its image. -/
noncomputable def alongCurve (c : ℝ → ℝ) (W : ∀ s : ℝ, TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s))
    (s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s) :=
  deriv (fun r : ℝ => coord (W r)) s

/-- A curve's geometric velocity uses the differential in the parameter direction 1. -/
def curveVelocity (c : ℝ → ℝ) (s : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (c s) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c s (unitSection s)

end
end Mo479468Flat

open scoped Bundle Manifold ContDiff
open Mo479468Flat

namespace OMA.S_mo_479468
noncomputable section

def boundary (h : ℝ → ℝ) : ℝ := h 1 - h 0

def tangentT (a : ℝ → ℝ → ℝ) (s t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (a s t) :=
  curveVelocity (a s) t

def tangentV (a : ℝ → ℝ → ℝ) (s t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (a s t) :=
  curveVelocity (fun r => a r t) s

def alongT (a : ℝ → ℝ → ℝ) (s t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (a s t) :=
  alongCurve (a s) (tangentT a s) t

def alongVofT (a : ℝ → ℝ → ℝ) (s t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (M := ℝ) (a s t) :=
  alongCurve (fun r => a r t) (fun r => tangentT a r t) s

def tangentEnergy (a : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, inner ℝ (tangentT a s t) (tangentT a s t) / 2

def quotedBoundary (a : ℝ → ℝ → ℝ) : ℝ :=
  -boundary (fun t => inner ℝ (tangentV a 0 t) (alongVofT a 0 t))

/-- The contribution of the moving endpoints discarded in equation (1) on p. 206. -/
def accelerationBoundary (a : ℝ → ℝ → ℝ) : ℝ :=
  boundary (fun t => inner ℝ
    (alongCurve (fun r => a r t) (fun r => tangentV a r t) 0) (tangentT a 0 t))

/-- The energy of the two-parameter family `α(u + v, t)` used in the book. -/
def mixedEnergy (a : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  tangentEnergy a (u + v)

def correctedBoundary (a : ℝ → ℝ → ℝ) : ℝ :=
  boundary (fun t => deriv (fun s => inner ℝ (tangentV a s t) (tangentT a s t)) 0)

/-- Counterexample to the freely moving endpoint specialization in the question.
The energy is its actual Riemannian energy on the real manifold, and the
boundary expressions are formed from its tangent fields and flat connection. The separate mixed energy
is that of the two-parameter variation used by Spivak on pp. 205–208.
See https://mathoverflow.net/questions/479468. -/
theorem main :
    ∃ a : ℝ → ℝ → ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => a p.1 p.2) ∧
      (∀ s t, alongT a s t = 0) ∧
      (∀ s t, tangentT a s t ≠ 0) ∧
      deriv (tangentEnergy a) 0 = 0 ∧
      deriv (deriv (tangentEnergy a)) 0 = 2 ∧
      deriv (fun u => deriv (mixedEnergy a u) 0) 0 = 2 ∧
      quotedBoundary a = 0 ∧
      accelerationBoundary a = 2 ∧
      correctedBoundary a = deriv (deriv (tangentEnergy a)) 0 := by
  sorry

end
end OMA.S_mo_479468
