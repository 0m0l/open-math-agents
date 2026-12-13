import Mathlib

/-!
# Tangent space to the space of compatible almost complex structures

Source: https://mathoverflow.net/questions/255286
Asker: Hang
Credit: @evnsnclr

At a C^k almost complex structure J compatible with the symplectic form ω, the
tangent vectors to the space of compatible structures are exactly the C^k
endomorphism sections Y that anticommute with J and are infinitesimally symplectic
on every tangent fiber.

The opening sentence explicitly permits compact M. A symplectic manifold here
is a smooth finite-dimensional Hausdorff real manifold without boundary with a
smooth closed nondegenerate alternating two-form. In the sentence defining
the C^k space, k is a nonnegative integer, as in the Banach-manifold setting.
Compatibility in that sentence includes positivity of ω(v, Jv) for nonzero v.
The curve sentence has a sign typo in the square of J_t. The standard almost
complex convention J_t² = −id is used.

The expansion J_t = J + tY + o(t) in the question is interpreted in the
usual C^k topology of sections. The tangent space is represented in the ambient
endomorphism sections by velocities of curves through J. Convergence in C^k
is expressed by uniform convergence of coordinate derivatives through order k
on compact subsets of each chart. This describes the topology of the C^k norm
on a compact base without making a choice of that norm.

Not stated here: the preference for explicit local coordinates is a request for
a method of proof of this identification.

Numerical controls used constant fiber matrices in real dimensions 2 and 4.
The two equations had joint kernel dimensions 2 and 6, respectively, and
excluded the identity. For a direction in each kernel, the chart from Chris
Gerig's comment preserved J² = −id, ω and positivity at sampled parameters.
The central difference quotient agreed with Y to Frobenius error below 2 × 10⁻⁹
in both cases.
-/

namespace OMA.S_mo_255286

open Bundle Filter Set
open scoped ContDiff Manifold Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

abbrev EndSection :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x

abbrev TwoForm :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ

variable [IsManifold 𝓘(ℝ, E) ∞ M]

noncomputable def endInChart (A : EndSection (E := E) (M := M)) (p : M) (z : E) : E →L[ℝ] E :=
  let x := (chartAt E p).symm z
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  (e.continuousLinearMapAt ℝ x).comp ((A x).comp (e.symmL ℝ x))

noncomputable def formInChart (omega : TwoForm (E := E) (M := M)) (p : M) (z : E) :
    E [⋀^Fin 2]→L[ℝ] ℝ :=
  let x := (chartAt E p).symm z
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  (omega x).compContinuousLinearMap (e.symmL ℝ x)

def IsSymplectic (omega : TwoForm (E := E) (M := M)) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (formInChart omega p) (chartAt E p).target) ∧
  (∀ p z, z ∈ (chartAt E p).target → extDeriv (formInChart omega p) z = 0) ∧
  (∀ x v, (∀ w, omega x ![v, w] = 0) → v = 0)

def IsCk (k : ℕ) (A : EndSection (E := E) (M := M)) : Prop :=
  ∀ p, ContDiffOn ℝ k (endInChart A p) (chartAt E p).target

def compatibleStructures (k : ℕ) (omega : TwoForm (E := E) (M := M)) :
    Set (EndSection (E := E) (M := M)) :=
  {J | IsCk k J ∧
    ∀ x, (∀ v, J x (J x v) = -v) ∧
      (∀ v w, omega x ![J x v, J x w] = omega x ![v, w]) ∧
      (∀ v ≠ 0, 0 < omega x ![v, J x v])}

def HasCkVelocityAtZero (k : ℕ)
    (γ : ℝ → EndSection (E := E) (M := M)) (Y : EndSection (E := E) (M := M)) :
    Prop :=
  ∀ (p : M) (K : Set E), IsCompact K → K ⊆ (chartAt E p).target →
    ∀ m : ℕ, m ≤ k →
      TendstoUniformlyOn
        (fun t => iteratedFDeriv ℝ m (fun z => t⁻¹ •
          (endInChart (γ t) p z - endInChart (γ 0) p z)))
        (iteratedFDeriv ℝ m (endInChart Y p)) (𝓝[≠] (0 : ℝ)) K

def tangentVelocities (k : ℕ) (S : Set (EndSection (E := E) (M := M)))
    (J : EndSection (E := E) (M := M)) : Set (EndSection (E := E) (M := M)) :=
  {Y | IsCk k Y ∧ ∃ γ : ℝ → EndSection (E := E) (M := M),
    γ 0 = J ∧ (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S) ∧ HasCkVelocityAtZero k γ Y}

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
      (k : ℕ) (omega : TwoForm (E := E) (M := M)), IsSymplectic omega →
    ∀ J ∈ compatibleStructures k omega,
    tangentVelocities k (compatibleStructures k omega) J =
      {Y | IsCk k Y ∧ ∀ x,
        (J x).comp (Y x) + (Y x).comp (J x) = 0 ∧
        ∀ v w, omega x ![Y x v, w] + omega x ![v, Y x w] = 0} := by
  sorry

end OMA.S_mo_255286
