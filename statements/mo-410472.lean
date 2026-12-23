import Mathlib

/-!
# Symplectic orbits in projective Hilbert spaces are simply connected

Source: https://mathoverflow.net/questions/410472
Asked by jvnv. Credit: @evnsnclr

For a connected Lie group with an irreducible unitary representation on an
infinite-dimensional complex Hilbert space, is every symplectic projective orbit
through a nonzero smooth vector simply connected?

The opening sentence uses Lie group in the usual finite-dimensional real sense,
with a Hausdorff, second-countable smooth manifold. A unitary representation is a
homomorphism to the complex-linear surjective isometries, with continuous vector
orbit maps. Irreducibility is tested on closed invariant complex subspaces, as
usual for unitary representations. The opening sentence specifies an
infinite-dimensional Hilbert space, so the space is complete. The use of
complex lines in the next sentence fixes the scalar field. A smooth vector
has a smooth vector orbit map.

The sentence describing the orbit as a smooth immersed submanifold gives the
orbit its homogeneous-space topology. The quotient is by the stabilizer of
the complex line of the vector, as specified by the projective action in the
question. The asker's comment on the answer specifies general connected Lie
groups.

For the sentence defining a symplectic orbit, restrict the projective Hilbert
space's Fubini–Study form to the immersed orbit. At the identity, the image of
the orbit differential is represented horizontally in the orthogonal complement
of the vector by projecting the derivative of the vector orbit map. On this
space the form is the imaginary part of the complex inner product, up to a
nonzero common factor. The restricted form is closed and unitary invariance
reduces nondegeneracy on the orbit to nondegeneracy on this image. The condition
below tests this by requiring the radical of the pulled-back pairing to be the
kernel of the horizontal derivative.
See Lisiecki, sections 2.1 and 2.3–2.5 of the paper cited as [2] in the question.
https://www.numdam.org/item/AIHPA_1990__53_2_245_0/

The numerical check used the complex affine group action on L²(ℂ) given by
(a, b) · f(z) = |a| exp(i Re(bz)) f(az), with a normalized Gaussian vector
of amplitude proportional to exp(-|z - 1|² / 2).
Grid quadrature on [-8, 8]² in coordinates centered at 1, with spacing 0.05,
matched the Gaussian moment calculation within 1.4 × 10⁻¹⁴ for the horizontal
pairing on the two translations, dilation, and rotation.
In that basis the entries above the diagonal are zero except for 1/2
on the real translation and dilation and -1/2 on the imaginary translation
and rotation.
-/

namespace OMA.S_mo_410472

open scoped Manifold ContDiff InnerProductSpace LinearAlgebra.Projectivization

section

variable {G E H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def IsIrreducible (ρ : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
    (∀ (g : G) (w : H), w ∈ W → ρ g w ∈ W) → W = ⊥ ∨ W = ⊤

noncomputable def lineStabilizer (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H)
    (hv : v ≠ 0) : Subgroup G :=
  let toGeneralLinearGroup : G →* LinearMap.GeneralLinearGroup ℂ H :=
    { toFun := fun g => LinearMap.GeneralLinearGroup.ofLinearEquiv (ρ g).toLinearEquiv
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  (MulAction.stabilizer (LinearMap.GeneralLinearGroup ℂ H)
    (Projectivization.mk ℂ v hv)).comap toGeneralLinearGroup

noncomputable def horizontalDerivative (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H)
    (X : TangentSpace 𝓘(ℝ, E) (1 : G)) : H :=
  let w : H := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (fun g => ρ g v) 1 X
  w - (⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ) • v

def IsSymplecticOrbit (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (v : H) : Prop :=
  ∀ X : TangentSpace 𝓘(ℝ, E) (1 : G),
    (∀ Y : TangentSpace 𝓘(ℝ, E) (1 : G),
      (⟪horizontalDerivative ρ v X, horizontalDerivative ρ v Y⟫_ℂ).im = 0) →
    horizontalDerivative ρ v X = 0

theorem main :
    ∀ [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G]
    [CompleteSpace H] (hInfinite : ¬ FiniteDimensional ℂ H)
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (hContinuous : ∀ w : H, Continuous fun g => ρ g w)
    (hIrreducible : IsIrreducible ρ) (v : H) (hv : v ≠ 0)
    (hSmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (fun g => ρ g v))
    (hSymplectic : IsSymplecticOrbit (E := E) ρ v),
    SimplyConnectedSpace (G ⧸ lineStabilizer ρ v hv) := by
  sorry

end

end OMA.S_mo_410472
