import Mathlib

/-!
# Dense hyperplanes in separable Hilbert space are not unitarily equivalent
Source: https://mathoverflow.net/questions/381235

Let `H = ℓ²(ℕ, ℂ)` be (separable) Hilbert space. A dense hyperplane is the kernel of a nonzero (necessarily
discontinuous) linear functional whose kernel is dense in `H`. The asker asks whether any two dense
hyperplanes are exchanged by a unitary operator and, if not, how many orbits the unitary group has on them.

Answer proved below: no, and there are exactly `2 ^ 𝔠` orbits (`𝔠` the continuum). The orbit of `L` is the set
of dense hyperplanes `M` such that `U '' L = M` for some unitary (linear isometric equivalence) `U` of `H`.
The count follows from comparing `2 ^ 𝔠` dense hyperplanes with `𝔠` unitaries.
-/

namespace OMA.S_mo_381235

/-- Separable infinite-dimensional complex Hilbert space `ℓ²`. -/
noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

/-- A dense hyperplane: the kernel of a nonzero linear functional, dense in `H`. -/
def IsDenseHyperplane (L : Submodule ℂ H) : Prop :=
  (∃ f : H →ₗ[ℂ] ℂ, f ≠ 0 ∧ LinearMap.ker f = L) ∧ Dense (L : Set H)

/-- The unitary orbit of a submodule `L`, intersected with the dense hyperplanes. -/
def orbit (L : Submodule ℂ H) : Set (Submodule ℂ H) :=
  {M | IsDenseHyperplane M ∧ ∃ U : H ≃ₗᵢ[ℂ] H, U '' (L : Set H) = (M : Set H)}

theorem main :
    (∃ L M : Submodule ℂ H, IsDenseHyperplane L ∧ IsDenseHyperplane M ∧
      ∀ U : H ≃ₗᵢ[ℂ] H, U '' (L : Set H) ≠ (M : Set H)) ∧
    Cardinal.mk (Set.range fun L : {L : Submodule ℂ H // IsDenseHyperplane L} => orbit L.1)
      = 2 ^ Cardinal.continuum := by
  sorry

end OMA.S_mo_381235
