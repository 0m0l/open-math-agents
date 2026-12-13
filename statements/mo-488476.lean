import Mathlib

/-!
# Smooth changes of variables for parabolic equations

Source: https://mathoverflow.net/questions/488476

The jet transformation gives the equation after any smooth change of spacetime variables.
For the homogeneous heat equation the differential criterion tests exactly which such
changes preserve every solution. It can be applied separately to each member of a smooth
one-parameter action. A nonzero constant amplitude does not affect the criterion.
-/

namespace OMA.S_mo_488476

open scoped BigOperators ContDiff
open MeasureTheory

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Phase (n : ℕ) := Space n × ℝ

def e {n : ℕ} (i : Fin n) : Phase n := (Pi.single i 1, 0)
def et {n : ℕ} : Phase n := (0, 1)

noncomputable abbrev D {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :=
  fderiv ℝ f

noncomputable abbrev D₂ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :=
  D (D f)

/-- The heat operator acts componentwise on vector-valued functions. -/
noncomputable def heat {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Phase n → F) (z : Phase n) : F :=
  D f z et - ∑ i : Fin n, D₂ f z (e i) (e i)

/-- The spatial gradients of the new time vanish; the new spatial coordinates are caloric;
the spatial Jacobian times its transpose equals the new time derivative times the identity. -/
def HeatCoordinates {n : ℕ} (ψ : Phase n → Phase n) : Prop :=
  ∀ z, (heat ψ z).1 = 0 ∧
    (∀ i, (D ψ z (e i)).2 = 0) ∧
    ∀ j k : Fin n, (∑ i : Fin n, (D ψ z (e i)).1 j * (D ψ z (e i)).1 k) =
      (D ψ z et).2 * (if j = k then 1 else 0)

/-- The formal adjoint of the heat operator on real test functions. -/
noncomputable def adjointHeat {n : ℕ} (φ : Phase n → ℝ) (z : Phase n) : ℝ :=
  -D φ z et - ∑ i : Fin n, D₂ φ z (e i) (e i)

/-- A fixed Lebesgue normalization on spacetime. -/
noncomputable def phaseVolume (n : ℕ) : Measure (Phase n) :=
  (Module.finBasis ℝ (Phase n)).addHaar

/-- Distributional solution represented by a locally integrable function. -/
def WeakCaloric {n : ℕ} (u : Phase n → ℝ) : Prop :=
  LocallyIntegrable u (phaseVolume n) ∧
  ∀ φ : Phase n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, u z * adjointHeat φ z ∂(phaseVolume n)) = 0

theorem main : ∀ {n : ℕ}, 0 < n →
    (∀ (ψ : Phase n → Phase n), ContDiff ℝ 2 ψ →
      ∀ (u : Phase n → ℝ), ContDiff ℝ 2 u → ∀ (c : ℝ) (z v w : Phase n),
      D (fun p => c * u (ψ p)) z v = c * D u (ψ z) (D ψ z v) ∧
      D₂ (fun p => c * u (ψ p)) z v w =
        c * (D₂ u (ψ z) (D ψ z v) (D ψ z w) + D u (ψ z) (D₂ ψ z v w))) ∧
    (∀ (ψ : Phase n → Phase n), ContDiff ℝ 2 ψ → ∀ c : ℝ, c ≠ 0 →
      ((∀ (u : Phase n → ℝ), ContDiff ℝ 2 u → (∀ z, heat u z = 0) →
        ∀ z, heat (fun p => c * u (ψ p)) z = 0) ↔ HeatCoordinates ψ)) ∧
    ∀ (ψ : Phase n ≃ₜ Phase n), ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψ.symm →
      ∀ c : ℝ, c ≠ 0 →
      ((∀ u : Phase n → ℝ, WeakCaloric u → WeakCaloric (fun p => c * u (ψ p))) ↔
        HeatCoordinates ψ) := by
  sorry

end OMA.S_mo_488476
