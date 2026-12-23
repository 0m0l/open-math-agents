import Mathlib

/-!
# Symplectic isotopies between small balls?

MathOverflow question by bentspoon at https://mathoverflow.net/questions/176743.

Given two fixed symplectic embeddings of the standard open unit ball into a connected
symplectic manifold, for every sufficiently small positive radius there is a smooth
ambient symplectic isotopy carrying the first embedding to the second on the
concentric subball of that radius.

The phrase 'possibly with boundary' allows a Euclidean model or a closed half-space
model, as in the usual Hausdorff, second-countable definition of a smooth manifold
with boundary. The model dimension is twice the number of coordinate pairs.
A symplectic form is a smooth, closed, pointwise nondegenerate differential two-form,
with smoothness and closedness expressed in charts up to the boundary.
The phrase 'two balls in X' in the symplectic setting means symplectic embeddings
of the open ball centered at zero with the form given by the sum of the standard
coordinate-pair area forms. Nikolaki’s answer uses that the ball maps preserve the
form. See https://mathoverflow.net/a/180479.

The author's clarification in comment 442764 makes the radius bound depend on the
two fixed unit-ball embeddings. The radius threshold can be chosen at most one
so all the smaller balls lie in the original domain. 'A smooth family' means
joint smoothness on the product of the closed time interval and the manifold. 'Ambient isotopy' means each time slice
is a diffeomorphism. The endpoint formula reads g₂ for the otherwise undefined g₀,
as specified by the preceding sentence, with equality of the parametrized maps
on B(δ).

Not stated here: The follow-up request for a proof or reference and the discussion
of arbitrary balls of a fixed small radius. The theorem states the central
existence question about subballs of the two given embeddings.

In the plane and in the closed upper half-plane, exact rational
arithmetic checked the identity at time zero and the prescribed endpoint on
35 sampled radius-point pairs per model, using radii 1/4, 1/2, and 3/4.
The test used affine symplectic shears with translations and compared the
standard area form before and after the derivative on 3125 time-vector pairs.
The half-plane family preserves height, including at the boundary.
-/

namespace OMA.S_mo_176743

open scoped BigOperators ContDiff Manifold

abbrev StandardSpace (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

def OpenBall (n : ℕ) (r : ℝ) : TopologicalSpace.Opens (StandardSpace n) :=
  ⟨Metric.ball 0 r, Metric.isOpen_ball⟩

def standardForm {n : ℕ} (u v : StandardSpace n) : ℝ :=
  ∑ i : Fin n, (u (Sum.inl i) * v (Sum.inr i) - u (Sum.inr i) * v (Sum.inl i))

section

variable {n : ℕ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] (I : ModelWithCorners ℝ (StandardSpace n) H)

abbrev TwoForm := (x : X) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ

/-- Pull back the form by the inverse of the extended chart at p. -/
noncomputable def formInChart (form : TwoForm (X := X) I) (p : X) (y : StandardSpace n) :
    StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ :=
  let e := extChartAt I p
  let D := mfderivWithin 𝓘(ℝ, StandardSpace n) I e.symm e.target y
  (form (e.symm y)).compContinuousLinearMap
    (D.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap)

def IsSymplecticForm (form : TwoForm (X := X) I) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (formInChart I form p) (extChartAt I p).target) ∧
  (∀ p y, y ∈ (extChartAt I p).target →
      extDerivWithin (formInChart I form p) (extChartAt I p).target y = 0) ∧
  ∀ (x : X) (u : TangentSpace I x), (∀ v, form x ![u, v] = 0) → u = 0

def IsSymplecticBallEmbedding (form : TwoForm (X := X) I) (g : OpenBall n 1 → X) : Prop :=
  Topology.IsEmbedding g ∧ ContMDiff 𝓘(ℝ, StandardSpace n) I ∞ g ∧
  ∀ (x : OpenBall n 1) (u v : StandardSpace n),
    let D := mfderiv 𝓘(ℝ, StandardSpace n) I g x
    form (g x) ![D u, D v] = standardForm u v

def IsSymplectomorphism (form : TwoForm (X := X) I) (f : X ≃ₘ⟮I, I⟯ X) : Prop :=
  ∀ x, (form (f x)).compContinuousLinearMap (mfderiv I I f x) = form x

theorem main :
    ∀ [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [IsManifold I ∞ X],
    (Set.range I = Set.univ ∨
      ∃ ℓ : StandardSpace n →L[ℝ] ℝ, ℓ ≠ 0 ∧ Set.range I = {y | 0 ≤ ℓ y}) →
    ∀ (form : TwoForm (X := X) I), IsSymplecticForm I form →
    ∀ (g₁ g₂ : OpenBall n 1 → X),
    IsSymplecticBallEmbedding I form g₁ → IsSymplecticBallEmbedding I form g₂ →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < ε →
        ∃ Ψ : unitInterval → (X ≃ₘ⟮I, I⟯ X),
          ContMDiff ((𝓡∂ 1).prod I) I ∞ (fun tx : unitInterval × X => Ψ tx.1 tx.2) ∧
          (∀ t, IsSymplectomorphism I form (Ψ t)) ∧
          (∀ x, Ψ 0 x = x) ∧
          ∀ x : OpenBall n 1, (x : StandardSpace n) ∈ Metric.ball 0 δ →
            Ψ 1 (g₁ x) = g₂ x := by
  sorry

end

end OMA.S_mo_176743
