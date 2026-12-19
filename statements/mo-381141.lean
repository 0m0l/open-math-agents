import Mathlib

/-!
# Bochner integration in a Fréchet space

Source https://mathoverflow.net/questions/381141

For a complete space whose uniformity is induced by its maps to Banach
completions, simultaneous Bochner integrability gives a unique compatible
expectation. The uniform embedding expresses the original uniformity of the
locally convex space. The existence proof also applies to seminorm completions.
For complex spaces the construction uses the underlying real vector spaces.

For the limitation in the question, the original space is real ℓ¹ and the
second norm is the ℓ¹ norm pulled back along an injective continuous linear
map with dense range. Thus the two norms generate the original Banach topology,
and the target ℓ¹ is the completion for the second norm.
-/

namespace OMA.S_mo_381141

open MeasureTheory

universe u v w

/-- A probability measure with Bochner-integrable images in all of the
Banach spaces admits a unique expectation compatible with those images. -/
def CompatibleExpectation : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [UniformSpace V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] (I : Type v) (B : I → Type w)
    [∀ i, NormedAddCommGroup (B i)] [∀ i, NormedSpace ℝ (B i)]
    [∀ i, CompleteSpace (B i)] (j : ∀ i, V →ₗ[ℝ] B i),
    IsUniformEmbedding (fun (x : V) i ↦ j i x) →
    ∀ (ν : Measure V) [IsProbabilityMeasure ν],
      (∀ i, Integrable (j i) ν) →
      ∃! b : V, ∀ i, j i b = ∫ x, j i x ∂ν

abbrev SequenceSpace := lp (fun _ : ℕ ↦ ℝ) 1

noncomputable instance : MeasurableSpace SequenceSpace := borel SequenceSpace
instance : BorelSpace SequenceSpace := ⟨rfl⟩

/-- Integrability in a single norm completion need not yield an expectation
in the original space, even for a probability measure on a Banach space.
The example also has no vector representing all its integrable scalar
expectations. -/
def SingleNormObstruction : Prop :=
  ∃ (j : SequenceSpace →L[ℝ] SequenceSpace) (ν : Measure SequenceSpace),
    Function.Injective j ∧ DenseRange j ∧ IsProbabilityMeasure ν ∧
      Integrable j ν ∧ ¬ Integrable (fun x ↦ x) ν ∧
      (¬ ∃ b : SequenceSpace, j b = ∫ x, j x ∂ν) ∧
      ¬ ∃ b : SequenceSpace, ∀ e : SequenceSpace →L[ℝ] ℝ,
        Integrable e ν → e b = ∫ x, e x ∂ν

theorem main : CompatibleExpectation.{u, v, w} ∧ SingleNormObstruction := by
  sorry

end OMA.S_mo_381141
