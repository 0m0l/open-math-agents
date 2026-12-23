import Mathlib

/-!
# Semistability of framed quasimap quiver representations

Tommaso Maria Botta and Spencer Tamagni,
*Quasimap critical cohomology, Coulomb branches, and quantum groups*, Lemma I.3.2.
https://arxiv.org/abs/2608.29400

The original vertices carry the spaces Uᵢ and the framing vertex is one-dimensional.
For the slope with weight zero at the original vertices and one at the frame,
semistability means that the images of the framing arrows generate the entire
representation under the loop, forward, and reverse arrows.
-/

namespace OMA.S_arxiv_2608_29400

open scoped BigOperators
open Module

variable {ι E : Type*} [Fintype ι] [finiteEdges : Fintype E] (s t : E → ι)
  (U V W : ι → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [finiteV : ∀ i, FiniteDimensional ℂ (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  [finiteW : ∀ i, FiniteDimensional ℂ (W i)]

def invariant (B₁ : ∀ i, U i →ₗ[ℂ] U i) (B₂ : ∀ e, U (s e) →ₗ[ℂ] U (t e))
    (B₃ : ∀ e, U (t e) →ₗ[ℂ] U (s e)) (S : ∀ i, Submodule ℂ (U i)) : Prop :=
  (∀ i x, x ∈ S i → B₁ i x ∈ S i) ∧
  (∀ e x, x ∈ S (s e) → B₂ e x ∈ S (t e)) ∧
  (∀ e x, x ∈ S (t e) → B₃ e x ∈ S (s e))

include finiteEdges finiteV finiteW

theorem main : ∀ (B₁ : ∀ i, U i →ₗ[ℂ] U i) (B₂ : ∀ e, U (s e) →ₗ[ℂ] U (t e))
    (B₃ : ∀ e, U (t e) →ₗ[ℂ] U (s e)) (I : ∀ i, V i →ₗ[ℂ] U i)
    (J₂ : ∀ e, U (t e) →ₗ[ℂ] V (s e)) (J₃ : ∀ e, U (s e) →ₗ[ℂ] V (t e))
    (α : ∀ i, U i →ₗ[ℂ] W i),
    (∀ (S : ∀ i, Submodule ℂ (U i)) (framed : Bool), invariant s t U B₁ B₂ B₃ S →
      (framed = true → ∀ i, LinearMap.range (I i) ≤ S i) →
      (framed = false → (∀ e x, x ∈ S (t e) → J₂ e x = 0) ∧
        (∀ e x, x ∈ S (s e) → J₃ e x = 0) ∧ (∀ i x, x ∈ S i → α i x = 0)) →
      let frameDim : ℕ := if framed then 1 else 0
      frameDim * ((∑ i, finrank ℂ (U i)) + 1) ≤ (∑ i, finrank ℂ (S i)) + frameDim) ↔
    (∀ S, invariant s t U B₁ B₂ B₃ S → (∀ i, LinearMap.range (I i) ≤ S i) →
      ∀ i, S i = ⊤) := by
  sorry

end OMA.S_arxiv_2608_29400
