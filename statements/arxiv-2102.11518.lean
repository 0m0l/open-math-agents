import Mathlib.FieldTheory.Galois.Basic

namespace OMA.S_arxiv_2102_11518

open scoped Classical

/-- Stabilizer of data on embeddings under postcomposition by Galois automorphisms. -/
def embeddingStabilizer {E L A : Type*} [Field E] [Field L]
    [Algebra ℚ E] [Algebra ℚ L] (data : (E →ₐ[ℚ] L) → A) :
    Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {σ | ∀ τ, data (σ.toAlgHom.comp τ) = data τ}
  one_mem' := fun _ => rfl
  mul_mem' {σ ρ} hσ hρ := fun τ => by
    change data (σ.toAlgHom.comp (ρ.toAlgHom.comp τ)) = data τ
    exact (hσ _).trans (hρ _)
  inv_mem' {σ} hσ := fun τ => by
    change data (σ.symm.toAlgHom.comp τ) = data τ
    simpa [← AlgHom.comp_assoc] using (hσ (σ.symm.toAlgHom.comp τ)).symm

noncomputable def reducedSignature {E L : Type*} [Field E] [Field L]
    [Algebra ℚ E] [Algebra ℚ L] (Φ : Set (E →ₐ[ℚ] L))
    (q : (E →ₐ[ℚ] L) → ℕ) (τ : E →ₐ[ℚ] L) : ℕ :=
  if τ ∈ Φ then q τ else 0

noncomputable def signature {E L : Type*} [Field E] [Field L]
    [Algebra ℚ E] [Algebra ℚ L] (Φ : Set (E →ₐ[ℚ] L))
    (n : ℕ) (q : (E →ₐ[ℚ] L) → ℕ) (τ : E →ₐ[ℚ] L) : ℕ :=
  if τ ∈ Φ then q τ else n - q τ

/-- Liu, Lemma C.14, in a finite Galois field containing the images of the CM embeddings.
The function q records the negative signature at each conjugate pair of embeddings. -/
theorem main : ∀ {E L : Type} [Field E] [Field L] [Algebra ℚ E] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (c : E ≃ₐ[ℚ] E) (Φ : Set (E →ₐ[ℚ] L))
    (n : ℕ) (q : (E →ₐ[ℚ] L) → ℕ),
    Function.Involutive c →
    (∀ τ, τ ∈ Φ ↔ τ.comp c.toAlgHom ∉ Φ) →
    (∀ τ, q (τ.comp c.toAlgHom) = q τ) →
    (∀ τ, q τ ≤ n) →
    IntermediateField.fixedField (embeddingStabilizer (signature Φ n q)) ≤
      IntermediateField.fixedField (embeddingStabilizer (reducedSignature Φ q)) ⊔
      IntermediateField.fixedField (embeddingStabilizer (fun τ => τ ∈ Φ)) := by sorry

end OMA.S_arxiv_2102_11518
