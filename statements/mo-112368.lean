import Mathlib

/-!
# Containment of an element in an operator system

Source: https://mathoverflow.net/questions/112368
Cross-post: https://math.stackexchange.com/questions/236989

Let V be a real subspace of Hermitian operators on a finite-dimensional complex Hilbert
space. Suppose V contains the identity and has basis Xᵢ, Yⱼ, with Hilbert–Schmidt
dual basis Tᵢ, Uⱼ. Assume the identity is outside the real span of the Yⱼ.
The question asks when there are matrices Kⱼ such that
∑ᵢ Xᵢ ⊗ Tᵢᵀ + ∑ⱼ Yⱼ ⊗ Kⱼ is positive semidefinite.

The criterion uses at most n² Kraus matrices, where n is the Hilbert space dimension.
For the map Φ(A) = ∑ₖ Wₖ A Wₖᴴ, test the matrix units Eₚᵩ.
Each Φ(Eₚᵩ) must belong to the complex span of V, and its trace pairing
against Tᵢ must equal tr(Eₚᵩ Tᵢ) = (Tᵢ)ᵩₚ for every i.
These finite tests express that the map takes values in the complex span of V
and preserves the trace pairings with the Tᵢ.

An orthonormal basis identifies operators with complex matrices. The real span of X,Y
represents V, and trace biorthogonality ensures the basis is independent.
The identity condition is expressed as a real expansion with a nonzero X coefficient.
The Kronecker product uses pairs of indices, and ᵀ is ordinary transpose.
The Kⱼ are unrestricted complex matrices as in the source.
-/

namespace OMA.S_mo_112368

open scoped ComplexOrder Kronecker
open Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The real span of the joint family. -/
def InRealSpan {n r d : ℕ} (X : Fin r → Mat n) (Y : Fin d → Mat n)
    (A : Mat n) : Prop :=
  ∃ (c : Fin r → ℝ) (e : Fin d → ℝ),
    A = (∑ i, c i • X i) + ∑ j, e j • Y j

/-- The complex span of the joint family. -/
def InComplexSpan {n r d : ℕ} (X : Fin r → Mat n) (Y : Fin d → Mat n)
    (A : Mat n) : Prop :=
  ∃ (c : Fin r → ℂ) (e : Fin d → ℂ),
    A = (∑ i, c i • X i) + ∑ j, e j • Y j

/-- The original positive semidefinite completion. -/
noncomputable def completion {n r d : ℕ} (X T : Fin r → Mat n) (Y K : Fin d → Mat n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  (∑ i, X i ⊗ₖ (T i)ᵀ) + ∑ j, Y j ⊗ₖ K j

/-- A map written with one Kraus matrix per pair of indices, allowing zero matrices. -/
noncomputable def kraus {n : ℕ} (W : Fin n × Fin n → Mat n) (A : Mat n) : Mat n :=
  ∑ k, W k * A * (W k)ᴴ

/-- The trace pairing with a fixed right factor. -/
noncomputable def pairing {n : ℕ} (A B : Mat n) : ℂ := (A * B).trace

theorem main :
    ∀ {n r d : ℕ} (X T : Fin r → Mat n) (Y U : Fin d → Mat n),
      (∀ i, (X i).IsHermitian) →
      (∀ j, (Y j).IsHermitian) →
      (∀ i, InRealSpan X Y (T i)) →
      (∀ j, InRealSpan X Y (U j)) →
      (∀ i i', pairing (X i) (T i') = if i = i' then 1 else 0) →
      (∀ j i, pairing (Y j) (T i) = 0) →
      (∀ i j, pairing (X i) (U j) = 0) →
      (∀ j j', pairing (Y j) (U j') = if j = j' then 1 else 0) →
      (∃ (c : Fin r → ℝ) (e : Fin d → ℝ),
        (1 : Mat n) = (∑ i, c i • X i) + (∑ j, e j • Y j) ∧ ∃ i, c i ≠ 0) →
      ((∃ K : Fin d → Mat n, (completion X T Y K).PosSemidef) ↔
        ∃ W : Fin n × Fin n → Mat n, ∀ p q : Fin n,
          InComplexSpan X Y (kraus W (Matrix.single p q 1)) ∧
          ∀ i, pairing (kraus W (Matrix.single p q 1)) (T i) = T i q p) := by
  sorry

end OMA.S_mo_112368
