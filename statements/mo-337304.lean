import Mathlib

/-!
# A Casimir characterization on the alternating square

Source: https://mathoverflow.net/questions/337304

Let `V` be a finite-dimensional highest-weight representation of a simple
complex Lie algebra. Use an orthonormal Cartan basis and Killing-dual vectors
`E β`, `F β` for the positive and negative root spaces. The mixed term in
the diagonal quadratic Casimir on `V ⊗ V` is twice `crossCasimir`.

For each simple root α with `(λ, α) ≠ 0`, the alternating tensor
`v ⊗ F α v − F α v ⊗ v` is a highest-weight vector of weight `2λ − α`.
Condition (*) is equivalent to the mixed Casimir vanishing on all of these
highest-weight lines. The statement uses the Cartan and root operators on
the vectors in this computation. The raising identity comes from the
commutator of `E β` with `F α`: for β = α it is the Cartan vector dual to α,
and for β ≠ α it is zero or a positive-root operator because α is simple.
-/

open scoped BigOperators TensorProduct

namespace OMA.S_mo_337304

variable {I R V : Type} [Fintype I] [Fintype R]
  [AddCommGroup V] [Module ℂ V]

/-- The complex bilinear extension of the weight pairing in orthonormal coordinates. -/
def weightPair (x y : I → ℂ) : ℂ := ∑ i, x i * y i

/-- The mixed operator formed from a basis and its Killing-dual basis. -/
noncomputable def crossCasimir (H : I → V →ₗ[ℂ] V) (E F : R → V →ₗ[ℂ] V) :
    (V ⊗[ℂ] V) →ₗ[ℂ] (V ⊗[ℂ] V) :=
  (∑ i, TensorProduct.map (H i) (H i)) +
    ∑ β, (TensorProduct.map (E β) (F β) + TensorProduct.map (F β) (E β))

/-- The diagonal action of a Lie algebra operator on the tensor square. -/
noncomputable def diagonalAction (T : V →ₗ[ℂ] V) : (V ⊗[ℂ] V) →ₗ[ℂ] (V ⊗[ℂ] V) :=
  TensorProduct.map T LinearMap.id + TensorProduct.map LinearMap.id T

/-- The highest-weight tensor associated to a simple lowering operator. -/
def alternatingTensor (F : R → V →ₗ[ℂ] V) (v : V) (α : R) : V ⊗[ℂ] V :=
  TensorProduct.tmul ℂ v (F α v) - TensorProduct.tmul ℂ (F α v) v

theorem main : ∀ {I R V : Type} [Fintype I] [Fintype R] [AddCommGroup V] [Module ℂ V]
    [DecidableEq R] (simple : Finset R) (weight : I → ℂ) (root : R → I → ℂ)
    (H : I → V →ₗ[ℂ] V) (E F : R → V →ₗ[ℂ] V) (v : V) (hv : v ≠ 0)
    (hCartan : ∀ i, H i v = weight i • v)
    (hRaise : ∀ β, E β v = 0)
    (hCartanLower : ∀ α ∈ simple, ∀ i, H i (F α v) = (weight i - root α i) • F α v)
    (hRaiseLower : ∀ α ∈ simple, ∀ β,
      E β (F α v) = if β = α then weightPair weight (root α) • v else 0),
    (∀ α ∈ simple, weightPair weight (root α) ≠ 0 →
      let w := alternatingTensor F v α
      w ≠ 0 ∧
        (∀ i, diagonalAction (H i) w = (2 * weight i - root α i) • w) ∧
        (∀ β, diagonalAction (E β) w = 0) ∧
        crossCasimir H E F w = (weightPair weight weight - 2 * weightPair weight (root α)) • w) ∧
    ((∀ α ∈ simple, weightPair weight (root α) ≠ 0 →
      weightPair weight weight = 2 * weightPair weight (root α)) ↔
    (∀ α ∈ simple, weightPair weight (root α) ≠ 0 →
      crossCasimir H E F (alternatingTensor F v α) = 0)) := by sorry

end OMA.S_mo_337304
