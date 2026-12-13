import Mathlib

/-!
# Flip-fixed elements in an intersection of spatial C*-tensor products

Source: https://mathoverflow.net/questions/206181

For a unital C*-subalgebra A of a unital nuclear C*-algebra B, the question
asks whether every flip-fixed element of (A ⊗ B) ∩ (B ⊗ A) belongs to A ⊗ A.
The tensor products are spatial. The algebras are represented faithfully on
a Hilbert space ℓ²(I), so tensors act on ℓ²(I × I) and their elementary
products and flip can be specified by matrix coefficients. Nuclearity is
expressed by the completely positive approximation property.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_206181

open scoped InnerProductSpace

noncomputable abbrev Hilbert (I : Type*) := lp (fun _ : I ↦ ℂ) 2

abbrev Operators (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

/-- Positivity of an operator matrix, tested on vectors in the Hilbert-space direct sum. -/
def PositiveBlock {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (T : Fin n → Fin n → Operators H) : Prop :=
  ∀ ξ : Fin n → H,
    let q : ℂ := ∑ i, ∑ j, ⟪ξ i, T i j (ξ j)⟫_ℂ
    0 ≤ q.re ∧ q.im = 0

/-- Complete positivity of a map between concrete operator spaces. -/
def CompletelyPositive {H K D : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (ι : D → Operators H) (f : D → Operators K) : Prop :=
  ∀ (n : ℕ) (T : Fin n → Fin n → D),
    PositiveBlock (fun i j ↦ ι (T i j)) → PositiveBlock (fun i j ↦ f (T i j))

/-- The completely positive approximation property using full complex matrix algebras. -/
def Nuclear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : StarSubalgebra ℂ (Operators H)) : Prop :=
  ∀ (s : Finset B) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (φ : B →ₗ[ℂ] Operators (EuclideanSpace ℂ (Fin n)))
      (ψ : Operators (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] B),
      0 < n ∧
      CompletelyPositive (fun x : B ↦ (x : Operators H)) φ ∧
      CompletelyPositive id (fun x ↦ (ψ x : Operators H)) ∧
      (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ (∀ x, ‖ψ x‖ ≤ ‖x‖) ∧
      ∀ x ∈ s, ‖ψ (φ x) - x‖ < ε

/-- The (i,j) coefficient of an operator in the standard orthonormal basis. -/
noncomputable def entry {I : Type*} (T : Operators (Hilbert I)) (i j : I) : ℂ := by
  classical
  exact T (lp.single 2 j 1) i

/-- The spatial tensor product in the tensor-square representation. -/
noncomputable def spatial {I : Type*} (A B : StarSubalgebra ℂ (Operators (Hilbert I))) :
    Submodule ℂ (Operators (Hilbert (I × I))) :=
  (Submodule.span ℂ {R | ∃ (S T : Operators (Hilbert I)), S ∈ A ∧ T ∈ B ∧
    ∀ i j : I × I, entry R i j = entry S i.1 j.1 * entry T i.2 j.2}).topologicalClosure

theorem main : ∀ (I : Type*) (A B : StarSubalgebra ℂ (Operators (Hilbert I))),
    IsClosed (A : Set (Operators (Hilbert I))) → IsClosed (B : Set (Operators (Hilbert I))) →
    A ≤ B → Nuclear B →
    ∀ R : Operators (Hilbert (I × I)),
      R ∈ spatial A B → R ∈ spatial B A →
      (∀ i j : I × I, entry R i j = entry R (i.2, i.1) (j.2, j.1)) →
      R ∈ spatial A A := by
  sorry

end OMA.S_mo_206181
