import Mathlib

/-!
# Semisimple subgroup of Euclidean group

Source: https://mathoverflow.net/questions/368964
Credit: @Andyi955

Let `E(n)` be the Euclidean group of isometries of `ℝ^n`, represented faithfully as the
subgroup of `GL(Fin n ⊕ Unit, ℝ)` consisting of block upper-triangular matrices
`[[A, v], [0, 1]]` with `A ∈ O(n)` and `v ∈ ℝ^n`. Let `O(n) ≤ E(n)` be the orthogonal
subgroup fixing the origin (`v = 0`).

The question asks whether every closed and connected semisimple Lie subgroup `G ≤ E(n)`
(that is, a closed connected subgroup whose Lie algebra
`𝔤 = {X | ∀ t : ℝ, exp (t • X) ∈ G}` is semisimple) is conjugate in `E(n)` to a
subgroup of `O(n)`.
-/

namespace OMA.S_mo_368964

/-- Predicate characterizing matrices in `M(Fin n ⊕ Unit, ℝ)` representing Euclidean isometries
`x ↦ A x + v` with `A ∈ O(n)` and `v ∈ ℝ^n`, embedded as block matrices `[[A, v], [0, 1]]`. -/
def IsEuclideanMatrix (n : ℕ) (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) : Prop :=
  M.toBlocks₁₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    M.toBlocks₂₁ = 0 ∧
    M.toBlocks₂₂ = 1

/-- The Euclidean group `E(n)` of isometries of `ℝ^n`, embedded as a subgroup of
`GL(Fin n ⊕ Unit, ℝ)` via `[[A, v], [0, 1]]`. -/
def euclideanGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ) where
  carrier := {g | IsEuclideanMatrix n g.val}
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ).toBlocks₁₁ = 1 := by
        ext i j
        simp [Matrix.toBlocks₁₁, Matrix.one_apply]
      change (1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ).toBlocks₁₁ ∈ _
      rw [h1]
      exact Submonoid.one_mem _
    · ext i j
      simp [Matrix.toBlocks₂₁]
    · ext i j
      simp [Matrix.toBlocks₂₂]
  mul_mem' := by
    rintro a b ⟨ha₁, ha₂₁, ha₂₂⟩ ⟨hb₁, hb₂₁, hb₂₂⟩
    have ha : a.val = Matrix.fromBlocks a.val.toBlocks₁₁ a.val.toBlocks₁₂ 0 1 := by
      rw [← ha₂₁, ← ha₂₂, Matrix.fromBlocks_toBlocks]
    have hb : b.val = Matrix.fromBlocks b.val.toBlocks₁₁ b.val.toBlocks₁₂ 0 1 := by
      rw [← hb₂₁, ← hb₂₂, Matrix.fromBlocks_toBlocks]
    have hab : (a * b).val =
        Matrix.fromBlocks (a.val.toBlocks₁₁ * b.val.toBlocks₁₁)
          (a.val.toBlocks₁₁ * b.val.toBlocks₁₂ + a.val.toBlocks₁₂) 0 1 := by
      change a.val * b.val = _
      rw [ha, hb, Matrix.fromBlocks_multiply]
      simp
    refine ⟨?_, ?_, ?_⟩
    · rw [hab, Matrix.toBlocks_fromBlocks₁₁]
      exact Submonoid.mul_mem _ ha₁ hb₁
    · rw [hab, Matrix.toBlocks_fromBlocks₂₁]
    · rw [hab, Matrix.toBlocks_fromBlocks₂₂]
  inv_mem' := by
    rintro a ⟨ha₁, ha₂₁, ha₂₂⟩
    have ha : a.val = Matrix.fromBlocks a.val.toBlocks₁₁ a.val.toBlocks₁₂ 0 1 := by
      rw [← ha₂₁, ← ha₂₂, Matrix.fromBlocks_toBlocks]
    let invM : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
      Matrix.fromBlocks a.val.toBlocks₁₁.transpose
        (-(a.val.toBlocks₁₁.transpose * a.val.toBlocks₁₂)) 0 1
    have hmul : invM * a.val = 1 := by
      rw [ha, Matrix.fromBlocks_multiply]
      have hT : a.val.toBlocks₁₁.transpose * a.val.toBlocks₁₁ = 1 := ha₁.1
      simp [hT, Matrix.fromBlocks_one]
    have hinv : (a⁻¹).val = invM := by
      have h1 : invM * a.val * (a⁻¹).val = (a⁻¹).val := by rw [hmul, Matrix.one_mul]
      have h2 : a.val * (a⁻¹).val = 1 := a.mul_inv
      rw [Matrix.mul_assoc, h2, Matrix.mul_one] at h1
      exact h1.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hinv, Matrix.toBlocks_fromBlocks₁₁]
      exact ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ha₁.2,
        by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using ha₁.1⟩
    · rw [hinv, Matrix.toBlocks_fromBlocks₂₁]
    · rw [hinv, Matrix.toBlocks_fromBlocks₂₂]

/-- The orthogonal subgroup `O(n) ≤ E(n)` fixing the origin (`v = 0`). -/
def orthogonalSubgroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ) where
  carrier := {g | IsEuclideanMatrix n g.val ∧ g.val.toBlocks₁₂ = 0}
  one_mem' := by
    refine ⟨(euclideanGroup n).one_mem, ?_⟩
    ext i j
    simp [Matrix.toBlocks₁₂]
  mul_mem' := by
    rintro a b ⟨ha, ha₁₂⟩ ⟨hb, hb₁₂⟩
    refine ⟨(euclideanGroup n).mul_mem ha hb, ?_⟩
    have ha' : a.val = Matrix.fromBlocks a.val.toBlocks₁₁ 0 0 1 := by
      rw [← ha₁₂, ← ha.2.1, ← ha.2.2, Matrix.fromBlocks_toBlocks]
    have hb' : b.val = Matrix.fromBlocks b.val.toBlocks₁₁ 0 0 1 := by
      rw [← hb₁₂, ← hb.2.1, ← hb.2.2, Matrix.fromBlocks_toBlocks]
    have hab : (a * b).val = Matrix.fromBlocks (a.val.toBlocks₁₁ * b.val.toBlocks₁₁) 0 0 1 := by
      change a.val * b.val = _
      rw [ha', hb', Matrix.fromBlocks_multiply]
      simp
    rw [hab, Matrix.toBlocks_fromBlocks₁₂]
  inv_mem' := by
    rintro a ⟨ha, ha₁₂⟩
    refine ⟨(euclideanGroup n).inv_mem ha, ?_⟩
    have ha' : a.val = Matrix.fromBlocks a.val.toBlocks₁₁ 0 0 1 := by
      rw [← ha₁₂, ← ha.2.1, ← ha.2.2, Matrix.fromBlocks_toBlocks]
    let invM : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
      Matrix.fromBlocks a.val.toBlocks₁₁.transpose 0 0 1
    have hmul : invM * a.val = 1 := by
      rw [ha', Matrix.fromBlocks_multiply]
      have hT : a.val.toBlocks₁₁.transpose * a.val.toBlocks₁₁ = 1 := ha.1.1
      simp [hT, Matrix.fromBlocks_one]
    have hinv : (a⁻¹).val = invM := by
      have h1 : invM * a.val * (a⁻¹).val = (a⁻¹).val := by rw [hmul, Matrix.one_mul]
      have h2 : a.val * (a⁻¹).val = 1 := a.mul_inv
      rw [Matrix.mul_assoc, h2, Matrix.mul_one] at h1
      exact h1.symm
    rw [hinv, Matrix.toBlocks_fromBlocks₁₂]

/-- A subgroup `G ≤ GL(Fin n ⊕ Unit, ℝ)` has semisimple Lie algebra if its set of
infinitesimal generators `{X | ∀ t : ℝ, exp (t • X) ∈ G}` forms a semisimple Lie subalgebra
of `M(Fin n ⊕ Unit, ℝ)` (with the commutator bracket `[X, Y] = X * Y - Y * X`). -/
def HasSemisimpleLieAlgebra (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ)) : Prop :=
  letI : LieRing (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ) := LieRing.ofAssociativeRing
  ∃ 𝔤 : LieSubalgebra ℝ (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ),
    (∀ X, X ∈ 𝔤 ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈
      Units.val '' (G : Set (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ))) ∧
    LieAlgebra.IsSemisimple ℝ 𝔤

/-- Every closed and connected semisimple Lie subgroup `G ≤ E(n)` is conjugate in `E(n)`
to a subgroup of `O(n)`. -/
theorem main :
    ∀ (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ)),
      G ≤ euclideanGroup n →
      IsClosed (G : Set (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ)) →
      IsConnected (G : Set (Matrix.GeneralLinearGroup (Fin n ⊕ Unit) ℝ)) →
      HasSemisimpleLieAlgebra n G →
      ∃ g ∈ euclideanGroup n, ∀ x ∈ G, g * x * g⁻¹ ∈ orthogonalSubgroup n := by
  sorry

end OMA.S_mo_368964
