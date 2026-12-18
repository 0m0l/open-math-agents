import Mathlib

/-!
# Homotopy of actions via endpoint maps

Source: https://mathoverflow.net/questions/462489

An action is represented in an ambient automorphism group `H`. A group of
families in `H` has two evaluation homomorphisms and admits constant families.
Two acting elements are related when one family interpolates between their
images. The ambient action and the allowed families are part of the choice.

For an orthogonal action the families are the ordinary continuous paths.
For a linear action over a field they are invertible polynomial matrices,
with evaluation at zero and one. For a permutation action the ambient action
is the orthogonal action on the real vector space with the permuted basis.
-/

open scoped unitInterval Polynomial

namespace OMA.S_mo_462489

noncomputable section

/-- A family whose two endpoint evaluations are the indicated action maps. -/
def RelativeHomotopic {G H P : Type*} [Group G] [Group H] [Group P]
    (act : G →* H) (start finish : P →* H) (g h : G) : Prop :=
  ∃ p : P, start p = act g ∧ finish p = act h

/-- The pullback of the endpoints of families beginning at the identity. -/
def identityClass {G H P : Type*} [Group G] [Group H] [Group P]
    (act : G →* H) (start finish : P →* H) : Subgroup G :=
  (start.ker.map finish).comap act

abbrev Orthogonal (n : ℕ) := ↥(Matrix.orthogonalGroup (Fin n) ℝ)

/-- Evaluation in the group of continuous real orthogonal paths. -/
def orthogonalEval (n : ℕ) (t : I) : C(I, Orthogonal n) →* Orthogonal n where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Polynomial families are evaluated by applying the evaluation ring map. -/
def polynomialEval (n : ℕ) {F : Type*} [Field F] (t : F) :
    Matrix.GeneralLinearGroup (Fin n) F[X] →* Matrix.GeneralLinearGroup (Fin n) F :=
  Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom t)

/-- The action on the real orthonormal basis indexed by the permuted set. -/
def permutationAction (n : ℕ) : Equiv.Perm (Fin n) →* Orthogonal n where
  toFun p := ⟨p⁻¹.permMatrix ℝ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix,
      ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel, Matrix.permMatrix_one]⟩
  map_one' := Subtype.ext (by simp [Matrix.permMatrix_one])
  map_mul' p q := Subtype.ext (by
    change (p * q)⁻¹.permMatrix ℝ = p⁻¹.permMatrix ℝ * q⁻¹.permMatrix ℝ
    rw [mul_inv_rev, Matrix.permMatrix_mul])

theorem main :
    (∀ {G H P : Type} [Group G] [Group H] [Group P]
      (act : G →* H) (start finish : P →* H) (_ : ∀ h : H, ∃ p, start p = h ∧ finish p = h),
      Equivalence (RelativeHomotopic act start finish) ∧
      (∀ a b c d, RelativeHomotopic act start finish a b →
        RelativeHomotopic act start finish c d → RelativeHomotopic act start finish (a * c) (b * d)) ∧
      (∀ g, g ∈ identityClass act start finish ↔ RelativeHomotopic act start finish 1 g)) ∧
    (∀ (n : ℕ) (a b : Orthogonal n),
      RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) a b ↔
        ∃ f : I → Orthogonal n, f 0 = a ∧ f 1 = b ∧
          ∀ x : Fin n → ℝ, Continuous (fun t => (f t).val.mulVec x)) ∧
    (∀ (n : ℕ) (a : Orthogonal n),
      RelativeHomotopic (MonoidHom.id _) (orthogonalEval n 0) (orthogonalEval n 1) 1 a ↔
        a.val ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
    (∀ (F : Type) [Field F] (n : ℕ) (a : Matrix.GeneralLinearGroup (Fin n) F),
      RelativeHomotopic (MonoidHom.id _) (polynomialEval n (0 : F)) (polynomialEval n (1 : F)) 1 a ↔
        Matrix.GeneralLinearGroup.det a = 1) ∧
    (∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
      RelativeHomotopic (permutationAction n) (orthogonalEval n 0) (orthogonalEval n 1) 1 p ↔
        p ∈ alternatingGroup (Fin n)) := by
  sorry

end

end OMA.S_mo_462489
