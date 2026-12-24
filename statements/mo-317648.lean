import Mathlib

/-!
# Adjoint decomposition of a diagonal representation and odd 2-dimensional diagonal representations

Source: https://mathoverflow.net/questions/317648 (partial answer and the third comment on that
answer).

The comment on the answer observes that when a group representation is a diagonal sum of
characters, its adjoint representation on square matrices decomposes as a direct sum of the
diagonal matrices (where the group acts trivially) and the off-diagonal matrices (zeros on the
diagonal). The partial answer notes that in dimension 2 over a field of odd characteristic, an odd
diagonal representation (determinant -1 at an involution) must have distinct diagonal characters.

This formalizes those two algebraic facts over arbitrary commutative rings (for the adjoint
decomposition, including the entrywise character action and Lie-bracket compatibility) and over
arbitrary fields with 2 != 0 (for the dimension-2 oddness statement). It does not formalize the
main question on finiteness or infiniteness of l-adic Galois representations with big monodromy
and unusual Hodge-Tate weights.

Credit: @yhay81
-/

namespace OMA.S_mo_317648

/-- Conjugation (adjoint) action of the diagonal representation built from characters `χ`. -/
def adMat {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (χ : Fin n → G →* Rˣ) (g : G) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal (fun i => (χ i g : R)) * M * Matrix.diagonal (fun i => (((χ i g)⁻¹ : Rˣ) : R))

/-- Submodule of diagonal `n x n` matrices over `R`. -/
def diagSubmodule (R : Type*) [CommRing R] (n : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  add_mem' := fun hA hB i j hij => by simp [hA i j hij, hB i j hij]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun _ _ hA i j hij => by simp [hA i j hij]

/-- Submodule of off-diagonal `n x n` matrices (zeros on the diagonal) over `R`. -/
def offDiagSubmodule (R : Type*) [CommRing R] (n : ℕ) : Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {M | ∀ i, M i i = 0}
  add_mem' := fun hA hB i => by simp [hA i, hB i]
  zero_mem' := fun _ => rfl
  smul_mem' := fun _ _ hA i => by simp [hA i]

theorem main :
    (∀ (n : ℕ) (R : Type*) [CommRing R] (G : Type*) [Group G] (χ : Fin n → G →* Rˣ),
      (∀ g M i j, adMat χ g M i j = ((χ i g * (χ j g)⁻¹ : Rˣ) : R) * M i j) ∧
      (∀ M, adMat χ 1 M = M) ∧
      (∀ g h M, adMat χ (g * h) M = adMat χ g (adMat χ h M)) ∧
      (∀ g A B, adMat χ g (A + B) = adMat χ g A + adMat χ g B) ∧
      (∀ g (r : R) M, adMat χ g (r • M) = r • adMat χ g M) ∧
      (∀ g, adMat χ g 1 = 1) ∧
      (∀ g A B, adMat χ g (A * B) = adMat χ g A * adMat χ g B) ∧
      (∀ g A B, adMat χ g (A * B - B * A) = adMat χ g A * adMat χ g B - adMat χ g B * adMat χ g A) ∧
      IsCompl (diagSubmodule R n) (offDiagSubmodule R n) ∧
      (∀ g M, M ∈ diagSubmodule R n → adMat χ g M = M) ∧
      (∀ g M, M ∈ offDiagSubmodule R n → adMat χ g M ∈ offDiagSubmodule R n) ∧
      (∀ A B, A ∈ diagSubmodule R n → B ∈ diagSubmodule R n → A * B - B * A = 0) ∧
      (∀ A B, A ∈ diagSubmodule R n → B ∈ offDiagSubmodule R n →
        A * B - B * A ∈ offDiagSubmodule R n)) ∧
    (∀ (k : Type*) [Field k], (2 : k) ≠ 0 →
      ∀ (G : Type*) [Group G] (c : G), c * c = 1 →
      ∀ (χ : Fin 2 → G →* kˣ),
        (Matrix.diagonal (fun i => (χ i c : k))).det = -1 →
        χ 0 c ≠ χ 1 c ∧ χ 0 ≠ χ 1) := by
  sorry

end OMA.S_mo_317648
