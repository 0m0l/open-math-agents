import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Matrix.Mul

/-!
# Field automorphisms of projective spaces without the axiom of choice

Source: https://mathoverflow.net/questions/422886 (question body: relative to a basis, projective
semilinear automorphisms act on homogeneous coordinates by `x ↦ A x^σ` for `A ∈ GL_n(k)` and
`σ ∈ Aut(k)`).
Credit: @yhay81

For any field `k`, `n : ℕ`, `A : Matrix.GeneralLinearGroup (Fin n) k`, and `σ : k ≃+* k`, define
the semilinear map `semiMap A σ (x : Fin n → k) := (A : Matrix (Fin n) (Fin n) k).mulVec (σ ∘ x)`.
We state:
1. `σ`-semilinearity: `semiMap A σ (x + y) = semiMap A σ x + semiMap A σ y` and
   `semiMap A σ (c • x) = σ c • semiMap A σ x`.
2. Nondegeneracy and bijectivity: `semiMap A σ x = 0 ↔ x = 0`, and `Function.Bijective (semiMap A σ)`.
3. Composition law (semidirect product `GL_n(k) ⋊ Aut(k)`):
   `semiMap A σ (semiMap B τ x) = ((A : Matrix (Fin n) (Fin n) k) * (B : Matrix (Fin n) (Fin n) k).map σ).mulVec ((τ.trans σ) ∘ x)`.
4. Projective well-definedness: if `∃ c : k, c ≠ 0 ∧ x = c • y`, then
   `∃ d : k, d ≠ 0 ∧ semiMap A σ x = d • semiMap A σ y`.

Not stated here: whether an action of `Aut(k)` can be defined on an infinite-dimensional
projective space without a basis in ZF.
-/

namespace OMA.S_mo_422886

/-- The semilinear action `x ↦ A x^σ` on `Fin n → k`. -/
def semiMap {k : Type} [Field k] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) k) (σ : k ≃+* k) (x : Fin n → k) : Fin n → k :=
  (A : Matrix (Fin n) (Fin n) k).mulVec (σ ∘ x)

theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin n) k) (σ : k ≃+* k),
      (∀ x y : Fin n → k, semiMap A σ (x + y) = semiMap A σ x + semiMap A σ y) ∧
      (∀ (c : k) (x : Fin n → k), semiMap A σ (c • x) = σ c • semiMap A σ x) ∧
      (∀ x : Fin n → k, semiMap A σ x = 0 ↔ x = 0) ∧
      Function.Bijective (semiMap A σ) ∧
      (∀ (B : Matrix.GeneralLinearGroup (Fin n) k) (τ : k ≃+* k) (x : Fin n → k),
        semiMap A σ (semiMap B τ x) =
          ((A : Matrix (Fin n) (Fin n) k) * (B : Matrix (Fin n) (Fin n) k).map σ).mulVec
            ((τ.trans σ) ∘ x)) ∧
      (∀ x y : Fin n → k, (∃ c : k, c ≠ 0 ∧ x = c • y) →
        ∃ d : k, d ≠ 0 ∧ semiMap A σ x = d • semiMap A σ y) := by
  sorry

end OMA.S_mo_422886
