import Mathlib

/-!
# Local Factors and Cuntz-Pimsner Algebras: Conjugacy Invariance, Exact Sequence Index, and Euler Product

Source: https://arxiv.org/abs/2404.12179
(Igor V. Nikolaev, "Local factors and Cuntz-Pimsner algebras": Theorem `thm2.2` (Paschke-Rieffel /
Pimsner-Raeburn exact sequence), Corollary `cor3.4` (conjugacy invariance of the characteristic
polynomial and its parenthetical remark that the converse is false in general), and Lemma `lm3.5`
(alternating product identity for local factors).)

Conventions mapped to Mathlib:
- Characteristic polynomials of finite matrices over a commutative ring `R` are `Matrix.charpoly`,
  and conjugating matrices are `P : GL (Fin m) R`.
- The remark in Corollary `cor3.4` that the converse fails is witnessed explicitly in
  `GL (Fin 2) ℤ` (and `GL (Fin 2) ℚ`) by the unipotent shear `!![1, 1; 0, 1]` and the identity
  `!![1, 0; 0, 1]`, which share characteristic polynomial `(X - 1) ^ 2` yet are not conjugate.
- The finite-dimensional analogue of the exact sequence in Theorem `thm2.2` is formalized for the
  map `1 - Aᵀ` on `Fin m → R`, with `K₁ = ker (1 - Aᵀ)` and `K₀ = (Fin m → R) ⧸ range (1 - Aᵀ)`
  (over a field, `finrank K₁ = finrank K₀` by rank-nullity).
- Lemma `lm3.5` is formalized in any commutative group `G` via `zpow` with alternating signs
  `(-1 : ℤ) ^ i`.

Not stated:
- Cuntz-Pimsner `C*`-algebras, Morita equivalence of AF-algebras (Lemma `lm3.1`), Deninger's
  infinite-dimensional regularized determinants (Theorem `thm2.1`), the `GL_∞(ℤ)` conjugacy
  (Lemma `lm3.3`), and Serre's archimedean Gamma factors.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_12179

open Matrix Polynomial

def MainClaim : Prop :=
  (∀ (R : Type) [CommRing R] (m : ℕ) (A : Matrix (Fin m) (Fin m) R) (P : GL (Fin m) R),
    (P.val * A * (P⁻¹).val).charpoly = A.charpoly ∧
    Aᵀ.charpoly = A.charpoly ∧
    ∀ s : R, ((P.val * A * (P⁻¹).val) - s • (1 : Matrix (Fin m) (Fin m) R)).det =
      (A - s • (1 : Matrix (Fin m) (Fin m) R)).det) ∧
  (let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
   let B : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 1]
   A.charpoly = (X - 1) ^ 2 ∧
   B.charpoly = (X - 1) ^ 2 ∧
   A.charpoly = B.charpoly ∧
   ∀ P : GL (Fin 2) ℚ, P.val * B * (P⁻¹).val ≠ A) ∧
  (∀ (G : Type) [CommGroup G] (n : ℕ) (Gamma charFr charA : ℕ → G),
    (∀ i ≤ 2 * n, (charFr i)⁻¹ = Gamma i) →
    (∀ i ≤ 2 * n, charA i = charFr i) →
    (∏ i ∈ Finset.range (2 * n + 1), (Gamma i) ^ ((-1 : ℤ) ^ i)) =
      ∏ i ∈ Finset.range (2 * n + 1), (charA i) ^ ((-1 : ℤ) ^ (i + 1))) ∧
  (∀ (R : Type) [CommRing R] (m : ℕ) (A : Matrix (Fin m) (Fin m) R),
    let f : (Fin m → R) →ₗ[R] (Fin m → R) := ((1 : Matrix (Fin m) (Fin m) R) - Aᵀ).mulVecLin
    Function.Exact (LinearMap.ker f).subtype f ∧
    Function.Exact f (LinearMap.range f).mkQ ∧
    Function.Injective (LinearMap.ker f).subtype ∧
    Function.Surjective (LinearMap.range f).mkQ) ∧
  (∀ (F : Type) [Field F] (m : ℕ) (A : Matrix (Fin m) (Fin m) F),
    let f : (Fin m → F) →ₗ[F] (Fin m → F) := ((1 : Matrix (Fin m) (Fin m) F) - Aᵀ).mulVecLin
    Module.finrank F (LinearMap.ker f) =
      Module.finrank F ((Fin m → F) ⧸ LinearMap.range f))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2404_12179
