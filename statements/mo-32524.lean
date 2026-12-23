import Mathlib

/-!
# Non-coherence of j_* Ω¹ on the cuspidal cubic y² = x³

Source: https://mathoverflow.net/questions/32524 (comment on the question, score 0).

Formalizes the concrete remark on the cuspidal cubic `X = Spec(k[x, y] / (y² - x³))` over any
field `k` (with smooth locus `U = D(x) ∪ D(y) ≅ Spec k[t, t⁻¹]` and inclusion `j : U ↪ X`):
the pushforward `j_* Ω¹_{U/k}` of Kähler differentials from the normalization/smooth locus is
not coherent because its module of global sections `Ω¹_{k[t, t⁻¹]/k}` is not finitely generated
over the coordinate ring `R = k[x, y] / (y² - x³) ≅ k[t², t³]`.

Specifically, for every field `k` and `R = Algebra.adjoin k {t², t³} ⊆ k[t, t⁻¹]`:
1. `MvPolynomial (Fin 2) k ⧸ Ideal.span {X 1 ^ 2 - X 0 ^ 3}` is isomorphic as a `k`-algebra
   to `R` (via `X 0 ↦ t²`, `X 1 ↦ t³`).
2. Both principal open localizations `Localization.Away x` and `Localization.Away y` (where
   `x = t²` and `y = t³`) are isomorphic as `R`-algebras to `LaurentPolynomial k` (`k[t, t⁻¹]`).
3. The `R`-module `KaehlerDifferential k (LaurentPolynomial k)` (global sections of `j_* Ω¹_{U/k}`)
   is not finitely generated (`¬ Module.Finite R (KaehlerDifferential k (LaurentPolynomial k))`).

Notes on conventions:
- The coordinate ring of `y² = x³` is identified with the subalgebra `k[t², t³]` of
  `LaurentPolynomial k` (`k[t, t⁻¹]`), with `t = LaurentPolynomial.T 1`.
- Kähler differentials are Mathlib's `KaehlerDifferential k (LaurentPolynomial k)`.
- Showing `¬ Module.Finite R (KaehlerDifferential k (LaurentPolynomial k))` directly establishes
  non-coherence of `j_* Ω¹_{U/k}` on the affine curve `X = Spec R` (since a coherent sheaf on an
  affine Noetherian scheme has finitely generated global sections).
- This formalizes the comment remark on `mo-32524`; it does not formalize the full general
  classification of dualizing sheaves on Cohen-Macaulay varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_32524

theorem main :
    ∀ (k : Type) [Field k],
      let x : LaurentPolynomial k := LaurentPolynomial.T 2
      let y : LaurentPolynomial k := LaurentPolynomial.T 3
      let R : Subalgebra k (LaurentPolynomial k) := Algebra.adjoin k ({x, y} : Set (LaurentPolynomial k))
      let xR : R := ⟨x, Algebra.subset_adjoin (by simp)⟩
      let yR : R := ⟨y, Algebra.subset_adjoin (by simp)⟩
      Nonempty
        ((MvPolynomial (Fin 2) k ⧸
            Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3} :
              Set (MvPolynomial (Fin 2) k))) ≃ₐ[k] R) ∧
      Nonempty (Localization.Away xR ≃ₐ[R] LaurentPolynomial k) ∧
      Nonempty (Localization.Away yR ≃ₐ[R] LaurentPolynomial k) ∧
      ¬ Module.Finite R (KaehlerDifferential k (LaurentPolynomial k)) := by
  sorry

end OMA.S_mo_32524
