import Mathlib

/-!
# Special unitary group embeds into special orthogonal group in all characteristics

Source: https://arxiv.org/abs/2208.12072 (singular local models / seminormalized affine flag
varieties, singlocmodels.tex, Lemma \ref{lem_unitary_inside_orthogonal}).

The claim states that for a quadratic field extension L/K, an L-vector space V, and a
semi-regular L-hermitian form q on V, there exists a non-degenerate quadratic form r on V
viewed as a K-vector space such that SU(V, q) lies inside SO(_K V, r).

Conventions mapped to Mathlib:
- `L/K` is a separable quadratic field extension (`Module.finrank K L = 2`,
  `Algebra.IsSeparable K L`) with non-trivial `K`-algebra automorphism `sigma : L ≃ₐ[K] L`
  (covering all characteristics, including `char K = 2` and `char K = 0`).
- `V` is a finite-dimensional `L`-vector space equipped with the restricted `K`-vector space
  structure (`IsScalarTower K L V`) and a non-degenerate `sigma`-hermitian sesquilinear form
  `B : V →ₗ[L] V →ₛₗ[σ.toRingHom] L` (`∀ x y, σ (B x y) = B y x`, left-separating).
  In characteristic 2, this encodes the semi-regular hermitian forms `q(x) = B(x, x)`
  (such as `(L, N)` and the hermitian hyperbolic plane `(L², x σ(y) + σ(x) y)`).
- Non-degeneracy of the constructed `r : QuadraticForm K V` is stated as
  `r.polarBilin.SeparatingLeft` and `r.radical = ⊥` (regularity of the polar bilinear form,
  matching the paper proof for `p = 2` as well as `p ≠ 2`).
- Every `g ∈ SU(V, B)` (`g : V ≃ₗ[L] V` preserving `B` with `det_L g = 1`) preserves `r`
  (`r.comp (g.toLinearMap.restrictScalars K) = r`) and has `det_K g = 1`
  (`LinearMap.det (g.toLinearMap.restrictScalars K) = 1`).
- Note: the statement in fact holds for all `g` preserving only `x ↦ B x x`, and uniformly
  across all characteristics. Not stated: inseparable quadratic extensions, the affine flag
  variety line-bundle construction, and other results of the paper.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_12072

/-- Lemma `lem_unitary_inside_orthogonal` of arXiv:2208.12072: for any separable quadratic
extension `L/K` and finite-dimensional non-degenerate hermitian space `(V, B)` over `L`,
there exists a non-degenerate quadratic form `r` on `V` over `K` such that `SU(V, B) ⊆ SO(V, r)`. -/
theorem main :
    ∀ {K L V : Type*} [Field K] [Field L] [Algebra K L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L]
      (_ : Module.finrank K L = 2)
      [AddCommGroup V] [Module L V] [Module K V] [IsScalarTower K L V]
      [FiniteDimensional L V]
      (σ : L ≃ₐ[K] L) (_ : σ ≠ AlgEquiv.refl)
      (B : V →ₗ[L] V →ₛₗ[σ.toRingHom] L)
      (_ : ∀ x y : V, σ (B x y) = B y x)
      (_ : ∀ x : V, (∀ y : V, B x y = 0) → x = 0),
      ∃ r : QuadraticForm K V,
        r.polarBilin.SeparatingLeft ∧
        r.radical = ⊥ ∧
        ∀ g : V ≃ₗ[L] V,
          (∀ x y : V, B (g x) (g y) = B x y) →
          LinearMap.det g.toLinearMap = 1 →
          (∀ x : V, r (g x) = r x) ∧
          LinearMap.det (g.toLinearMap.restrictScalars K) = 1 := by
  sorry

end OMA.S_arxiv_2208_12072
