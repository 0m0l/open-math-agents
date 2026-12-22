import Mathlib

/-!
# Augmentation ideal and ρ-isotypic spaces

Formalization of Question 1 from MathOverflow 326918
(https://mathoverflow.net/questions/326918), originally concerning Rubin's 1987
Inventiones paper "Global units and Ideal class groups":
For a finite group `G`, a subgroup `Δ ≤ G`, and a commutative ring `R` in which
`|Δ|` is a unit (such as `ℤ / p^n ℤ` with `p ∤ |Δ|`), if `e ∈ R[G]` is orthogonal
to the trivial idempotent `∑ δ ∈ Δ, [δ]` (as is the `ρ`-idempotent `e_ρ` for any
nontrivial irreducible representation `ρ ≠ 1` of `Δ`), then the `ρ`-isotypic
component `e · R[G]` is contained in the augmentation ideal of `R[G]`.
-/

namespace OMA.S_mo_326918

/-- The augmentation ring homomorphism `R[G] →+* R` sending every group element to `1`. -/
noncomputable def augmentation (R : Type*) [CommRing R] (G : Type*) [Group G] :
    MonoidAlgebra R G →+* R :=
  (MonoidAlgebra.lift R R G (1 : G →* R)).toRingHom

theorem main :
    ∀ {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
      (Δ : Subgroup G) [Fintype Δ]
      (_ : IsUnit (Fintype.card Δ : R))
      (e : MonoidAlgebra R G),
      e * (∑ δ : Δ, MonoidAlgebra.single (δ : G) (1 : R)) = 0 →
      ∀ x : MonoidAlgebra R G, e * x ∈ RingHom.ker (augmentation R G) := by
  sorry

end OMA.S_mo_326918
