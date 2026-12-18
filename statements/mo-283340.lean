import Mathlib

/-!
# Lifting Restricted Derivations to Universal Restricted Central Extensions

Source: https://mathoverflow.net/questions/283340

Let `K` be a field of prime characteristic `p > 0`, and let `L` be a perfect restricted Lie algebra
over `K` (i.e. `[L, L] = L`). If `π : Lhat → L` is a universal restricted central extension of `L`,
then every restricted derivation `D` of `L` lifts to a restricted derivation `Dhat` of `Lhat`
satisfying `π ∘ Dhat = D ∘ π`.
-/

namespace OMA.S_mo_283340

/-- Jacobson's `s_i(x, y)` polynomials defining the `p`-map of a sum `x + y` in a restricted
Lie algebra: `s_i(x, y)` is `(1 / i)` times the coefficient of `X^(i - 1)` in
`(ad(x) * X + ad(y))^(p - 1)(x)`. -/
noncomputable def jacobsonS (K : Type*) [Field K] (p : ℕ) (L : Type*)
    [LieRing L] [LieAlgebra K L] (i : ℕ) (x y : L) : L :=
  ((i : K)⁻¹) •
    (((Polynomial.C (LieAlgebra.ad K L x) * Polynomial.X +
      Polynomial.C (LieAlgebra.ad K L y)) ^ (p - 1)).coeff (i - 1) x)

/-- A restricted Lie algebra over a field `K` of prime characteristic `p`, equipped with a
`p`-mapping `pMap` satisfying the Jacobson axioms. -/
class RestrictedLieAlgebra (K : Type*) (p : ℕ) (L : Type*)
    [Field K] [Fact p.Prime] [CharP K p] [LieRing L] [LieAlgebra K L] where
  /-- The `p`-power operation `x ↦ x^[p]`. -/
  pMap : L → L
  /-- Homogeneity of degree `p`: `(c • x)^[p] = c^p • x^[p]`. -/
  pMap_smul : ∀ (c : K) (x : L), pMap (c • x) = (c ^ p) • pMap x
  /-- Adjoint identity: `[x^[p], y] = (ad x)^p (y)`. -/
  bracket_pMap : ∀ x y : L, ⁅pMap x, y⁆ = ((LieAlgebra.ad K L x) ^ p) y
  /-- Jacobson addition formula: `(x + y)^[p] = x^[p] + y^[p] + ∑_{i=1}^{p-1} s_i(x, y)`. -/
  pMap_add : ∀ x y : L,
    pMap (x + y) = pMap x + pMap y + ∑ i ∈ Finset.Ico 1 p, jacobsonS K p L i x y

/-- A homomorphism of restricted Lie algebras over `K`. -/
structure RestrictedLieHom (K : Type*) (p : ℕ) (L₁ L₂ : Type*)
    [Field K] [Fact p.Prime] [CharP K p]
    [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂]
    extends L₁ →ₗ⁅K⁆ L₂ where
  /-- Compatibility with the `p`-map. -/
  map_pMap : ∀ x : L₁, toFun (RestrictedLieAlgebra.pMap K p x) =
    RestrictedLieAlgebra.pMap K p (toFun x)

instance (K : Type*) (p : ℕ) (L₁ L₂ : Type*)
    [Field K] [Fact p.Prime] [CharP K p]
    [LieRing L₁] [LieAlgebra K L₁] [RestrictedLieAlgebra K p L₁]
    [LieRing L₂] [LieAlgebra K L₂] [RestrictedLieAlgebra K p L₂] :
    FunLike (RestrictedLieHom K p L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- A `K`-linear derivation of a Lie algebra `L`. -/
structure LieDerivation (K : Type*) (L : Type*)
    [CommRing K] [LieRing L] [LieAlgebra K L]
    extends L →ₗ[K] L where
  /-- Leibniz rule for the Lie bracket. -/
  map_lie : ∀ x y : L, toFun ⁅x, y⁆ = ⁅toFun x, y⁆ + ⁅x, toFun y⁆

instance (K : Type*) (L : Type*)
    [CommRing K] [LieRing L] [LieAlgebra K L] :
    FunLike (LieDerivation K L) L L where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by
    cases D₁
    cases D₂
    congr
    exact DFunLike.coe_injective h

/-- A Lie derivation `D` of a restricted Lie algebra `L` is restricted if
`D(x^[p]) = (ad x)^(p - 1) (D x)` for all `x ∈ L`. -/
def IsRestrictedDerivation (K : Type*) (p : ℕ) (L : Type*)
    [Field K] [Fact p.Prime] [CharP K p] [LieRing L] [LieAlgebra K L]
    [RestrictedLieAlgebra K p L] (D : LieDerivation K L) : Prop :=
  ∀ x : L, D (RestrictedLieAlgebra.pMap K p x) = ((LieAlgebra.ad K L x) ^ (p - 1)) (D x)

/-- A surjective restricted Lie homomorphism `q : E → L` whose kernel is central in `E`. -/
def IsRestrictedCentralExtension (K : Type*) (p : ℕ)
    [Field K] [Fact p.Prime] [CharP K p]
    {E L : Type*} [LieRing E] [LieAlgebra K E] [RestrictedLieAlgebra K p E]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (q : RestrictedLieHom K p E L) : Prop :=
  Function.Surjective q ∧ ∀ z : E, q z = 0 → ∀ e : E, ⁅z, e⁆ = 0

/-- A restricted central extension `π : Lhat → L` is universal if for every restricted central
extension `q : E → L`, there is a unique restricted Lie homomorphism `φ : Lhat → E` such that
`q ∘ φ = π`. -/
def IsUniversalRestrictedCentralExtension (K : Type*) (p : ℕ)
    [Field K] [Fact p.Prime] [CharP K p]
    {Lhat L : Type*} [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
    [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L]
    (π : RestrictedLieHom K p Lhat L) : Prop :=
  IsRestrictedCentralExtension K p π ∧
    ∀ (E : Type) [LieRing E] [LieAlgebra K E] [RestrictedLieAlgebra K p E]
      (q : RestrictedLieHom K p E L), IsRestrictedCentralExtension K p q →
      ∃! φ : RestrictedLieHom K p Lhat E, ∀ x : Lhat, q (φ x) = π x

theorem main :
    ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
      (L : Type) [LieRing L] [LieAlgebra K L] [RestrictedLieAlgebra K p L],
      ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ →
      ∀ (Lhat : Type) [LieRing Lhat] [LieAlgebra K Lhat] [RestrictedLieAlgebra K p Lhat]
        (π : RestrictedLieHom K p Lhat L),
        IsUniversalRestrictedCentralExtension K p π →
        ∀ D : LieDerivation K L, IsRestrictedDerivation K p L D →
          ∃ Dhat : LieDerivation K Lhat, IsRestrictedDerivation K p Lhat Dhat ∧
            ∀ x : Lhat, π (Dhat x) = D (π x) := by
  sorry

end OMA.S_mo_283340
