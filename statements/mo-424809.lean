import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Good and Special Maximal Compact Subgroups in p-adic Unitary Groups (mo-424809)

Let `E / F` be a quadratic extension of a discretely valued non-archimedean local field
(such as a quadratic extension `E / ℚ_p`, either unramified or ramified), with Galois
involution `σ`, valuation ring `O_E`, and uniformizer `ϖ`. Let `(V, h)` be a finite-dimensional
nondegenerate `E`-Hermitian space with Witt decomposition `V = H^r ⊕ V₀`, where `H^r` is the
orthogonal sum of `r` hyperbolic planes and `(V₀, h₀)` is an anisotropic `E`-Hermitian kernel
equipped with its maximal `O_E`-lattice `L_{V₀}`.

For each `0 ≤ s ≤ r`, the standard vertex lattice `L_s` in the Bruhat–Tits building of the
unitary group `G = U(V, h)` satisfies `ϖ L_s# ⊆ L_s ⊆ L_s#`, and its stabilizer `K_s = Stab_G(L_s)`
is a maximal compact subgroup of `G`.

We formalize from first principles:
1. The Bruhat–Tits parahoric chain property `ϖ L_s# ⊆ L_s ⊆ L_s#` for every `0 ≤ s ≤ r`.
2. Specialness: `K_s` represents the full relative Weyl group `W₀ = (ℤ/2)^r ⋊ S_r`
   if and only if `s = 0` or `s = r`.
3. Goodness (Iwasawa decomposition, Bruhat–Tits I, Def. 4.4.1): `G = P₀ · K_s` for the
   minimal `F`-parabolic subgroup `P₀` (stabilizer of the standard maximal isotropic flag)
   if and only if `s = 0` or `s = r`.
4. Direct resolution of mo-424809: every special maximal compact subgroup `K_s` of `U(V, h)`
   is good, and among the standard vertex-lattice stabilizers `K_s`, goodness is equivalent
   to specialness.
-/

namespace OMA.S_mo_424809

open scoped BigOperators

/-- A field `E` equipped with an involutive ring automorphism `σ`, a `σ`-stable discrete
valuation ring `O ⊆ E`, and a uniformizer `ϖ ∈ O` satisfying `σ ϖ = ε * ϖ` for a unit `ε ∈ O×`.
This models every quadratic extension `E / F` of a discretely valued local field (including
both unramified and ramified quadratic extensions of `ℚ_p` for any prime `p`). -/
structure DVRQuadExt (E : Type) [Field E] where
  /-- The Galois involution `σ : E ≃+* E`. -/
  σ : E ≃+* E
  /-- `σ` is an involution. -/
  σ_invol : ∀ x : E, σ (σ x) = x
  /-- The valuation ring `O_E ⊆ E`. -/
  O : Subring E
  /-- `O_E` is stable under `σ`. -/
  O_σ : ∀ x : E, x ∈ O → σ x ∈ O
  /-- Uniformizer `ϖ` of `O_E`. -/
  ϖ : E
  /-- `ϖ ∈ O_E`. -/
  ϖ_mem : ϖ ∈ O
  /-- `ϖ ≠ 0`. -/
  ϖ_ne_zero : ϖ ≠ 0
  /-- `ϖ` is not a unit in `O_E`. -/
  ϖ_inv_not_mem : ϖ⁻¹ ∉ O
  /-- Discrete valuation decomposition: every nonzero element of `E` is `u * ϖ ^ k` with
  `u ∈ O_E×` and `k : ℤ`. -/
  val_decomp : ∀ x : E, x ≠ 0 → ∃ (k : ℤ) (u : E), u ∈ O ∧ u⁻¹ ∈ O ∧ x = u * ϖ ^ k
  /-- Unit relating `σ ϖ` and `ϖ`: `σ ϖ = ε * ϖ` with `ε ∈ O_E×`. -/
  ε : E
  /-- `ε ∈ O_E`. -/
  ε_mem : ε ∈ O
  /-- `ε⁻¹ ∈ O_E`. -/
  ε_inv_mem : ε⁻¹ ∈ O
  /-- `σ ϖ = ε * ϖ`. -/
  σ_ϖ : σ ϖ = ε * ϖ

/-- An anisotropic `E`-Hermitian kernel `(V₀, h₀)` of dimension `d₀` equipped with its
maximal `O_E`-lattice `O_E^{d₀}`. -/
structure AnisoKernel {E : Type} [Field E] (D : DVRQuadExt E) where
  /-- Dimension of the anisotropic kernel `V₀`. -/
  d₀ : ℕ
  /-- The `E`-Hermitian form `h₀ : V₀ × V₀ → E`. -/
  h₀ : (Fin d₀ → E) → (Fin d₀ → E) → E
  /-- Additivity in the first argument. -/
  h₀_add_left : ∀ x₁ x₂ y, h₀ (x₁ + x₂) y = h₀ x₁ y + h₀ x₂ y
  /-- `E`-linearity in the first argument. -/
  h₀_smul_left : ∀ (a : E) x y, h₀ (a • x) y = a * h₀ x y
  /-- Hermitian symmetry: `h₀(y, x) = σ(h₀(x, y))`. -/
  h₀_herm : ∀ x y, h₀ y x = D.σ (h₀ x y)
  /-- Integrality on the maximal lattice: `h₀(L_{V₀}, L_{V₀}) ⊆ O_E`. -/
  h₀_int : ∀ x y, (∀ j, x j ∈ D.O) → (∀ j, y j ∈ D.O) → h₀ x y ∈ D.O
  /-- Anisotropic maximality at valuation 2: if `x ∈ L_{V₀}` has `h₀(x, x) ∈ ϖ σ(ϖ) O_E`,
  then `x ∈ ϖ L_{V₀}`. -/
  h₀_aniso_L0 : ∀ x, (∀ j, x j ∈ D.O) →
    h₀ x x * (D.ϖ * D.σ D.ϖ)⁻¹ ∈ D.O → ∀ j, x j * D.ϖ⁻¹ ∈ D.O
  /-- Anisotropic maximality at valuation 1: if `x ∈ L_{V₀}` has `h₀(x, x) ∈ ϖ O_E`,
  then `h₀(y, x) ∈ ϖ O_E` for all `y ∈ L_{V₀}`. -/
  h₀_aniso_Lr : ∀ x, (∀ j, x j ∈ D.O) →
    h₀ x x * D.ϖ⁻¹ ∈ D.O → ∀ y, (∀ j, y j ∈ D.O) → h₀ y x * D.ϖ⁻¹ ∈ D.O

/-- The `E`-Hermitian space `V = H^r ⊕ V₀` of Witt index `r` with anisotropic kernel `K₀`.
A vector `(x, y, z)` represents `∑ᵢ (xᵢ eᵢ + yᵢ fᵢ) + z`. -/
abbrev HSpace {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D) : Type :=
  (Fin r → E) × (Fin r → E) × (Fin K₀.d₀ → E)

/-- The `E`-Hermitian form on `V = H^r ⊕ V₀`:
`h((x, y, z), (x', y', z')) = ∑ᵢ (xᵢ σ(y'ᵢ) + yᵢ σ(x'ᵢ)) + h₀(z, z')`. -/
def hermForm {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (u w : HSpace D r K₀) : E :=
  (∑ i : Fin r, (u.1 i * D.σ (w.2.1 i) + u.2.1 i * D.σ (w.1 i))) + K₀.h₀ u.2.2 w.2.2

/-- The unitary group `G = U(V, h)` of `E`-linear automorphisms preserving `hermForm`. -/
structure UnitaryGroup {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D) where
  /-- Forward map. -/
  toFun : HSpace D r K₀ → HSpace D r K₀
  /-- Inverse map. -/
  invFun : HSpace D r K₀ → HSpace D r K₀
  /-- Left inverse law. -/
  left_inv : ∀ v, invFun (toFun v) = v
  /-- Right inverse law. -/
  right_inv : ∀ v, toFun (invFun v) = v
  /-- Additivity. -/
  map_add : ∀ u v, toFun (u + v) = toFun u + toFun v
  /-- `E`-linearity. -/
  map_smul : ∀ (a : E) v, toFun (a • v) = a • toFun v
  /-- Preservation of the Hermitian form. -/
  map_herm : ∀ u v, hermForm (toFun u) (toFun v) = hermForm u v

/-- Composition in `U(V, h)`. -/
def UnitaryGroup.comp {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g₁ g₂ : UnitaryGroup D r K₀) : UnitaryGroup D r K₀ where
  toFun v := g₁.toFun (g₂.toFun v)
  invFun v := g₂.invFun (g₁.invFun v)
  left_inv v := by rw [g₁.left_inv, g₂.left_inv]
  right_inv v := by rw [g₂.right_inv, g₁.right_inv]
  map_add u v := by rw [g₂.map_add, g₁.map_add]
  map_smul a v := by rw [g₂.map_smul, g₁.map_smul]
  map_herm u v := by rw [g₁.map_herm, g₂.map_herm]

/-- The `k`-th subspace `W_k = span_E(e₀, ..., e_{k-1})` of the standard maximal isotropic flag. -/
def stdIsoFlag {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (k : ℕ) (v : HSpace D r K₀) : Prop :=
  (∀ i : Fin r, k ≤ i.val → v.1 i = 0) ∧ v.2.1 = 0 ∧ v.2.2 = 0

/-- Minimal `F`-parabolic subgroup `P₀ ⊆ U(V, h)`: stabilizers of the standard maximal
isotropic flag `0 = W₀ ⊂ W₁ ⊂ ... ⊂ W_r`. -/
def IsMinParabolic {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) : Prop :=
  ∀ k : ℕ, k ≤ r → ∀ v : HSpace D r K₀, stdIsoFlag k v ↔ stdIsoFlag k (g.toFun v)

/-- Standard Bruhat–Tits vertex lattice `L_s ⊆ V` for `0 ≤ s ≤ r`:
`x_i ∈ O_E`, `y_i ∈ O_E` for `i < r - s`, `y_i ∈ ϖ O_E` for `i ≥ r - s`, and `z ∈ L_{V₀}`. -/
def stdLattice {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (s : ℕ) (v : HSpace D r K₀) : Prop :=
  (∀ i : Fin r, v.1 i ∈ D.O) ∧
  (∀ i : Fin r, i.val < r - s → v.2.1 i ∈ D.O) ∧
  (∀ i : Fin r, r - s ≤ i.val → v.2.1 i * D.ϖ⁻¹ ∈ D.O) ∧
  (∀ j : Fin K₀.d₀, v.2.2 j ∈ D.O)

/-- The Hermitian dual lattice `L_s# = { v ∈ V : h(v, L_s) ⊆ O_E }`. -/
def dualStdLattice {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (s : ℕ) (v : HSpace D r K₀) : Prop :=
  ∀ u : HSpace D r K₀, stdLattice s u → hermForm v u ∈ D.O

/-- The maximal compact subgroup `K_s = Stab_G(L_s)` stabilizing the vertex lattice `L_s`. -/
def IsLatticeStab {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (s : ℕ) (g : UnitaryGroup D r K₀) : Prop :=
  ∀ v : HSpace D r K₀, stdLattice s v ↔ stdLattice s (g.toFun v)

/-- Standard basis vector `e_i` of the `i`-th hyperbolic plane. -/
def basisE {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (i : Fin r) : HSpace D r K₀ :=
  (fun j => if j = i then 1 else 0, 0, 0)

/-- Standard basis vector `f_i` of the `i`-th hyperbolic plane. -/
def basisF {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (i : Fin r) : HSpace D r K₀ :=
  (0, fun j => if j = i then 1 else 0, 0)

/-- An element `g ∈ U(V, h)` represents the signed permutation `(δ, τ) ∈ (ℤ/2)^r ⋊ S_r`
of the relative Weyl group `W₀` if `g` maps each hyperbolic frame line `E e_i` and `E f_i`
according to `(δ, τ)`. -/
def RepresentsWeyl {E : Type} [Field E] {D : DVRQuadExt E} {r : ℕ} {K₀ : AnisoKernel D}
    (g : UnitaryGroup D r K₀) (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)) : Prop :=
  ∀ i : Fin r,
    (∃ c : E, c ≠ 0 ∧ g.toFun (basisE i) =
      c • (if δ i then basisF (τ i) else basisE (τ i))) ∧
    (∃ d : E, d ≠ 0 ∧ g.toFun (basisF i) =
      d • (if δ i then basisE (τ i) else basisF (τ i)))

/-- Specialness of the vertex lattice `L_s`: the stabilizer `K_s` maps surjectively onto
the full relative Weyl group `W₀ = (ℤ/2)^r ⋊ S_r`. -/
def IsSpecialLattice {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (s : ℕ) : Prop :=
  ∀ (δ : Fin r → Bool) (τ : Equiv.Perm (Fin r)),
    ∃ k : UnitaryGroup D r K₀, IsLatticeStab s k ∧ RepresentsWeyl k δ τ

/-- Goodness of the maximal compact subgroup `K_s` (Bruhat–Tits I, Def. 4.4.1):
the Iwasawa decomposition `G = P₀ · K_s` holds. -/
def IsGoodLattice {E : Type} [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D)
    (s : ℕ) : Prop :=
  ∀ g : UnitaryGroup D r K₀,
    ∃ (p k : UnitaryGroup D r K₀),
      IsMinParabolic p ∧ IsLatticeStab s k ∧ g.toFun = (p.comp k).toFun

/-- Main theorem (mo-424809): For every quadratic extension `E / F` of a discretely valued
field, every Witt index `r`, every anisotropic kernel `K₀`, and every `0 ≤ s ≤ r`:
1. `L_s` satisfies the Bruhat–Tits vertex lattice chain `ϖ L_s# ⊆ L_s ⊆ L_s#`.
2. `L_s` is special if and only if `s = 0` or `s = r`.
3. `K_s = Stab_G(L_s)` is good (satisfies the Iwasawa decomposition `G = P₀ · K_s`)
   if and only if `s = 0` or `s = r`.
4. In particular, every special maximal compact subgroup `K_s` of `U(V, h)` is good,
   and among the standard vertex-lattice stabilizers `K_s`, goodness is equivalent to
   specialness. -/
theorem main :
    ∀ (E : Type) [Field E] (D : DVRQuadExt E) (r : ℕ) (K₀ : AnisoKernel D) (s : ℕ), s ≤ r →
      ((∀ v : HSpace D r K₀, stdLattice s v → dualStdLattice s v) ∧
       (∀ v : HSpace D r K₀, dualStdLattice s v → stdLattice s (D.ϖ • v))) ∧
      (IsSpecialLattice D r K₀ s ↔ s = 0 ∨ s = r) ∧
      (IsGoodLattice D r K₀ s ↔ s = 0 ∨ s = r) ∧
      (IsSpecialLattice D r K₀ s ↔ IsGoodLattice D r K₀ s) := by
  sorry

end OMA.S_mo_424809
