import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# MathOverflow 25771 — Tensor Product of Perfect Bases of Lie Algebra Representations

Berenstein and Kazhdan introduced *perfect bases* as an unquantized counterpart to crystal bases.
For a representation `V` with raising operator `E : V →ₗ[K] V`, a basis `b` indexed by `ι` is
*perfect* with crystal data `(ε, eTilde)` if:
- `E ^ (ε x + 1) (b x) = 0` for all `x`,
- `eTilde x = none ↔ ε x = 0`,
- whenever `eTilde x = some y`, `ε y + 1 = ε x` and `E (b x) - c • b y` lies in the span of basis
  vectors of strictly smaller depth `ε z < ε y` for some nonzero scalar `c`,
- `eTilde` is injective on `{x | 0 < ε x}`.

This file formalizes four core results addressing MathOverflow 25771:
1. **Intrinsic filtration and Berenstein–Kazhdan crystal uniqueness**: Every perfect basis satisfies
   `ker (E ^ k) = span {b x | ε x < k}`, and any two perfect bases of a finite-dimensional
   representation `(V, E)` have isomorphic crystals.
2. **Universal failure of the naive tensor product**: For any two nontrivial perfect bases (each
   admitting a basis vector of depth `1`), the naive tensor product basis `b₁ ⊗ b₂` is never a
   perfect basis for the Lie algebra tensor product action `E₁ ⊗ 1 + 1 ⊗ E₂`.
3. **Kashiwara's crystal tensor product**: The tensor product rule `(ε_⊗, φ_⊗, e_⊗)` on `ι₁ × ι₂`
   defines a valid crystal structure.
4. **Canonical perfect basis on `V_p ⊗ V_q`**: For all `p, q : ℕ` and any characteristic-zero field
   `K`, the tensor product of the irreducible `sl₂`-representations `V_p` and `V_q` admits a basis
   indexed directly by `Fin (p + 1) × Fin (q + 1)` that is a perfect basis for `E_p ⊗ 1 + 1 ⊗ E_q`
   and whose induced crystal structure coincides identically with Kashiwara's crystal tensor product.
-/

namespace OMA.S_mo_25771

/-- Abstract `E`-crystal axioms on an index type `ι` with string depths `ε, φ : ι → ℕ` and
raising crystal operator `eTilde : ι → Option ι`. -/
def IsCrystal {ι : Type*} (ε φ : ι → ℕ) (eTilde : ι → Option ι) : Prop :=
  (∀ x, eTilde x = none ↔ ε x = 0) ∧
  (∀ x y, eTilde x = some y → ε y + 1 = ε x ∧ φ y = φ x + 1) ∧
  (∀ x₁ x₂ y, eTilde x₁ = some y → eTilde x₂ = some y → x₁ = x₂)

/-- Berenstein–Kazhdan perfect basis predicate for a linear operator `E : V →ₗ[K] V` and a basis
`b : Module.Basis ι K V` with crystal data `(ε, eTilde)`. -/
def IsPerfectBasis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : V →ₗ[K] V) (b : Module.Basis ι K V) (ε : ι → ℕ) (eTilde : ι → Option ι) : Prop :=
  (∀ x, (E ^ (ε x + 1)) (b x) = 0) ∧
  (∀ x, eTilde x = none ↔ ε x = 0) ∧
  (∀ x y, eTilde x = some y →
    ε y + 1 = ε x ∧
    ∃ c : K, c ≠ 0 ∧ E (b x) - c • b y ∈ Submodule.span K (b '' {z | ε z < ε y})) ∧
  (∀ x₁ x₂ y, eTilde x₁ = some y → eTilde x₂ = some y → x₁ = x₂)

/-- Lie algebra tensor product action `E₁ ⊗ id + id ⊗ E₂` on `V ⊗[K] W`. -/
noncomputable def tensorLieAction {K V W : Type*} [CommSemiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (E₁ : V →ₗ[K] V) (E₂ : W →ₗ[K] W) :
    TensorProduct K V W →ₗ[K] TensorProduct K V W :=
  TensorProduct.map E₁ LinearMap.id + TensorProduct.map LinearMap.id E₂

/-- Kashiwara's `ε`-function on the tensor product crystal `ι₁ × ι₂`. -/
def tensorCrystalEps {ι₁ ι₂ : Type*} (ε₁ φ₁ : ι₁ → ℕ) (ε₂ : ι₂ → ℕ) (p : ι₁ × ι₂) : ℕ :=
  ε₁ p.1 + (ε₂ p.2 - φ₁ p.1)

/-- Kashiwara's `φ`-function on the tensor product crystal `ι₁ × ι₂`. -/
def tensorCrystalPhi {ι₁ ι₂ : Type*} (φ₁ : ι₁ → ℕ) (ε₂ φ₂ : ι₂ → ℕ) (p : ι₁ × ι₂) : ℕ :=
  φ₂ p.2 + (φ₁ p.1 - ε₂ p.2)

/-- Kashiwara's raising crystal operator `eTilde` on the tensor product crystal `ι₁ × ι₂`. -/
def tensorCrystalETilde {ι₁ ι₂ : Type*} (φ₁ : ι₁ → ℕ) (ε₂ : ι₂ → ℕ)
    (e₁ : ι₁ → Option ι₁) (e₂ : ι₂ → Option ι₂) (p : ι₁ × ι₂) : Option (ι₁ × ι₂) :=
  if ε₂ p.2 ≤ φ₁ p.1 then (e₁ p.1).map (·, p.2) else (e₂ p.2).map (p.1, ·)

/-- Standard raising operator `E` on the `(p + 1)`-dimensional irreducible `sl₂`-module
`Fin (p + 1) → K`, mapping `e_{k+1} ↦ e_k` and `e_0 ↦ 0`. -/
def sl2RaiseOp (p : ℕ) (K : Type*) [Semiring K] :
    (Fin (p + 1) → K) →ₗ[K] (Fin (p + 1) → K) where
  toFun v i := if h : i.val < p then v ⟨i.val + 1, by omega⟩ else 0
  map_add' v w := by
    ext i
    by_cases h : i.val < p <;> simp [h]
  map_smul' c v := by
    ext i
    by_cases h : i.val < p <;> simp [h]

/-- Depth `ε` on the crystal of the irreducible `sl₂`-module `V_p`. -/
def sl2Eps (p : ℕ) (k : Fin (p + 1)) : ℕ := k.val

/-- Dual depth `φ` on the crystal of the irreducible `sl₂`-module `V_p`. -/
def sl2Phi (p : ℕ) (k : Fin (p + 1)) : ℕ := p - k.val

/-- Raising crystal operator `eTilde` on the crystal of the irreducible `sl₂`-module `V_p`. -/
def sl2ETilde (p : ℕ) (k : Fin (p + 1)) : Option (Fin (p + 1)) :=
  if h : 0 < k.val then some ⟨k.val - 1, by omega⟩ else none

/-- Main theorem for MathOverflow 25771: Berenstein–Kazhdan crystal uniqueness, universal failure
of naive tensor products of perfect bases, validity of Kashiwara's crystal tensor product, and
existence of a canonical perfect basis on `V_p ⊗ V_q` intertwining the crystal tensor product. -/
theorem main :
    (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V]
      (E : V →ₗ[K] V) (ι₁ ι₂ : Type) [Fintype ι₁] [Fintype ι₂]
      (b₁ : Module.Basis ι₁ K V) (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (b₂ : Module.Basis ι₂ K V) (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsPerfectBasis E b₁ ε₁ e₁ →
      IsPerfectBasis E b₂ ε₂ e₂ →
      (∀ k : ℕ, LinearMap.ker (E ^ k) = Submodule.span K (b₁ '' {x | ε₁ x < k})) ∧
      (∀ k : ℕ, (Finset.univ.filter (fun x => ε₁ x = k)).card =
        (Finset.univ.filter (fun y => ε₂ y = k)).card) ∧
      (∃ ψ : ι₁ ≃ ι₂, (∀ x, ε₂ (ψ x) = ε₁ x) ∧ (∀ x, e₂ (ψ x) = (e₁ x).map ψ))) ∧
    (∀ (K : Type) [Field K]
      (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (E₁ : V →ₗ[K] V) (E₂ : W →ₗ[K] W)
      (ι₁ ι₂ : Type)
      (b₁ : Module.Basis ι₁ K V) (ε₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (b₂ : Module.Basis ι₂ K W) (ε₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsPerfectBasis E₁ b₁ ε₁ e₁ →
      IsPerfectBasis E₂ b₂ ε₂ e₂ →
      (∃ x : ι₁, ε₁ x = 1) →
      (∃ y : ι₂, ε₂ y = 1) →
      ¬ ∃ (ε : ι₁ × ι₂ → ℕ) (eTilde : ι₁ × ι₂ → Option (ι₁ × ι₂)),
        IsPerfectBasis (tensorLieAction E₁ E₂) (b₁.tensorProduct b₂) ε eTilde) ∧
    (∀ (ι₁ ι₂ : Type) (ε₁ φ₁ : ι₁ → ℕ) (e₁ : ι₁ → Option ι₁)
      (ε₂ φ₂ : ι₂ → ℕ) (e₂ : ι₂ → Option ι₂),
      IsCrystal ε₁ φ₁ e₁ →
      IsCrystal ε₂ φ₂ e₂ →
      IsCrystal (tensorCrystalEps ε₁ φ₁ ε₂) (tensorCrystalPhi φ₁ ε₂ φ₂)
        (tensorCrystalETilde φ₁ ε₂ e₁ e₂)) ∧
    (∀ (p q : ℕ) (K : Type) [Field K] [CharZero K],
      IsCrystal (sl2Eps p) (sl2Phi p) (sl2ETilde p) ∧
      IsPerfectBasis (sl2RaiseOp p K) (Pi.basisFun K (Fin (p + 1))) (sl2Eps p) (sl2ETilde p) ∧
      ∃ u : Module.Basis (Fin (p + 1) × Fin (q + 1)) K
          (TensorProduct K (Fin (p + 1) → K) (Fin (q + 1) → K)),
        IsPerfectBasis
          (tensorLieAction (sl2RaiseOp p K) (sl2RaiseOp q K))
          u
          (tensorCrystalEps (sl2Eps p) (sl2Phi p) (sl2Eps q))
          (tensorCrystalETilde (sl2Phi p) (sl2Eps q) (sl2ETilde p) (sl2ETilde q))) := by
  sorry

end OMA.S_mo_25771
