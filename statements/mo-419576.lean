import Mathlib

/-!
# Reflexive Double Duals and Tensor-Dual Obstruction in Symmetric Monoidal Closed Categories (MO 419576)

Source: https://mathoverflow.net/q/419576
Claim location: Question body (double-dual reflexivity `[[M, R], R] ≅ M`, idempotence of the
double-dual adjunction on objects whose dual is reflexive, and the tensor-dual comparison
`[M ⊗ N, R] ≅ [M, R] ⊗ [N, R]`).

This formalizes the categorical core in any symmetric monoidal closed category `C` together
with the infinite-dimensional algebraic obstruction over any field `k`:
1. **Self-adjoint double dual and idempotent adjunction:** Fix a dualizing object `R : C`,
   let `D M := M ⟶[C] R` with contravariant action `dualMap f := (MonoidalClosed.pre f).app R`,
   and let `ev M : M ⟶ D (D M)` be the canonical double-dual evaluation
   `MonoidalClosed.curry ((MonoidalCategory.braiding (D M) M).hom ≫ (ihom.ev M).app R)`. Then:
   - `(a)` Self-adjunction: for all `M, N : C`, `(M ⟶ D N) ≃ (N ⟶ D M)` naturally in `M, N`.
   - `(b)` Naturality of `ev`: for every `f : M ⟶ N`, `ev M ≫ dualMap (dualMap f) = f ≫ ev N`.
   - `(c)` Triple-dual triangle identity: for every `M : C`, `ev (D M) ≫ dualMap (ev M) = 𝟙 (D M)`.
   - `(d)` Reflexivity preservation: if `IsIso (ev M)`, then `IsIso (ev (D M))`.
   - `(e)` Idempotence equivalence (TFAE): for every `M : C`, `IsIso (ev (D M))`,
     `IsIso (dualMap (ev M))`, and `Epi (ev (D M))` are equivalent.
   - `(f)` Contravariant full faithfulness on reflexive objects: if `IsIso (ev M)` and
     `IsIso (ev N)`, then `dualMap : (M ⟶ N) → (D N ⟶ D M)` is bijective and reflects isomorphisms.
   - `(g)` Double-dual monad laws and idempotence: `T M := D (D M)` with unit `η M := ev M`
     and multiplication `μ M := dualMap (ev (D M))` satisfies both unit laws and associativity
     unconditionally, and whenever `IsIso (ev (D M))` both `IsIso (μ M)` and `IsIso (η (T M))`.
   - `(h)` Internal tensor-dual adjunction and unit: `((M ⊗ N) ⟶[C] R) ≅ (M ⟶[C] (N ⟶[C] R))`
     and `(𝟙_ C ⟶[C] R) ≅ R`, plus a canonical comparison map `κ M N : D M ⊗ D N ⟶ D (M ⊗ N)`
     for any multiplication `mulR : R ⊗ R ⟶ R`.
2. **Failure of `[V ⊗ V, k] ≅ [V, k] ⊗ [V, k]` for infinite-dimensional `V`:** Over any field
   `k` and `V := ℕ →₀ k`, the double-dual evaluation `V →ₗ[k] ((V →ₗ[k] k) →ₗ[k] k)` is
   injective, and the canonical linear map `κ : (V →ₗ[k] k) ⊗[k] (V →ₗ[k] k) →ₗ[k] ((V ⊗[k] V) →ₗ[k] k)`
   sending `φ ⊗ₜ ψ` to `v ⊗ₜ w ↦ φ v * ψ w` is not surjective (witnessed by the Kronecker delta
   pairing `δ(e_i ⊗ e_j) = δ_{ij}`, since every element in the image has finite rank).

Note: This formalizes the symmetric monoidal closed categorical structure and the explicit
field-level counterexample; it does not construct the condensed category `Sh(S, Ab)`, its
derived category `D`, Banach-Smith duality, or the entropy/continuum-hypothesis remarks in
the comment.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_419576

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.SymmetricCategory CategoryTheory.MonoidalClosed
open scoped TensorProduct

theorem main : (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (R : C), let D : C → C := fun M => (ihom M).obj R; let dualMap : ∀ {M N : C}, (M ⟶ N) → (D N ⟶ D M) := fun f => (MonoidalClosed.pre f).app R; let ev : ∀ M : C, M ⟶ D (D M) := fun M => MonoidalClosed.curry ((BraidedCategory.braiding (D M) M).hom ≫ (ihom.ev M).app R); (∀ M N : C, Nonempty ((M ⟶ D N) ≃ (N ⟶ D M))) ∧ (∀ {M N : C} (f : M ⟶ N), ev M ≫ dualMap (dualMap f) = f ≫ ev N) ∧ (∀ M : C, ev (D M) ≫ dualMap (ev M) = 𝟙 (D M)) ∧ (∀ M : C, IsIso (ev M) → IsIso (ev (D M))) ∧ (∀ M : C, (IsIso (ev (D M)) ↔ IsIso (dualMap (ev M))) ∧ (IsIso (dualMap (ev M)) ↔ Epi (ev (D M)))) ∧ (∀ {M N : C}, IsIso (ev M) → IsIso (ev N) → Function.Bijective (fun f : M ⟶ N => dualMap f) ∧ (∀ f : M ⟶ N, IsIso (dualMap f) → IsIso f)) ∧ (∀ M : C, ev (D (D M)) ≫ dualMap (ev (D M)) = 𝟙 (D (D M)) ∧ dualMap (dualMap (ev M)) ≫ dualMap (ev (D M)) = 𝟙 (D (D M)) ∧ dualMap (dualMap (dualMap (ev (D M)))) ≫ dualMap (ev (D M)) = dualMap (ev (D (D (D M)))) ≫ dualMap (ev (D M)) ∧ (IsIso (ev (D M)) → IsIso (dualMap (ev (D M))) ∧ IsIso (ev (D (D M))))) ∧ (∀ M N : C, Nonempty ((ihom (M ⊗ N)).obj R ≅ (ihom M).obj ((ihom N).obj R))) ∧ Nonempty ((ihom (𝟙_ C)).obj R ≅ R) ∧ (∀ (mulR : R ⊗ R ⟶ R), ∃ κ : ∀ M N : C, D M ⊗ D N ⟶ D (M ⊗ N), ∀ {M₁ M₂ N₁ N₂ : C} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂), (dualMap f ⊗ₘ dualMap g) ≫ κ M₁ N₁ = κ M₂ N₂ ≫ dualMap (f ⊗ₘ g))) ∧ (∀ (k : Type u) [Field k], let V := ℕ →₀ k; Function.Injective (Module.Dual.eval k V) ∧ (∃ κ : ((V →ₗ[k] k) ⊗[k] (V →ₗ[k] k)) →ₗ[k] ((V ⊗[k] V) →ₗ[k] k), (∀ (φ ψ : V →ₗ[k] k) (v w : V), κ (φ ⊗ₜ[k] ψ) (v ⊗ₜ[k] w) = φ v * ψ w) ∧ ¬ Function.Surjective κ)) := by sorry

end OMA.S_mo_419576
