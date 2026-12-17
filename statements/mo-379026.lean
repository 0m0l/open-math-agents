import Mathlib

namespace OMA.S_mo_379026

/-- The `r`-th Loewy (Jacobson radical) layer `J^r M / J^{r+1} M` of an `A`-module `M`. -/
noncomputable abbrev loewyLayer (A M : Type*) [Ring A] [AddCommGroup M] [Module A M]
    (r : ℕ) : Type _ :=
  ↥((Ring.jacobson A ^ r) • (⊤ : Submodule A M)) ⧸
    ((Ring.jacobson A ^ (r + 1)) • (⊤ : Submodule A M)).comap
      ((Ring.jacobson A ^ r) • (⊤ : Submodule A M)).subtype

universe u v

/--
For any field `k` of characteristic `2`, the group algebra `A = k[S_4]` has Loewy length `4`,
exactly two isomorphism classes of simple modules `S₁` (dimension `1`) and `S₂` (dimension `2`),
and decomposes as `A ≃ₗ[A] P₁ × P₂ × P₂` into two non-isomorphic `8`-dimensional projective
indecomposable modules `P₁` and `P₂` with Loewy layers:
- `P₁`: `S₁`, `S₁ × S₂`, `S₁ × S₂`, `S₁`
- `P₂`: `S₂`, `S₁ × S₂`, `S₁`, `S₂`.
-/
theorem main :
    ∀ {k : Type u} [Field k] [CharP k 2],
      let A := MonoidAlgebra k (Equiv.Perm (Fin 4))
      (Ring.jacobson A ^ 4 = ⊥ ∧ Ring.jacobson A ^ 3 ≠ ⊥) ∧
      ∃ (S₁ S₂ P₁ P₂ : Type u)
        (_ : AddCommGroup S₁) (_ : Module A S₁) (_ : Module k S₁) (_ : IsScalarTower k A S₁)
        (_ : AddCommGroup S₂) (_ : Module A S₂) (_ : Module k S₂) (_ : IsScalarTower k A S₂)
        (_ : AddCommGroup P₁) (_ : Module A P₁) (_ : Module k P₁) (_ : IsScalarTower k A P₁)
        (_ : AddCommGroup P₂) (_ : Module A P₂) (_ : Module k P₂) (_ : IsScalarTower k A P₂),
        IsSimpleModule A S₁ ∧ Module.finrank k S₁ = 1 ∧
        IsSimpleModule A S₂ ∧ Module.finrank k S₂ = 2 ∧
        (∀ (S : Type v) [AddCommGroup S] [Module A S],
          IsSimpleModule A S → Nonempty (S ≃ₗ[A] S₁) ∨ Nonempty (S ≃ₗ[A] S₂)) ∧
        Module.Projective A P₁ ∧ Module.Projective A P₂ ∧
        (∀ M N : Submodule A P₁, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥) ∧
        (∀ M N : Submodule A P₂, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥) ∧
        Module.finrank k P₁ = 8 ∧ Module.finrank k P₂ = 8 ∧
        IsEmpty (P₁ ≃ₗ[A] P₂) ∧
        Nonempty (A ≃ₗ[A] P₁ × P₂ × P₂) ∧
        Nonempty (loewyLayer A P₁ 0 ≃ₗ[A] S₁) ∧
        Nonempty (loewyLayer A P₁ 1 ≃ₗ[A] S₁ × S₂) ∧
        Nonempty (loewyLayer A P₁ 2 ≃ₗ[A] S₁ × S₂) ∧
        Nonempty (loewyLayer A P₁ 3 ≃ₗ[A] S₁) ∧
        (Ring.jacobson A ^ 4) • (⊤ : Submodule A P₁) = ⊥ ∧
        Nonempty (loewyLayer A P₂ 0 ≃ₗ[A] S₂) ∧
        Nonempty (loewyLayer A P₂ 1 ≃ₗ[A] S₁ × S₂) ∧
        Nonempty (loewyLayer A P₂ 2 ≃ₗ[A] S₁) ∧
        Nonempty (loewyLayer A P₂ 3 ≃ₗ[A] S₂) ∧
        (Ring.jacobson A ^ 4) • (⊤ : Submodule A P₂) = ⊥ := by
  sorry

end OMA.S_mo_379026
