import Mathlib

/-!
# Dold–Kan Delooping `B A ↔ A[1]` and `Ext¹` as a Quotient of `RHom` (MO 378776)

Source: https://mathoverflow.net/q/378776
Claim location: Comment 0 on the question:
1. "Under the Dold-Kan correspondence between simplicial abelian groups and chain complexes,
   `B` corresponds to `[1]`."
2. "`Ext^1` is a quotient of that `RHom`, not a subspace, so this is an example of a quotient
   space rather than an underived quotient."

This formalizes both statements precisely:
1. **Dold–Kan delooping:** In any abelian category `C`, for any object `A : C`, let
   `BA := CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A)` be the
   simplicial object corresponding to `A[1]` (concentrated in homological degree `1`). Then:
   - `CategoryTheory.Abelian.DoldKan.N.obj BA ≅ (HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A`;
   - `(N.obj BA).X 1 ≅ A`, and `(N.obj BA).X n` is a zero object for every `n ≠ 1`;
   - the `0`-simplices `BA.obj (op (SimplexCategory.mk 0))` form a zero object (so `BA` is
     connected in the Dold–Kan sense).
2. **`Ext¹` as a quotient of `1`-cocycles, and explicit non-embedding:**
   - For any commutative ring `R`, `R`-modules `G, A`, and exact sequence
     `P₂ →[d₁] P₁ →[d₀] P₀ →[ε] G → 0`, the dual cochain complex
     `δ⁰ : (P₀ →ₗ[R] A) →ₗ[R] (P₁ →ₗ[R] A)`, `δ¹ : (P₁ →ₗ[R] A) →ₗ[R] (P₂ →ₗ[R] A)`
     satisfies `δ¹ ∘ₗ δ⁰ = 0`, `ker δ⁰ ≃ₗ[R] (G →ₗ[R] A)`, and the quotient
     `Ext1 := ker δ¹ ⧸ comap (ker δ¹).subtype (range δ⁰)` admits a canonical surjective
     `R`-linear map `ker δ¹ →ₗ[R] Ext1` with kernel `comap (ker δ¹).subtype (range δ⁰)`.
   - Over `R = ℤ` with `G = ZMod 2` and `A = ℤ`, the free resolution
     `0 → ℤ →[· 2] ℤ → ZMod 2 → 0` yields `ker δ¹ = ⊤ ≃ₗ[ℤ] ℤ` and
     `Ext1 ≃ₗ[ℤ] ZMod 2`, which is nontrivial and admits **no** injective `ℤ`-linear map
     into `ker δ¹` (nor into `ℤ →ₗ[ℤ] ℤ`), demonstrating that `Ext¹` is strictly a
     quotient and cannot embed as a submodule of the `1`-cocycles.

Note: This formalizes the algebraic / Dold–Kan facts stated in comment 0; it does not
construct the fppf sheaf `BG_m` or a derived dual abelian scheme.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_378776

open CategoryTheory CategoryTheory.Limits Opposite

theorem main : (∀ {C : Type u} [Category.{v} C] [Abelian C] (A : C), let BA := (CategoryTheory.Abelian.DoldKan.Γ (A := C)).obj ((HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A); Nonempty ((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA ≅ (HomologicalComplex.single C (ComplexShape.down ℕ) 1).obj A) ∧ Nonempty (((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X 1 ≅ A) ∧ (∀ n : ℕ, n ≠ 1 → IsZero (((CategoryTheory.Abelian.DoldKan.N (A := C)).obj BA).X n)) ∧ IsZero (BA.obj (op (SimplexCategory.mk 0)))) ∧ (∀ {R : Type u} [CommRing R] (G A P0 P1 P2 : Type u) [AddCommGroup G] [Module R G] [AddCommGroup A] [Module R A] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1] [AddCommGroup P2] [Module R P2] (ε : P0 →ₗ[R] G) (d0 : P1 →ₗ[R] P0) (d1 : P2 →ₗ[R] P1) (_hε : Function.Surjective ε) (_he0 : d0.range = ε.ker) (_he1 : d1.range = d0.ker), ∃ (δ0 : (P0 →ₗ[R] A) →ₗ[R] (P1 →ₗ[R] A)) (δ1 : (P1 →ₗ[R] A) →ₗ[R] (P2 →ₗ[R] A)) (q : LinearMap.ker δ1 →ₗ[R] (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range)), (∀ f, δ0 f = f ∘ₗ d0) ∧ (∀ f, δ1 f = f ∘ₗ d1) ∧ (δ1 ∘ₗ δ0 = 0) ∧ Nonempty (LinearMap.ker δ0 ≃ₗ[R] (G →ₗ[R] A)) ∧ Function.Surjective q ∧ q.ker = Submodule.comap (LinearMap.ker δ1).subtype δ0.range) ∧ (∃ (ε : ℤ →ₗ[ℤ] ZMod 2) (d0 : ℤ →ₗ[ℤ] ℤ) (d1 : (Fin 0 → ℤ) →ₗ[ℤ] ℤ) (δ0 : (ℤ →ₗ[ℤ] ℤ) →ₗ[ℤ] (ℤ →ₗ[ℤ] ℤ)) (δ1 : (ℤ →ₗ[ℤ] ℤ) →ₗ[ℤ] ((Fin 0 → ℤ) →ₗ[ℤ] ℤ)), Function.Surjective ε ∧ d0.range = ε.ker ∧ d1.range = d0.ker ∧ (∀ f, δ0 f = f ∘ₗ d0) ∧ (∀ f, δ1 f = f ∘ₗ d1) ∧ Nonempty (LinearMap.ker δ1 ≃ₗ[ℤ] ℤ) ∧ Nonempty ((LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) ≃ₗ[ℤ] ZMod 2) ∧ Nontrivial (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) ∧ ¬ ∃ ι : (LinearMap.ker δ1 ⧸ Submodule.comap (LinearMap.ker δ1).subtype δ0.range) →ₗ[ℤ] LinearMap.ker δ1, Function.Injective ι) := by sorry

end OMA.S_mo_378776
