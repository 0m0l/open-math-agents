/-
Constructible sheaf presentation on a stratified space: finite-type Z-modules and free presentations

Source: https://mathoverflow.net/questions/405959
Given a constructible etale sheaf F of Z-modules (finite-type stalks) on a qcqs
scheme X stratified by U_n = empty subset U_{n-1} subset ... subset U_0 = X,
the question asks how to reconstruct a presentation Z_V -> Z_U -> F -> 0 from
the locally constant strata pieces F_i on X_i = U_i \ U_{i+1}.

We formalize the exact stalk-level abelian-category closure, free-presentation
existence, and stratification partition theorems:
1. Closure of finitely generated Z-modules under extensions, submodules, and quotients:
   For any exact sequence 0 -> A ->[f] B ->[g] C -> 0 of additive abelian groups
   (with f injective, g surjective, range f = ker g):
   - If A and C are Module.Finite Z, then B is Module.Finite Z (gluing strata!);
   - If B is Module.Finite Z, then every subgroup H <= B and every quotient B / H
     are Module.Finite Z (since Z is Noetherian!).
2. Existence of a finite free presentation Z^m -> Z^n -> M -> 0:
   For EVERY finitely generated abelian group M (Module.Finite Z M), there exist
   natural numbers n, m and Z-linear maps p : (Fin n -> Z) ->ₗ[Z] M and
   d : (Fin m -> Z) ->ₗ[Z] (Fin n -> Z) such that p is surjective and
   LinearMap.range d = LinearMap.ker p (exact stalk model of Z_V -> Z_U -> F -> 0!).
3. Decreasing stratification partition:
   For ANY set X, n : N, and decreasing chain U : Fin (n + 1) -> Set X with
   U 0 = Set.univ, U (Fin.last n) = empty, and U i.succ subseteq U i.castSucc,
   the strata X_i = U i.castSucc \ U i.succ (i : Fin n) are pairwise disjoint
   and satisfy bigcup_{i : Fin n} X_i = Set.univ!

Not formalized: global etale-site reconstruction Z_V -> Z_U -> F -> 0 from
gluing morphisms phi_i : F_i -> k_i^* j_{i,*} F_{<i}.

Conventions: abelian groups and sets live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_405959

theorem main : (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → Module.Finite ℤ A → Module.Finite ℤ C → Module.Finite ℤ B) ∧ (∀ (B : Type) [AddCommGroup B] [Module.Finite ℤ B] (H : Submodule ℤ B), Module.Finite ℤ H ∧ Module.Finite ℤ (B ⧸ H)) ∧ (∀ (M : Type) [AddCommGroup M] [Module.Finite ℤ M], ∃ (n m : ℕ) (p : (Fin n → ℤ) →ₗ[ℤ] M) (d : (Fin m → ℤ) →ₗ[ℤ] (Fin n → ℤ)), Function.Surjective p ∧ LinearMap.range d = LinearMap.ker p) ∧ (∀ (X : Type) (n : ℕ) (U : Fin (n + 1) → Set X), U 0 = Set.univ → U (Fin.last n) = ∅ → (∀ i : Fin n, U i.succ ⊆ U i.castSucc) → (∀ i j : Fin n, i ≠ j → Disjoint (U i.castSucc \ U i.succ) (U j.castSucc \ U j.succ)) ∧ (⋃ i : Fin n, (U i.castSucc \ U i.succ)) = Set.univ) := by sorry

end OMA.S_mo_405959
