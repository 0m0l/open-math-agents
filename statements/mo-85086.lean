import Mathlib

/-!
# Kahler differentials satisfy etale base change yet fail general quasi-coherent base change

Source: https://mathoverflow.net/questions/85086
Claim location: Comment [2] (score 2) on the question (and comment [0] on flat maps preserving kernels).

The question asks why quasi-coherent sheaves on a stack (specified by an R-module M_R for each
Spec R -> X with compatibility isomorphisms M_R ⊗_R R' ~= M_{R'} for every ring map R -> R')
form an abelian category. Comment [1] asks whether it suffices to impose compatibility for
etale maps R -> R'; comment [2] refutes that by taking M_R = Omega^1_{R/Z}, which satisfies
R' ⊗_R Omega^1_{R/Z} ~= Omega^1_{R'/Z} for every etale R -> R' (and is compatible with
composition), yet does not come from a quasi-coherent sheaf because base change fails for
non-etale ring homomorphisms. Comment [0] notes that flat ring maps preserve kernels.

Conventions mapped to Mathlib:
- `Ω[R⁄ℤ]` is `KaehlerDifferential ℤ R`.
- `KaehlerDifferential.mapBaseChange ℤ R S : S ⊗[R] Ω[R⁄ℤ] →ₗ[S] Ω[S⁄ℤ]` is the canonical
  base-change morphism induced by any ring homomorphism `R → S` (`[Algebra R S]`).
- `Algebra.FormallyEtale R S` (implied by `Algebra.Etale R S`) captures formally etale
  ring maps, and `Module.Flat R S` captures flat ring maps.
- `TensorProduct.AlgebraTensorModule` / `LinearMap.lTensor` captures base change of kernels.

What is formalized:
1. For every ring homomorphism `R → S` that is formally etale (`Algebra.FormallyEtale R S`,
   and in particular every etale map `Algebra.Etale R S`), the canonical map
   `KaehlerDifferential.mapBaseChange ℤ R S : S ⊗[R] Ω[R⁄ℤ] →ₗ[S] Ω[S⁄ℤ]` is bijective
   (hence gives a canonical `S`-linear isomorphism `S ⊗[R] Ω[R⁄ℤ] ≃ₗ[S] Ω[S⁄ℤ]`).
2. `mapBaseChange` fails to be an isomorphism for non-etale maps:
   - For the polynomial inclusion `ℤ → Polynomial ℤ`, `Polynomial ℤ ⊗[ℤ] Ω[ℤ⁄ℤ]` is trivial
     while `Ω[Polynomial ℤ⁄ℤ]` is nontrivial (isomorphic to `Polynomial ℤ`), so
     `mapBaseChange ℤ ℤ (Polynomial ℤ)` is not surjective (and no linear equiv exists).
   - For the augmentation `eval_0 : Polynomial ℤ → ℤ`, `ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ]`
     is nontrivial (isomorphic to `ℤ`) while `Ω[ℤ⁄ℤ]` is trivial, so the induced base-change
     map is not injective (and no linear equiv exists).
3. In fact, `R ↦ Ω[R⁄ℤ]` satisfies functoriality for `ℤ → R → S → T` via `mapBaseChange`
   (compatibility of the canonical isomorphisms along compositions of etale maps).
4. Flatness remark (comment [0]): for any flat `R`-algebra `S` (`Module.Flat R S`) and any
   `R`-linear map `f : M →ₗ[R] N`, the base-changed map `LinearMap.lTensor S f` preserves
   exactness / kernels: `LinearMap.ker (f.lTensor S) = LinearMap.range (f.ker.subtype.lTensor S)`.

Not formalized: constructing the moduli stack `M_{FG}` of formal groups, formal schemes, or
the equivalence between quasi-coherent sheaves on a Deligne-Mumford stack and modules on the
etale site.

Credit: @yhay81
-/

namespace OMA.S_mo_85086

open scoped KaehlerDifferential TensorProduct

/-- Augmentation `ℤ[X] → ℤ` evaluating at `0`, making `ℤ` a `ℤ[X]`-algebra. -/
noncomputable def evalZeroAlg : Algebra (Polynomial ℤ) ℤ := (Polynomial.evalRingHom 0).toAlgebra

theorem main : (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FormallyEtale R S], Function.Bijective (KaehlerDifferential.mapBaseChange ℤ R S) ∧ Nonempty (S ⊗[R] Ω[R⁄ℤ] ≃ₗ[S] Ω[S⁄ℤ])) ∧ (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S], Function.Bijective (KaehlerDifferential.mapBaseChange ℤ R S)) ∧ (Subsingleton (Polynomial ℤ ⊗[ℤ] Ω[ℤ⁄ℤ]) ∧ Nontrivial Ω[Polynomial ℤ⁄ℤ] ∧ ¬ Function.Surjective (KaehlerDifferential.mapBaseChange ℤ ℤ (Polynomial ℤ)) ∧ ¬ Nonempty (Polynomial ℤ ⊗[ℤ] Ω[ℤ⁄ℤ] ≃ₗ[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ])) ∧ (letI : Algebra (Polynomial ℤ) ℤ := evalZeroAlg; Nontrivial (ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ]) ∧ Subsingleton Ω[ℤ⁄ℤ] ∧ ¬ Function.Injective (KaehlerDifferential.mapBaseChange ℤ (Polynomial ℤ) ℤ) ∧ ¬ Nonempty (ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ] ≃ₗ[ℤ] Ω[ℤ⁄ℤ])) ∧ (∀ (R S T : Type) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (t : T) (s : S) (ω : Ω[R⁄ℤ]), KaehlerDifferential.mapBaseChange ℤ S T (t ⊗ₜ KaehlerDifferential.mapBaseChange ℤ R S (s ⊗ₜ ω)) = KaehlerDifferential.mapBaseChange ℤ R T ((t * algebraMap S T s) ⊗ₜ ω)) ∧ (∀ (R S M N : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N), LinearMap.ker (LinearMap.lTensor S f) = LinearMap.range (LinearMap.lTensor S (LinearMap.ker f).subtype)) := by sorry

end OMA.S_mo_85086
