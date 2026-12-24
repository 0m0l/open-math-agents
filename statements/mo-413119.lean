import Mathlib

/-!
# Formally étale maps via cotangent complex vanishing and functor-of-points lifting

Source: https://mathoverflow.net/q/413119 (question body and comments).

In the question body, the author recalls that a morphism of animated `k`-algebras `f : S → R` is
formally étale when it is formally smooth with vanishing relative cotangent complex `L_{R/S} = 0`,
and asks whether this is equivalent to the natural transformation of functors of points
`T : Maps(R, -) → Maps(S, -)` being formally étale in Lurie's sense, i.e., for every small
extension `π : B̃ → B`, the canonical map `Maps(R, B̃) → Maps(R, B) ×_{Maps(S, B)} Maps(S, B̃)` is an
equivalence.

We formalize the full discrete (classical commutative `k`-algebra) version of this equivalence:
given a morphism of commutative `k`-algebras `f : S →ₐ[k] R` (presented via `[Algebra k S]`,
`[Algebra k R]`, `[Algebra S R]`, `[IsScalarTower k S R]`, so `f = IsScalarTower.toAlgHom k S R`),
the following four conditions are pairwise equivalent:
1. `Algebra.FormallyEtale S R`.
2. `Algebra.FormallySmooth S R ∧ Subsingleton Ω[R⁄S] ∧ Subsingleton (Algebra.H1Cotangent S R)`
   (formal smoothness together with vanishing of both `H⁰(L_{R/S}) = Ω[R⁄S]` and `H¹(L_{R/S})`).
3. Functor-of-points pullback against square-zero extensions: for all commutative `k`-algebras
   `B̃, B` (in the same universe `u`) and every surjective `k`-algebra homomorphism `π : B̃ →ₐ[k] B`
   with `(RingHom.ker π.toRingHom) ^ 2 = ⊥`, the canonical map
   `(R →ₐ[k] B̃) → { p : (R →ₐ[k] B) × (S →ₐ[k] B̃) // p.1.comp f = π.comp p.2 }`,
   `g ↦ ⟨(π.comp g, g.comp f), rfl⟩`, is bijective.
4. Functor-of-points pullback against all nilpotent extensions: the same canonical map is
   bijective for every surjective `k`-algebra homomorphism `π : B̃ →ₐ[k] B` with
   `IsNilpotent (RingHom.ker π.toRingHom)`.

We also prove that the condition is non-trivial: for every nontrivial commutative ring `k`, the
structure map `k → DualNumber k` (`k → k[ε]/(ε²)`) fails the square-zero functor-of-points
pullback condition (and hence is not formally étale).

We do not formalize derived/animated `k`-algebras, simplicial rings, `∞`-categories, or higher
homotopy groups `Hⁿ(L_{R/S})` for `n ≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_413119

universe u

theorem main : ∀ (k S R : Type u) [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R], let f := IsScalarTower.toAlgHom k S R; let squareZeroPullback : Prop := ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B] (π : Btilde →ₐ[k] B), Function.Surjective π → (RingHom.ker π.toRingHom) ^ 2 = ⊥ → Function.Bijective (fun g : R →ₐ[k] Btilde => (⟨(π.comp g, g.comp f), rfl⟩ : { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) // p.1.comp f = π.comp p.2 })); let nilpotentPullback : Prop := ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B] (π : Btilde →ₐ[k] B), Function.Surjective π → IsNilpotent (RingHom.ker π.toRingHom) → Function.Bijective (fun g : R →ₐ[k] Btilde => (⟨(π.comp g, g.comp f), rfl⟩ : { p : (R →ₐ[k] B) × (S →ₐ[k] Btilde) // p.1.comp f = π.comp p.2 })); (Algebra.FormallyEtale S R ↔ (Algebra.FormallySmooth S R ∧ Subsingleton Ω[R⁄S] ∧ Subsingleton (Algebra.H1Cotangent S R))) ∧ (Algebra.FormallyEtale S R ↔ squareZeroPullback) ∧ (Algebra.FormallyEtale S R ↔ nilpotentPullback) ∧ (Nontrivial k → ¬ ∀ (Btilde B : Type u) [CommRing Btilde] [CommRing B] [Algebra k Btilde] [Algebra k B] (π : Btilde →ₐ[k] B), Function.Surjective π → (RingHom.ker π.toRingHom) ^ 2 = ⊥ → Function.Bijective (fun g : DualNumber k →ₐ[k] Btilde => (⟨(π.comp g, g.comp (Algebra.ofId k (DualNumber k))), rfl⟩ : { p : (DualNumber k →ₐ[k] B) × (k →ₐ[k] Btilde) // p.1.comp (Algebra.ofId k (DualNumber k)) = π.comp p.2 }))) := by sorry

end OMA.S_mo_413119
