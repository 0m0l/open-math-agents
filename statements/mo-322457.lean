import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot

/-!
# Separable extensions & topology vs inseparable extensions

Source: https://mathoverflow.net/questions/322457

The answer explains why separable extensions behave rigidly (like topological invariants) while
inseparable extensions do not: over the square-zero thickening `R = DualNumber K = K[ε]/(ε²)`,
1. For any separable polynomial `P ∈ K[X]`, every `R`-algebra endomorphism of `R[X]/(P)` that
   reduces to the identity modulo `ε` is the identity.
2. In contrast, over a field `K` of prime characteristic `p` and any `a ∈ K`, the inseparable
   quotient `R[Y]/(Y^p - a)` admits a non-identity `R`-algebra automorphism (`Y ↦ Y + ε`) that
   reduces to the identity modulo `ε`.
-/

open Polynomial

namespace OMA.S_mo_322457

/-- Reduction modulo `ε` from `R[X]/(P)` (with `R = DualNumber K`) to `K[X]/(P)`. -/
noncomputable def reduceModEps {K : Type} [Field K] (P : K[X]) :
    AdjoinRoot (P.map (algebraMap K (DualNumber K))) →+* AdjoinRoot P :=
  AdjoinRoot.lift
    ((AdjoinRoot.of P).comp (TrivSqZeroExt.fstHom K K K).toRingHom)
    (AdjoinRoot.root P)
    (by
      rw [eval₂_map]
      have hcomp : ((AdjoinRoot.of P).comp (TrivSqZeroExt.fstHom K K K).toRingHom).comp
          (algebraMap K (DualNumber K)) = AdjoinRoot.of P := by
        ext x
        simp
      rw [hcomp]
      exact AdjoinRoot.eval₂_root P)

/-- Over `R = DualNumber K`, separable quotients `R[X]/(P)` have no nontrivial `R`-algebra
endomorphisms lifting the identity modulo `ε`, whereas in prime characteristic `p` every
inseparable quotient `R[Y]/(Y^p - a)` admits a non-identity `R`-algebra automorphism lifting
the identity modulo `ε`. -/
theorem main :
    (∀ (K : Type) [Field K] (P : K[X]), P.Separable →
      ∀ φ : AdjoinRoot (P.map (algebraMap K (DualNumber K))) →ₐ[DualNumber K]
            AdjoinRoot (P.map (algebraMap K (DualNumber K))),
        (∀ z, reduceModEps P (φ z) = reduceModEps P z) →
        φ = AlgHom.id (DualNumber K) _) ∧
    (∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a : K),
      let Q : K[X] := X ^ p - C a
      ∃ ψ : AdjoinRoot (Q.map (algebraMap K (DualNumber K))) ≃ₐ[DualNumber K]
            AdjoinRoot (Q.map (algebraMap K (DualNumber K))),
        (∀ z, reduceModEps Q (ψ z) = reduceModEps Q z) ∧
        ψ ≠ AlgEquiv.refl) := by
  sorry

end OMA.S_mo_322457
