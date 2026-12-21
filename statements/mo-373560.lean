import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
MO 373560. For general schemes the displayed formula need not even be
defined on perfect complexes. Take X = Spec k[ε]/(ε²), with ε of weight
one. Its fixed subscheme is ε=0. Under the closed immersion the unit
pushes forward to the residue field k. The ring is local, so a finite
projective resolution would be finite free. Forgetting equivariance and
restricting scalars to k, a free module of rank r has coordinates
(k^r,k^r) in the basis 1, ε.

We rule out even an exact k-linear resolution of this shape. The
augmentation is surjective; at the first stage its kernel is the image
of the next differential, and so on. Every kernel has odd dimension, so
no stage can be the injective left endpoint. Thus the usual pushforward
does not preserve perfect complexes before the proposed localization.
-/

namespace OMA.S_mo_373560

abbrev FreeTerm (k : Type) (r : ℕ) := (Fin r → k) × (Fin r → k)

theorem main : ∀ (k : Type) [Field k] (r : ℕ → ℕ)
    (a : FreeTerm k (r 0) →ₗ[k] k)
    (d : ∀ n, FreeTerm k (r (n+1)) →ₗ[k] FreeTerm k (r n)),
    Function.Surjective a →
    LinearMap.range (d 0) = LinearMap.ker a →
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) →
    ¬ Function.Injective a ∧ ∀ n, ¬ Function.Injective (d n) := by
  sorry

end OMA.S_mo_373560
