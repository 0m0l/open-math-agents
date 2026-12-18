import Mathlib

/-!
# Tensor square of duals over a domain
Source: https://mathoverflow.net/questions/321868
For modules M, N over a commutative ring k, the canonical map
Phi : M^* tensor N^* -> (M tensor N)^* is `TensorProduct.dualDistrib`.
Question 1 asks for the statement (k a domain, M^* tensor N^* torsion-free implies Phi injective);
Question 2 asks when the torsion-freeness hypothesis can be dropped.
The claim below proves both: part one is the stated proposition, part two says that over any
Dedekind domain (in particular any PID) Phi is injective with no hypothesis on k-modules M, N.
-/

open TensorProduct Module

namespace OMA.S_mo_321868

universe u

theorem main :
    (∀ (k : Type u) [CommRing k] [IsDomain k] (M N : Type u) [AddCommGroup M] [Module k M]
      [AddCommGroup N] [Module k N],
      Module.IsTorsionFree k (Dual k M ⊗[k] Dual k N) →
        Function.Injective (TensorProduct.dualDistrib k M N)) ∧
    (∀ (k : Type u) [CommRing k] [IsDomain k] [IsDedekindDomain k] (M N : Type u)
      [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N],
        Function.Injective (TensorProduct.dualDistrib k M N)) := by
  sorry

end OMA.S_mo_321868
