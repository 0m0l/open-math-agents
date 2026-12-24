import Mathlib

/-!
Source: https://mathoverflow.net/questions/436835
Credit: @Kay0k1

Constant commutative vertex algebra of dual numbers: the regular module projects to its residue module without a module section. Modules are encoded by the action of epsilon, (a,b) mapped to (0,a) on the regular module and zero on the residue field. This obstructs general semisimplicity, not a classification of tensor structures.
-/

namespace OMA.S_mo_436835

theorem main :
  ∀ (K : Type) [Field K],
    let N := fun p : K × K => ((0 : K),p.1)
    Function.Surjective (Prod.fst : K × K → K) ∧
    (∀ p, N (N p) = 0) ∧
    ¬ ∃ s : K →ₗ[K] (K × K), (∀ x, (s x).1 = x) ∧ ∀ x, N (s x) = s 0 := by
  sorry

end OMA.S_mo_436835
