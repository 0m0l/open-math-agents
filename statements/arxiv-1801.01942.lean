import Mathlib

/-!
# Exactness of the lens-space norm complex in interior degrees

Yuri Berest, Ajay C. Ramadoss and Wai-kit Yeung, *Vanishing theorems for
representation homology and the derived cotangent complex*, the interior
acyclicity assertion for complex (5.9) in the proof of Lemma 5.5.
https://arxiv.org/abs/1801.01942

Write X for the action of the cyclic generator and N for the sum of its
first p powers. The two range-kernel equalities give exactness at every
interior term, since each exponent of a difference map is coprime to p.
-/

namespace OMA.S_arxiv_1801_01942

open scoped BigOperators

def cyclicNorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : ℕ) (X : Module.End ℂ V) : Module.End ℂ V :=
  ∑ r ∈ Finset.range p, X ^ r

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : ℕ) (X : Module.End ℂ V) (l : ℕ), 1 < p → X ^ p = 1 → l.Coprime p →
    (cyclicNorm p X).range = LinearMap.ker (X ^ l - 1) ∧
    LinearMap.range (X ^ l - 1) = (cyclicNorm p X).ker := by
  sorry

end OMA.S_arxiv_1801_01942
