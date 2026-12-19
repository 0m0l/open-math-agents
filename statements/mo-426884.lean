import Mathlib

open PowerSeries

namespace OMA.S_mo_426884

-- At a step n → k, choose an ordered composition of n into k parts:
-- zero parts are allowed in the indexing set and have zero weight.
-- Multiply the coefficients indexed by the parts, and reverse the sign.
-- Stopping at rank n contributes the nth coefficient of f'.
-- Equal weights from distinct decorated chains retain their multiplicities.
noncomputable def chainWeights {R : Type*} [CommRing R]
    (f : PowerSeries R) (n : ℕ) : Multiset R :=
  {coeff n (derivative R f)} +
    ∑ k : Fin n, ∑ p ∈ (Finset.range (k : ℕ)).finsuppAntidiag n,
      (chainWeights f (k : ℕ)).map (fun w =>
        -(∏ i ∈ Finset.range (k : ℕ), coeff (p i) f) * w)
termination_by n
decreasing_by exact k.isLt

-- In the question f is the input exponential generating series
-- x + ∑ a_j x^(j+1)/(j+1)!. If g = f' ∘ f⁻¹, then g ∘ f = f',
-- so g is the inverse refined Eulerian transform. The requested nth
-- exponential coefficient is n! times its ordinary coefficient.
theorem main : ∀ (R : Type) [CommRing R] (f inv : PowerSeries R),
    constantCoeff f = 0 → coeff 1 f = 1 → constantCoeff inv = 0 →
    subst f inv = X →
    ∀ n : ℕ, coeff n (subst inv (derivative R f)) = (chainWeights f n).sum := by
  sorry

end OMA.S_mo_426884
