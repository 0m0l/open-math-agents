import Mathlib

/-!
# A constant appearing in Dwork's work on the Bessel equation
Source: https://mathoverflow.net/questions/489870

The question asks for a precise identity between Dwork's constant γ and
Morita's p-adic Gamma function. The constant is −2p times the limit of the
reciprocal Gamma difference quotients at 1 along 1+p^(k+1).

Expanding the exponential and substituting π^(p−1)=−p gives its normalized
summands in Q_p, independently of the choice of π. The term at index m
in the definition below corresponds to index m+1 in the question.
The Gamma values used in the difference quotient are specified by
Morita's product over positive integers below the argument and prime to p,
with the sign (−1) raised to the argument. The question page supplies
no identity of this kind.
-/

namespace OMA.S_mo_489870

open Filter Finset
open scoped Topology

noncomputable def dworkTerm (p : ℕ) [Fact p.Prime] (m : ℕ) : ℚ_[p] :=
  -(∑ l ∈ range (m + 2), (((m + 1).choose l : ℕ) : ℚ_[p]) *
      ((p : ℚ_[p]) ^ l * (l.factorial : ℚ_[p]) / ((p * l).factorial : ℚ_[p]))) /
    (m + 1 : ℕ)

noncomputable def gammaAtBlock (p : ℕ) [Fact p.Prime] (l : ℕ) : ℚ_[p] :=
  (-1) ^ (1 + p * l) * ∏ j ∈ range l, ∏ r ∈ Ico 1 p, (p * j + r : ℕ)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      Summable (dworkTerm p) ∧
        Tendsto (fun k : ℕ ↦
          ((gammaAtBlock p (p ^ k))⁻¹ - (gammaAtBlock p 0)⁻¹) /
            (p : ℚ_[p]) ^ (k + 1)) atTop
          (𝓝 (-(∑' m, dworkTerm p m) / (p : ℚ_[p]))) := by
  sorry

end OMA.S_mo_489870
