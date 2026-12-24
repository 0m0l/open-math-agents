import OMAReductions.R_Erdos647_erdos_647_R1

/-! An explicit cutoff with a growing exponent. For a positive
predecessor m, the divisor bound has constant one as soon as
m ≥ 2^(2^(r+4)). Below that threshold the same bound holds with
the threshold in place of m. A shift is screened if any exponent
makes its required divisor count too large. The sixth-power cutoff
from the parent is retained, including at small centers. -/
namespace OMA.R_Erdos647_erdos_647_R1_H2_R5
open ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ m r : ℕ, 0 < m → (σ 0 m)^r ≤ max m (2^(2^(r+4)))

def H2 : Prop :=
  ∃ n : ℕ, 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
    (k+3)^6 ≤ 139^6*(n-k) →
    (∀ r : ℕ, (k+3)^r ≤ max (n-k) (2^(2^(r+4)))) →
    σ 0 (n-k) ≤ k+2

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_R1.H2 := by
  rintro bound ⟨n,hn,h⟩
  refine ⟨n,hn,?_⟩
  intro k kp le cut
  by_cases eq : k=n
  · simp [eq]
  by_contra! bad
  apply bad.not_ge
  apply h k kp (by omega) cut
  intro r
  exact (Nat.pow_le_pow_left (by omega : k+3 ≤ σ 0 (n-k)) r).trans (bound _ r (by omega))
end OMA.R_Erdos647_erdos_647_R1_H2_R5
