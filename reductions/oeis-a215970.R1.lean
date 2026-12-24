import OMAStatements.S_oeis_a215970

/-!
# A215970 from its Bateman–Horn product and asymptotic

At an odd prime the polynomial has 65536 roots when the prime is
one modulo 131072, and no roots otherwise. At two the factor is one.
The initial division by 65536 accounts for the degree of the polynomial.
-/

namespace OMA.R_oeis_a215970_R1

open OMA.S_oeis_a215970 Filter Topology

/-- The degree-normalized product has a limit within the stated decimal tolerance. -/
def H1 : Prop :=
  ∃ c : ℝ, |c - 0.000170833| ≤ 1 / 10 ^ 9 ∧
    Tendsto (fun N : ℕ => (∏ p ∈ Nat.primesBelow N,
      if p = 2 then 1 else
        (1 - (if 131072 ∣ p - 1 then 65536 else 0 : ℝ) / p) / (1 - 1 / p)) / 65536)
      atTop (𝓝 c)

/-- The singleton Bateman–Horn prediction sampled at the decimal cutoffs. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun N : ℕ => (∏ p ∈ Nat.primesBelow N,
      if p = 2 then 1 else
        (1 - (if 131072 ∣ p - 1 then 65536 else 0 : ℝ) / p) / (1 - 1 / p)) / 65536)
      atTop (𝓝 c) →
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * Li ((10 : ℝ) ^ n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215970.main := by
  rintro ⟨c, hc, hlimit⟩ hasymptotic
  refine ⟨c, hc, hasymptotic c ?_ hlimit⟩
  have lower := (abs_le.mp hc).1
  norm_num at lower
  linarith

end OMA.R_oeis_a215970_R1
