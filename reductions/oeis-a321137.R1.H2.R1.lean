import OMAReductions.R_oeis_a321137_R1

-- Reduction oeis-a321137.R1.H2.R1 of step oeis-a321137.R1.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a321137_R1_H2_R1

open OMA.S_oeis_a321137

/-- Control the exponent of 11 on smooth numbers of fixed persistence. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 11 ≤ B

/-- Control the exponent of 13 on smooth numbers of fixed persistence. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 13 ≤ B

/-- The only primes strictly between 7 and 13 are 11 and 13, so the two
individual exponent bounds give a common bound for the original assertion. -/
theorem main : H1 → H2 → OMA.R_oeis_a321137_R1.H2 := by
  intro h11 h13 k hk
  obtain ⟨B11, hB11⟩ := h11 k hk
  obtain ⟨B13, hB13⟩ := h13 k hk
  refine ⟨max B11 B13, ?_⟩
  intro m hm hper msmooth p hp hp7 hp13
  have hp_cases : p = 11 ∨ p = 13 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases hp_cases with rfl | rfl
  · exact (hB11 m hm hper msmooth).trans (Nat.le_max_left _ _)
  · exact (hB13 m hm hper msmooth).trans (Nat.le_max_right _ _)

end OMA.R_oeis_a321137_R1_H2_R1
