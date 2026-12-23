import OMAReductions.R_oeis_a293142_R1

namespace OMA.R_oeis_a293142_R1_H3_R1

open OMA.S_oeis_a293142

/-- The listed value is itself a nonrepunit base-5 circular prime. -/
def H1 : Prop := 3121 ∈ S 5

/-- Every nonrepunit base-5 circular prime has fewer than twelve base-5 digits. -/
def H2 : Prop := ∀ p : ℕ, p ∈ S 5 → p < 5 ^ 12

/-- Among the finitely many candidates below the twelve-digit bound, none exceeds 3121. -/
def H3 : Prop := ∀ p : ℕ, p ∈ S 5 → p < 5 ^ 12 → p ≤ 3121

theorem main : H1 → H2 → H3 → OMA.R_oeis_a293142_R1.H3 := by
  intro hmem hbound hfinite
  refine ⟨hmem, ?_⟩
  intro p hp
  exact hfinite p hp (hbound p hp)

end OMA.R_oeis_a293142_R1_H3_R1
