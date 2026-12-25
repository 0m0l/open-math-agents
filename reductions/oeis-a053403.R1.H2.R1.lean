import OMAReductions.R_oeis_a053403_R1

/-!
Split tail 0 < c at c = 20.
-/

namespace OMA.R_oeis_a053403_R1_H2_R1

open OMA.S_oeis_a053403

def H1 : Prop :=
  ∀ c : ℕ, 0<c → c≤20 → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

def H2 : Prop :=
  ∀ c : ℕ, 20<c → ∀ p : ℕ, p.Prime → ∃ K : ℕ, ∀ k ≥ K, ∃ x, InP (x,c*p^k)

theorem main : H1 → H2 → OMA.R_oeis_a053403_R1.H2 := by
  intro h1 h2 c hc
  by_cases hle : c ≤ 20
  · exact h1 c hc hle
  · exact h2 c (by omega)

end OMA.R_oeis_a053403_R1_H2_R1
