import OMAReductions.R_mo_258197_R2

/-!
Split tail 1000 < n at n = 2000.
-/

namespace OMA.R_mo_258197_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

theorem main : H1 → H2 → OMA.R_mo_258197_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_258197_R2_H2_R1
