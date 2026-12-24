import OMAReductions.R_mo_372572_R2

namespace OMA.R_mo_372572_R2_H2_R1

open OMA.S_mo_372572 (f1 f2)

/-- Even `n > 1000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n → f2 n ≤ f1 n

/-- Odd `n > 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → Odd n → f2 n ≤ f1 n

theorem main : H1 → H2 → OMA.R_mo_372572_R2.H2 := by
  intro h1 h2 n hgt
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hgt he
  · exact h2 n hgt ho

end OMA.R_mo_372572_R2_H2_R1
