import OMAStatements.S_mo_496222

namespace OMA.R_mo_496222_R1

open OMA.S_mo_496222

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ m q : ℕ, 1 ≤ m → 5 ≤ q → padicValNat 2 (franel (2 ^ q - 1) (2 ^ m + 1)) = 3 * q + m - 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ p m q : ℕ, p.Prime → 2 < p → 1 ≤ m → 1 ≤ q → padicValNat p (franel (p ^ q - 1) (p ^ m + 1)) = m + q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_496222.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_496222_R1
