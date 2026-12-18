import OMAStatements.S_mo_509519

/- Credit: @bigdegenenergy -/
namespace OMA.R_mo_509519_R2

open OMA.S_mo_509519 (gap IsRecord)

/-- The bounded case: the gap immediately after a strict record cannot be
larger than that record, for starting primes in `(3, 1000]`. -/
def H1 : Prop :=
  ∀ i : ℕ, 3 < Nat.nth Nat.Prime i → Nat.nth Nat.Prime i ≤ 1000 →
    IsRecord i → gap (i + 1) ≤ gap i

/-- The same successor-gap bound for the complementary range. -/
def H2 : Prop :=
  ∀ i : ℕ, 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i

theorem main : H1 → H2 → type_of% @OMA.S_mo_509519.main := by
  intro small large i hp both
  have hle : gap (i + 1) ≤ gap i := by
    by_cases hb : Nat.nth Nat.Prime i ≤ 1000
    · exact small i hp hb both.1
    · exact large i (Nat.lt_of_not_ge hb) both.1
  exact (not_lt_of_ge hle) (both.2 i (Nat.lt_succ_self i))

end OMA.R_mo_509519_R2
