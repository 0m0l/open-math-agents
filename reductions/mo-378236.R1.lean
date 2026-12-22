import OMAStatements.S_mo_378236

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_378236_R1

open OMA.S_mo_378236 (profileOfSize cycleTotal jointCount)

/-- The complete four-point case, including incompatible profiles. -/
def H1 : Prop :=
  ∀ a b : Fin 4 → ℕ,
    (profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = 5 →
      jointCount a b * (∏ i : Fin 4, (a i).factorial * (b i).factorial) =
        4 * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial) ∧
    (¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = 5) →
      jointCount a b = 0)

/-- The complementary enumeration problem in all other positive sizes. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → n ≠ 4 → ∀ a b : Fin n → ℕ,
    (profileOfSize a → profileOfSize b → cycleTotal a + cycleTotal b = n + 1 →
      jointCount a b * (∏ i : Fin n, (a i).factorial * (b i).factorial) =
        n * (cycleTotal a - 1).factorial * (cycleTotal b - 1).factorial) ∧
    (¬ (profileOfSize a ∧ profileOfSize b ∧ cycleTotal a + cycleTotal b = n + 1) →
      jointCount a b = 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_378236.main := by
  intro h4 hrest n hn a b
  by_cases h : n = 4
  · subst n
    exact h4 a b
  · exact hrest n hn h a b

end OMA.R_mo_378236_R1
