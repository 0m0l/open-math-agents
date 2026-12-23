import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic

/-!
Decompose exclusion of odd-order nonabelian simple groups of order at least 26000 with at least
three distinct prime divisors into three bounded intervals covering `[26000, 60000)` and the
remaining tail at least 60000.
-/

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[26000, 38000)`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    26000 ≤ Nat.card S → Nat.card S < 38000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[38000, 50000)`. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    38000 ≤ Nat.card S → Nat.card S < 50000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order in `[50000, 60000)`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    50000 ≤ Nat.card S → Nat.card S < 60000 →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

/-- No odd-order nonabelian simple group with three or more prime divisors has order at least 60000. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], ¬ IsMulCommutative S →
    Odd (Nat.card S) → ((Nat.card S).minFac) ^ 3 ∣ Nat.card S →
    60000 ≤ Nat.card S →
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p < q ∧ q < r ∧ p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 S _ _ _ hnc hodd hcube hge26000 hex3
  by_cases hlt38000 : Nat.card S < 38000
  · exact h1 S hnc hodd hcube hge26000 hlt38000 hex3
  · have hge38000 : 38000 ≤ Nat.card S := Nat.le_of_not_lt hlt38000
    by_cases hlt50000 : Nat.card S < 50000
    · exact h2 S hnc hodd hcube hge38000 hlt50000 hex3
    · have hge50000 : 50000 ≤ Nat.card S := Nat.le_of_not_lt hlt50000
      by_cases hlt60000 : Nat.card S < 60000
      · exact h3 S hnc hodd hcube hge50000 hlt60000 hex3
      · exact h4 S hnc hodd hcube (Nat.le_of_not_lt hlt60000) hex3

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
