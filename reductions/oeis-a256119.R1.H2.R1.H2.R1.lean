import OMAReductions.R_oeis_a256119_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is an odd prime plus a generalized pentagonal number.
The leftover is every n > 470.
-/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (451 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, (-16 : ℤ), by norm_num⟩
private theorem exists_452 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (452 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, (-15 : ℤ), by norm_num⟩
private theorem exists_453 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (453 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, (-17 : ℤ), by norm_num⟩
private theorem exists_454 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (454 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨109, Or.inr ⟨by norm_num, by decide⟩, (-15 : ℤ), by norm_num⟩
private theorem exists_455 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (455 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, (-17 : ℤ), by norm_num⟩
private theorem exists_456 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (456 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, (-11 : ℤ), by norm_num⟩
private theorem exists_457 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (457 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, (-13 : ℤ), by norm_num⟩
private theorem exists_458 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (458 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, (-15 : ℤ), by norm_num⟩
private theorem exists_459 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (459 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, (-17 : ℤ), by norm_num⟩
private theorem exists_460 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (460 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, (-7 : ℤ), by norm_num⟩
private theorem exists_461 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (461 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, (-17 : ℤ), by norm_num⟩
private theorem exists_462 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (462 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨by norm_num, by decide⟩, (-10 : ℤ), by norm_num⟩
private theorem exists_463 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (463 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, (-16 : ℤ), by norm_num⟩
private theorem exists_464 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (464 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, (-14 : ℤ), by norm_num⟩
private theorem exists_465 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (465 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, (-17 : ℤ), by norm_num⟩
private theorem exists_466 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (466 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, (-10 : ℤ), by norm_num⟩
private theorem exists_467 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (467 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨by norm_num, by decide⟩, (-8 : ℤ), by norm_num⟩
private theorem exists_468 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (468 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, (-14 : ℤ), by norm_num⟩
private theorem exists_469 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (469 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_470 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (470 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, (-11 : ℤ), by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 →
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop :=
  ∀ n : ℕ, 470 < n →
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1
