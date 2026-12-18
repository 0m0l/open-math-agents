import OMAReductions.R_oeis_a179892_R1_H2_R1
import Mathlib

open OMA.S_oeis_a179892

/-
Every odd n with 450 < n <= 470 is a sum of three distinct twin-prime members.
The leftover is every odd n > 470.
-/

namespace OMA.R_oeis_a179892_R1_H2_R1_H2_R1

private theorem exists_451 (_h19 : 19 ≤ 451) (_hodd : Odd 451) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 451 := by
  refine ⟨3, 17, 431, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩,
    by decide, by decide, by decide⟩
private theorem exists_452 (_h19 : 19 ≤ 452) (hodd : Odd 452) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 452 :=
  absurd hodd (by decide)
private theorem exists_453 (_h19 : 19 ≤ 453) (_hodd : Odd 453) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 453 := by
  refine ⟨3, 17, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_454 (_h19 : 19 ≤ 454) (hodd : Odd 454) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 454 :=
  absurd hodd (by decide)
private theorem exists_455 (_h19 : 19 ≤ 455) (_hodd : Odd 455) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 455 := by
  refine ⟨3, 19, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_456 (_h19 : 19 ≤ 456) (hodd : Odd 456) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 456 :=
  absurd hodd (by decide)
private theorem exists_457 (_h19 : 19 ≤ 457) (_hodd : Odd 457) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 457 := by
  refine ⟨3, 107, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩,
    by decide, by decide, by decide⟩
private theorem exists_458 (_h19 : 19 ≤ 458) (hodd : Odd 458) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 458 :=
  absurd hodd (by decide)
private theorem exists_459 (_h19 : 19 ≤ 459) (_hodd : Odd 459) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 459 := by
  refine ⟨3, 107, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_460 (_h19 : 19 ≤ 460) (hodd : Odd 460) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 460 :=
  absurd hodd (by decide)
private theorem exists_461 (_h19 : 19 ≤ 461) (_hodd : Odd 461) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 461 := by
  refine ⟨3, 109, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_462 (_h19 : 19 ≤ 462) (hodd : Odd 462) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 462 :=
  absurd hodd (by decide)
private theorem exists_463 (_h19 : 19 ≤ 463) (_hodd : Odd 463) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 463 := by
  refine ⟨3, 29, 431, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩,
    by decide, by decide, by decide⟩
private theorem exists_464 (_h19 : 19 ≤ 464) (hodd : Odd 464) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 464 :=
  absurd hodd (by decide)
private theorem exists_465 (_h19 : 19 ≤ 465) (_hodd : Odd 465) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 465 := by
  refine ⟨3, 29, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_466 (_h19 : 19 ≤ 466) (hodd : Odd 466) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 466 :=
  absurd hodd (by decide)
private theorem exists_467 (_h19 : 19 ≤ 467) (_hodd : Odd 467) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 467 := by
  refine ⟨3, 31, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by decide, by norm_num⟩⟩,
    by decide, by decide, by decide⟩
private theorem exists_468 (_h19 : 19 ≤ 468) (hodd : Odd 468) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 468 :=
  absurd hodd (by decide)
private theorem exists_469 (_h19 : 19 ≤ 469) (_hodd : Odd 469) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 469 := by
  refine ⟨3, 5, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩,
    by decide, by decide, by decide⟩
private theorem exists_470 (_h19 : 19 ≤ 470) (hodd : Odd 470) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 470 :=
  absurd hodd (by decide)

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470)
    (h19 : 19 ≤ n) (hodd : Odd n) :
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = n := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451 h19 hodd
  · exact exists_452 h19 hodd
  · exact exists_453 h19 hodd
  · exact exists_454 h19 hodd
  · exact exists_455 h19 hodd
  · exact exists_456 h19 hodd
  · exact exists_457 h19 hodd
  · exact exists_458 h19 hodd
  · exact exists_459 h19 hodd
  · exact exists_460 h19 hodd
  · exact exists_461 h19 hodd
  · exact exists_462 h19 hodd
  · exact exists_463 h19 hodd
  · exact exists_464 h19 hodd
  · exact exists_465 h19 hodd
  · exact exists_466 h19 hodd
  · exact exists_467 h19 hodd
  · exact exists_468 h19 hodd
  · exact exists_469 h19 hodd
  · exact exists_470 h19 hodd

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 19 ≤ n → Odd n →
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 19 ≤ n → Odd n →
    ∃ p q r : ℕ, IsTwinPrimeMember p ∧ IsTwinPrimeMember q ∧ IsTwinPrimeMember r ∧
      p < q ∧ q < r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN h19 hodd
  exact exists_of_range n hn hN h19 hodd

theorem main : H1 → H2 → OMA.R_oeis_a179892_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h19 hodd
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle h19 hodd
  · exact h2 n (Nat.lt_of_not_ge hle) h19 hodd

end OMA.R_oeis_a179892_R1_H2_R1_H2_R1
