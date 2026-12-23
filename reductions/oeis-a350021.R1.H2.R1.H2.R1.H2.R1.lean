import OMAReductions.R_oeis_a350021_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 550 < n <= 570 is w^4 + x^2 + y^2 + z^2 with x - y a power of 2.
The leftover is every n > 570.
-/

namespace OMA.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1

private theorem exists_551 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 551 :=
  ⟨1, 17, 15, 6, 1, by norm_num, by norm_num⟩
private theorem exists_552 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 552 :=
  ⟨0, 16, 14, 10, 1, by norm_num, by norm_num⟩
private theorem exists_553 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 553 :=
  ⟨0, 20, 12, 3, 3, by norm_num, by norm_num⟩
private theorem exists_554 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 554 :=
  ⟨0, 4, 3, 23, 0, by norm_num, by norm_num⟩
private theorem exists_555 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 555 :=
  ⟨0, 5, 1, 23, 2, by norm_num, by norm_num⟩
private theorem exists_556 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 556 :=
  ⟨0, 18, 14, 6, 2, by norm_num, by norm_num⟩
private theorem exists_557 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 557 :=
  ⟨1, 18, 14, 6, 2, by norm_num, by norm_num⟩
private theorem exists_558 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 558 :=
  ⟨0, 7, 5, 22, 1, by norm_num, by norm_num⟩
private theorem exists_559 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 559 :=
  ⟨1, 7, 5, 22, 1, by norm_num, by norm_num⟩
private theorem exists_560 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 560 :=
  ⟨0, 12, 4, 20, 3, by norm_num, by norm_num⟩
private theorem exists_561 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 561 :=
  ⟨0, 14, 13, 14, 0, by norm_num, by norm_num⟩
private theorem exists_562 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 562 :=
  ⟨0, 16, 15, 9, 0, by norm_num, by norm_num⟩
private theorem exists_563 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 563 :=
  ⟨0, 5, 3, 23, 1, by norm_num, by norm_num⟩
private theorem exists_564 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 564 :=
  ⟨0, 10, 8, 20, 1, by norm_num, by norm_num⟩
private theorem exists_565 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 565 :=
  ⟨0, 15, 14, 12, 0, by norm_num, by norm_num⟩
private theorem exists_566 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 566 :=
  ⟨0, 9, 1, 22, 3, by norm_num, by norm_num⟩
private theorem exists_567 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 567 :=
  ⟨1, 9, 1, 22, 3, by norm_num, by norm_num⟩
private theorem exists_568 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 568 :=
  ⟨0, 12, 10, 18, 1, by norm_num, by norm_num⟩
private theorem exists_569 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 569 :=
  ⟨0, 7, 6, 22, 0, by norm_num, by norm_num⟩
private theorem exists_570 :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = 570 :=
  ⟨0, 5, 4, 23, 0, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 550 < n) (hN : n ≤ 570) :
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n := by
  have h0 : 551 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570

def H1 : Prop :=
  ∀ n : ℕ, 550 < n → n ≤ 570 →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 570 < n →
    ∃ w x y z k : ℕ, x = y + 2 ^ k ∧ w ^ 4 + x ^ 2 + y ^ 2 + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a350021_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 570
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a350021_R1_H2_R1_H2_R1_H2_R1
