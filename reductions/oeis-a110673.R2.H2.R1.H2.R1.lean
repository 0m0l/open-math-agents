import OMAReductions.R_oeis_a110673_R2_H2_R1
import Mathlib

/-
For every m with 40 < m <= 55, 4*m+2 is a difference of two primes.
The implication is therefore immediate on this range.
The leftover is every m > 55.
-/

namespace OMA.R_oeis_a110673_R2_H2_R1_H2_R1

private theorem at_41
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 41 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 41 + 2 := by
  exfalso
  apply h
  exact ⟨173, 7, by norm_num, by norm_num, by norm_num⟩
private theorem at_42
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 42 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 42 + 2 := by
  exfalso
  apply h
  exact ⟨173, 3, by norm_num, by norm_num, by norm_num⟩
private theorem at_43
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 43 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 43 + 2 := by
  exfalso
  apply h
  exact ⟨179, 5, by norm_num, by norm_num, by norm_num⟩
private theorem at_44
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 44 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 44 + 2 := by
  exfalso
  apply h
  exact ⟨181, 3, by norm_num, by norm_num, by norm_num⟩
private theorem at_45
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 45 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 45 + 2 := by
  exfalso
  apply h
  exact ⟨193, 11, by norm_num, by norm_num, by norm_num⟩
private theorem at_46
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 46 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 46 + 2 := by
  exfalso
  apply h
  exact ⟨191, 5, by norm_num, by norm_num, by norm_num⟩
private theorem at_47
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 47 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 47 + 2 := by
  exfalso
  apply h
  exact ⟨193, 3, by norm_num, by norm_num, by norm_num⟩
private theorem at_48
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 48 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 48 + 2 := by
  exfalso
  apply h
  exact ⟨197, 3, by norm_num, by norm_num, by norm_num⟩
private theorem at_49
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 49 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 49 + 2 := by
  exfalso
  apply h
  exact ⟨211, 13, by norm_num, by norm_num, by norm_num⟩
private theorem at_50
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 50 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 50 + 2 := by
  exfalso
  apply h
  exact ⟨233, 31, by norm_num, by norm_num, by norm_num⟩
private theorem at_51
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 51 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 51 + 2 := by
  exfalso
  apply h
  exact ⟨211, 5, by norm_num, by norm_num, by norm_num⟩
private theorem at_52
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 52 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 52 + 2 := by
  exfalso
  apply h
  exact ⟨223, 13, by norm_num, by norm_num, by norm_num⟩
private theorem at_53
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 53 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 53 + 2 := by
  exfalso
  apply h
  exact ⟨227, 13, by norm_num, by norm_num, by norm_num⟩
private theorem at_54
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 54 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 54 + 2 := by
  exfalso
  apply h
  exact ⟨223, 5, by norm_num, by norm_num, by norm_num⟩
private theorem at_55
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 55 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 55 + 2 := by
  exfalso
  apply h
  exact ⟨227, 5, by norm_num, by norm_num, by norm_num⟩

private theorem band (m : ℕ) (hgt : 40 < m) (hle : m ≤ 55)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2 := by
  have h0 : 41 ≤ m := Nat.succ_le_of_lt hgt
  interval_cases m
  · exact at_41 h
  · exact at_42 h
  · exact at_43 h
  · exact at_44 h
  · exact at_45 h
  · exact at_46 h
  · exact at_47 h
  · exact at_48 h
  · exact at_49 h
  · exact at_50 h
  · exact at_51 h
  · exact at_52 h
  · exact at_53 h
  · exact at_54 h
  · exact at_55 h

def H1 : Prop :=
  ∀ m : ℕ, 40 < m → m ≤ 55 →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 55 < m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

theorem H1_holds : H1 := by
  intro m hgt hle h
  exact band m hgt hle h

theorem main : H1 → H2 → OMA.R_oeis_a110673_R2_H2_R1.H2 := by
  intro h1 h2 m hgt h
  by_cases hle : m ≤ 55
  · exact h1 m hgt hle h
  · exact h2 m (Nat.lt_of_not_ge hle) h

end OMA.R_oeis_a110673_R2_H2_R1_H2_R1
