import OMAReductions.R_oeis_a072296_R1_H2_R1_H1_R1
import Mathlib

/-
Every n with 30 < n <= 45 that has 6*n+1 prime and 2*(6*n+1)-3 composite
has a symmetric prime pair in the same residue class.
The leftover is every n > 45.
-/

namespace OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1

private theorem at_31
    (hp : (6 * 31 + 1).Prime) (hq : ¬ (2 * (6 * 31 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 31 ∧ (6 * (31 - d) + 1).Prime ∧ (6 * (31 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_32
    (hp : (6 * 32 + 1).Prime) (hq : ¬ (2 * (6 * 32 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 32 ∧ (6 * (32 - d) + 1).Prime ∧ (6 * (32 + d) + 1).Prime :=
  absurd hq (by norm_num)
private theorem at_33
    (hp : (6 * 33 + 1).Prime) (hq : ¬ (2 * (6 * 33 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 33 ∧ (6 * (33 - d) + 1).Prime ∧ (6 * (33 + d) + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem at_34
    (hp : (6 * 34 + 1).Prime) (hq : ¬ (2 * (6 * 34 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 34 ∧ (6 * (34 - d) + 1).Prime ∧ (6 * (34 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_35
    (hp : (6 * 35 + 1).Prime) (hq : ¬ (2 * (6 * 35 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 35 ∧ (6 * (35 - d) + 1).Prime ∧ (6 * (35 + d) + 1).Prime :=
  absurd hq (by norm_num)
private theorem at_36
    (hp : (6 * 36 + 1).Prime) (hq : ¬ (2 * (6 * 36 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 36 ∧ (6 * (36 - d) + 1).Prime ∧ (6 * (36 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_37
    (hp : (6 * 37 + 1).Prime) (hq : ¬ (2 * (6 * 37 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 37 ∧ (6 * (37 - d) + 1).Prime ∧ (6 * (37 + d) + 1).Prime :=
  absurd hq (by norm_num)
private theorem at_38
    (hp : (6 * 38 + 1).Prime) (hq : ¬ (2 * (6 * 38 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 38 ∧ (6 * (38 - d) + 1).Prime ∧ (6 * (38 + d) + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem at_39
    (hp : (6 * 39 + 1).Prime) (hq : ¬ (2 * (6 * 39 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 39 ∧ (6 * (39 - d) + 1).Prime ∧ (6 * (39 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_40
    (hp : (6 * 40 + 1).Prime) (hq : ¬ (2 * (6 * 40 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 40 ∧ (6 * (40 - d) + 1).Prime ∧ (6 * (40 + d) + 1).Prime :=
  absurd hq (by norm_num)
private theorem at_41
    (hp : (6 * 41 + 1).Prime) (hq : ¬ (2 * (6 * 41 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 41 ∧ (6 * (41 - d) + 1).Prime ∧ (6 * (41 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_42
    (hp : (6 * 42 + 1).Prime) (hq : ¬ (2 * (6 * 42 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 42 ∧ (6 * (42 - d) + 1).Prime ∧ (6 * (42 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_43
    (hp : (6 * 43 + 1).Prime) (hq : ¬ (2 * (6 * 43 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 43 ∧ (6 * (43 - d) + 1).Prime ∧ (6 * (43 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_44
    (hp : (6 * 44 + 1).Prime) (hq : ¬ (2 * (6 * 44 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 44 ∧ (6 * (44 - d) + 1).Prime ∧ (6 * (44 + d) + 1).Prime :=
  absurd hp (by norm_num)
private theorem at_45
    (hp : (6 * 45 + 1).Prime) (hq : ¬ (2 * (6 * 45 + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 45 ∧ (6 * (45 - d) + 1).Prime ∧ (6 * (45 + d) + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (hgt : 30 < n) (hle : n ≤ 45)
    (hp : (6 * n + 1).Prime) (hq : ¬ (2 * (6 * n + 1) - 3).Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime := by
  have h0 : 31 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_31 hp hq
  · exact at_32 hp hq
  · exact at_33 hp hq
  · exact at_34 hp hq
  · exact at_35 hp hq
  · exact at_36 hp hq
  · exact at_37 hp hq
  · exact at_38 hp hq
  · exact at_39 hp hq
  · exact at_40 hp hq
  · exact at_41 hp hq
  · exact at_42 hp hq
  · exact at_43 hp hq
  · exact at_44 hp hq
  · exact at_45 hp hq

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 45 → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 45 < n → (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

theorem H1_holds : H1 := by
  intro n hgt hle hp hq
  exact band n hgt hle hp hq

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hgt hp hq
  by_cases hle : n ≤ 45
  · exact h1 n hgt hle hp hq
  · exact h2 n (Nat.lt_of_not_ge hle) hp hq

end OMA.R_oeis_a072296_R1_H2_R1_H1_R1_H2_R1
