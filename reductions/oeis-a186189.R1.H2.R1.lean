import OMAReductions.R_oeis_a186189_R1

-- Reduction of oeis-a186189.R1.H2
-- Credit: @manolosake

namespace OMA.R_oeis_a186189_R1_H2_R1

open OMA.S_oeis_a186189

private theorem decreasing (n : ℕ) :
    Antitone (fun j : ℕ => countTwos^[j] n) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [Function.iterate_succ_apply']
  exact List.count_le_length.trans (List.length_take_le _ _)

/-- Extending the input cannot decrease the number of twos in its initial word. -/
def H1 : Prop := Monotone countTwos

/-- The first input of each dyadic block still exceeds one just before time j. -/
def H2 : Prop := ∀ j : ℕ, 11 ≤ j →
    1 < countTwos^[j - 1] (max 3001 (2 ^ j))

/-- The last input of each block has crossed the threshold by time j + 1. -/
def H3 : Prop := ∀ j : ℕ, 11 ≤ j →
    countTwos^[j + 1] (2 ^ (j + 1) - 1) ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a186189_R1.H2 := by
  intro mono lower upper n hn
  let j := Nat.log 2 n
  have hj : 11 ≤ j := calc
    11 = Nat.log 2 3001 := by decide
    _ ≤ j := Nat.log_mono_right (b := 2) (show 3001 ≤ n by omega)
  have hlo : max 3001 (2 ^ j) ≤ n :=
    max_le (by omega) (Nat.pow_log_le_self 2 (by omega))
  have hhi : n ≤ 2 ^ (j + 1) - 1 := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n < 2 ^ (j + 1) at this
    omega
  have mon : Monotone countTwos := mono
  have lastTooLarge : 1 < countTwos^[j - 1] n :=
    (lower j hj).trans_le (mon.iterate (j - 1) hlo)
  have reached : countTwos^[j + 1] n ≤ 1 :=
    (mon.iterate (j + 1) hhi).trans (upper j hj)
  have noEarlier : ∀ i < j, 1 < countTwos^[i] n := by
    intro i hi
    exact lastTooLarge.trans_le (decreasing n (show i ≤ j - 1 by omega))
  by_cases atBoundary : countTwos^[j] n ≤ 1
  · refine ⟨j, ⟨⟨by omega, atBoundary⟩, ?_⟩, Or.inl rfl⟩
    intro i hi
    by_contra! h
    exact (Nat.not_lt_of_ge hi.2) (noEarlier i h)
  · refine ⟨j + 1, ⟨⟨by omega, reached⟩, ?_⟩, Or.inr rfl⟩
    intro i hi
    by_contra! h
    exact atBoundary ((decreasing n (show i ≤ j by omega)).trans hi.2)

end OMA.R_oeis_a186189_R1_H2_R1
