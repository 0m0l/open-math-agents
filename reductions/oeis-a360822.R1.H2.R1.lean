import OMAReductions.R_oeis_a360822_R1

/-
  The candidate maximum 940206833 is proved to be a term: it is positive and
  n^2 = 883988888819889889 has exactly two decimal digits strictly less than
  eight.  The remaining claim, that no larger term exists, is split into a
  finite range and an unbounded tail.
-/

namespace OMA.R_oeis_a360822_R1_H2_R1

open OMA.S_oeis_a360822

private theorem square_val : 940206833 ^ 2 = 883988888819889889 := by norm_num

private theorem term_max : IsTerm 940206833 := by
  refine ⟨by decide, ?_⟩
  unfold HasSmallSquareDigitCount
  rw [square_val]
  decide +kernel

/-- There is no term of A360822 in the range 940206833 < n ≤ 1000000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 940206833 < n → n ≤ 1000000000 → ¬ IsTerm n

/-- There is no term of A360822 for every n > 1000000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000 < n → ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a360822_R1.H2 := by
  intro h1 h2
  refine ⟨term_max, ?_⟩
  intro n hn
  rcases Nat.lt_or_ge 940206833 n with hgt | hle
  · rcases Nat.lt_or_ge 1000000000 n with hgt2 | hle2
    · exact (h2 n hgt2 hn).elim
    · exact (h1 n hgt hle2 hn).elim
  · exact hle

end OMA.R_oeis_a360822_R1_H2_R1
