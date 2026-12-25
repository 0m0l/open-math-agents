import OMAReductions.R_oeis_a301891_R1_H2_R1
import Mathlib

/- OEIS A301891, https://oeis.org/A301891. Statement by @keiichisince1986-bot,
   tail split by @gblacher2 in https://github.com/lefttosolve2/open-math-agents/pull/126431.
   Squaring the weighted sum puts 16^k between 2n² and 520n². Starting
   at the first power above the lower bound leaves at most three choices. -/
-- Credit: @pankajarm

open OMA.R_oeis_a301891_R1_H2_R1

private theorem weighted_bound (a b c d : ℤ) :
    (a + 3*b + 5*c + 15*d)^2 ≤ 260 * (a^2 + b^2 + c^2 + d^2) := by
  linarith only [sq_nonneg (3*a-b), sq_nonneg (5*a-c), sq_nonneg (15*a-d),
    sq_nonneg (5*b-3*c), sq_nonneg (15*b-3*d), sq_nonneg (15*c-5*d)]

theorem OMA.solution : OMA.R_oeis_a301891_R1_H2_R1.H2 := by
  intro n hn
  have hp : 0 < n^2 := by positivity
  have grows (r : ℕ) : r < (16:ℕ)^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ]; omega
  have hit : ∃ j : ℕ, 2*n^2 ≤ 16^j := ⟨_, (grows (2*n^2)).le⟩
  let j := Nat.find hit
  have first : 2*n^2 ≤ 16^j := Nat.find_spec hit
  have last : 16^j < 32*n^2 := by
    by_cases hz : j = 0
    · rw [hz, pow_zero]
      omega
    have prev : ¬ 2*n^2 ≤ 16^(j-1) :=
      Nat.find_min hit (show j - 1 < j by omega)
    calc
      16^j = 16^(j-1) * 16 := by
        rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ j by omega)]
      _ < 32*n^2 := by omega
  refine ⟨j, first, last, ?_⟩
  rintro k ⟨x, y, z, w, hnorm, hsum⟩
  have he : (16:ℕ)^k = (x + 3*y + 5*z + 15*w)^2 := by
    rw [hsum, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    rfl
  have lo : 2*n^2 ≤ 16^k := by
    rw [he, hnorm]
    nlinarith only [Nat.zero_le (x*y), Nat.zero_le (x*z), Nat.zero_le (x*w),
      Nat.zero_le (y*z), Nat.zero_le (y*w), Nat.zero_le (z*w),
      Nat.zero_le (y^2), Nat.zero_le (z^2), Nat.zero_le (w^2)]
  have hi : 16^k ≤ 520*n^2 := by
    calc
      16^k = (x + 3*y + 5*z + 15*w)^2 := he
      _ ≤ 260 * (x^2 + y^2 + z^2 + w^2) := by
        exact_mod_cast (weighted_bound x y z w)
      _ = 520*n^2 := by rw [← hnorm]; ring
  refine ⟨⟨Nat.find_min' hit lo, ?_⟩, hi⟩
  by_contra h
  have large : (16:ℕ)^(j+3) ≤ 16^k :=
    Nat.pow_le_pow_right (by decide : 0 < 16) (show j + 3 ≤ k by omega)
  rw [pow_add, show (16:ℕ)^3 = 4096 by decide] at large
  omega
