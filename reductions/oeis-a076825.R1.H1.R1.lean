import OMAReductions.R_oeis_a076825_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a076825.R1 at b = 5.
  For every b ≤ 5, j = 6 satisfies b < j and u (2^6 - 2) = u 62 = 4, so 6 ≤ 2^(4 % 6) = 16.
  The leftover is every b > 5.
-/

namespace OMA.R_oeis_a076825_R1_H1_R1
open OMA.S_oeis_a076825

private lemma u62 : u 62 = 4 := by
  have h1 : u 1 = 1 := rfl
  have h2 : u 2 = 0 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 2 - 1 = 1 by rfl, h1]; norm_num
  have h3 : u 3 = 1 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 3 - 1 = 2 by rfl, h2]; norm_num
  have h4 : u 4 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 4 - 1 = 3 by rfl, h3]; norm_num
  have h5 : u 5 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 5 - 1 = 4 by rfl, h4]; norm_num
  have h6 : u 6 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 6 - 1 = 5 by rfl, h5]; norm_num
  have h7 : u 7 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 7 - 1 = 6 by rfl, h6]; norm_num
  have h8 : u 8 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 8 - 1 = 7 by rfl, h7]; norm_num
  have h9 : u 9 = 7 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 9 - 1 = 8 by rfl, h8]; norm_num
  have h10 : u 10 = 8 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 10 - 1 = 9 by rfl, h9]; norm_num
  have h11 : u 11 = 3 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 11 - 1 = 10 by rfl, h10]; norm_num
  have h12 : u 12 = 8 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 12 - 1 = 11 by rfl, h11]; norm_num
  have h13 : u 13 = 9 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 13 - 1 = 12 by rfl, h12]; norm_num
  have h14 : u 14 = 8 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 14 - 1 = 13 by rfl, h13]; norm_num
  have h15 : u 15 = 1 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 15 - 1 = 14 by rfl, h14]; norm_num
  have h16 : u 16 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 16 - 1 = 15 by rfl, h15]; norm_num
  have h17 : u 17 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 17 - 1 = 16 by rfl, h16]; norm_num
  have h18 : u 18 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 18 - 1 = 17 by rfl, h17]; norm_num
  have h19 : u 19 = 5 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 19 - 1 = 18 by rfl, h18]; norm_num
  have h20 : u 20 = 12 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 20 - 1 = 19 by rfl, h19]; norm_num
  have h21 : u 21 = 1 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 21 - 1 = 20 by rfl, h20]; norm_num
  have h22 : u 22 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 22 - 1 = 21 by rfl, h21]; norm_num
  have h23 : u 23 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 23 - 1 = 22 by rfl, h22]; norm_num
  have h24 : u 24 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 24 - 1 = 23 by rfl, h23]; norm_num
  have h25 : u 25 = 11 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 25 - 1 = 24 by rfl, h24]; norm_num
  have h26 : u 26 = 20 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 26 - 1 = 25 by rfl, h25]; norm_num
  have h27 : u 27 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 27 - 1 = 26 by rfl, h26]; norm_num
  have h28 : u 28 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 28 - 1 = 27 by rfl, h27]; norm_num
  have h29 : u 29 = 25 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 29 - 1 = 28 by rfl, h28]; norm_num
  have h30 : u 30 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 30 - 1 = 29 by rfl, h29]; norm_num
  have h31 : u 31 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 31 - 1 = 30 by rfl, h30]; norm_num
  have h32 : u 32 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 32 - 1 = 31 by rfl, h31]; norm_num
  have h33 : u 33 = 31 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 33 - 1 = 32 by rfl, h32]; norm_num
  have h34 : u 34 = 26 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 34 - 1 = 33 by rfl, h33]; norm_num
  have h35 : u 35 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 35 - 1 = 34 by rfl, h34]; norm_num
  have h36 : u 36 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 36 - 1 = 35 by rfl, h35]; norm_num
  have h37 : u 37 = 9 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 37 - 1 = 36 by rfl, h36]; norm_num
  have h38 : u 38 = 18 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 38 - 1 = 37 by rfl, h37]; norm_num
  have h39 : u 39 = 25 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 39 - 1 = 38 by rfl, h38]; norm_num
  have h40 : u 40 = 32 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 40 - 1 = 39 by rfl, h39]; norm_num
  have h41 : u 41 = 37 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 41 - 1 = 40 by rfl, h40]; norm_num
  have h42 : u 42 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 42 - 1 = 41 by rfl, h41]; norm_num
  have h43 : u 43 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 43 - 1 = 42 by rfl, h42]; norm_num
  have h44 : u 44 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 44 - 1 = 43 by rfl, h43]; norm_num
  have h45 : u 45 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 45 - 1 = 44 by rfl, h44]; norm_num
  have h46 : u 46 = 32 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 46 - 1 = 45 by rfl, h45]; norm_num
  have h47 : u 47 = 42 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 47 - 1 = 46 by rfl, h46]; norm_num
  have h48 : u 48 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 48 - 1 = 47 by rfl, h47]; norm_num
  have h49 : u 49 = 23 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 49 - 1 = 48 by rfl, h48]; norm_num
  have h50 : u 50 = 8 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 50 - 1 = 49 by rfl, h49]; norm_num
  have h51 : u 51 = 1 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 51 - 1 = 50 by rfl, h50]; norm_num
  have h52 : u 52 = 2 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 52 - 1 = 51 by rfl, h51]; norm_num
  have h53 : u 53 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 53 - 1 = 52 by rfl, h52]; norm_num
  have h54 : u 54 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 54 - 1 = 53 by rfl, h53]; norm_num
  have h55 : u 55 = 31 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 55 - 1 = 54 by rfl, h54]; norm_num
  have h56 : u 56 = 16 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 56 - 1 = 55 by rfl, h55]; norm_num
  have h57 : u 57 = 43 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 57 - 1 = 56 by rfl, h56]; norm_num
  have h58 : u 58 = 56 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 58 - 1 = 57 by rfl, h57]; norm_num
  have h59 : u 59 = 15 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 59 - 1 = 58 by rfl, h58]; norm_num
  have h60 : u 60 = 8 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 60 - 1 = 59 by rfl, h59]; norm_num
  have h61 : u 61 = 12 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 61 - 1 = 60 by rfl, h60]; norm_num
  have h62 : u 62 = 4 := by rw [OMA.R_oeis_a076825_R1.step (by omega), show 62 - 1 = 61 by rfl, h61]; norm_num
  exact h62

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 5 → ∃ j > b, j ≤ 2 ^ (u (2 ^ j - 2) % j)

def H2 : Prop :=
  ∀ b : ℕ, 5 < b → ∃ j > b, j ≤ 2 ^ (u (2 ^ j - 2) % j)

theorem H1_holds : H1 := by
  intro b hb
  refine ⟨6, by omega, ?_⟩
  rw [show 2 ^ 6 - 2 = 62 by norm_num, u62]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a076825_R1.H1 := by
  intro h1 h2 b
  rcases Nat.lt_or_ge 5 b with h | h
  · exact h2 b h
  · exact h1 b h

end OMA.R_oeis_a076825_R1_H1_R1
