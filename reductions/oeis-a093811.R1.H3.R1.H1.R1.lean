import OMAReductions.R_oeis_a093811_R1_H3_R1

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6

namespace OMA.R_oeis_a093811_R1_H3_R1_H1_R1
open OMA.S_oeis_a093811

def H1 : Prop := ∀ k : ℕ, 5 ≤ k → k ≤ 7 → recordAt (10^k-2)
def H2 : Prop := recordAt (10^8-2)
def H3 : Prop := ∀ k : ℕ, 9 ≤ k → k ≤ 12 → recordAt (10^k-2)
def H4 : Prop := ∀ k : ℕ, 13 ≤ k → k ≤ 17 → recordAt (10^k-2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R1_H3_R1.H1 := by
  intro early eight middle late k five last
  by_cases a : k ≤ 7
  · exact early k (by omega) a
  by_cases b : k = 8
  · subst k; exact eight
  by_cases c : k ≤ 12
  · exact middle k (by omega) c
  · exact late k (by omega) (by omega)
end OMA.R_oeis_a093811_R1_H3_R1_H1_R1
