-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/Erdos1135.erdos_1135.R1.H1.R3.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @aaddbda
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1135.erdos_1135.R2.H1.R3.H1.lean (via LTS Wiki)
import OMAReductions.R_Erdos1135_erdos_1135_R3_H1_R1_H2_R1
import Mathlib

def T (v : ℕ) := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

theorem L : ∀ k i a c, i < k → T^[i] (a + 2 ^ k * c) % 2 = T^[i] a % 2
  | k + 1, 0, a, c, _ => by simp; grind
  | k + 1, i + 1, a, c, h =>
    .trans (congrArg (T^[i] · % 2) (by unfold T; rw [pow_succ, mul_right_comm]; split_ifs <;> grind))
      (L k i (T a) (if a % 2 = 0 then c else 3 * c) (by omega))

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R3_H1_R1_H2_R1.H1 := fun n h => by
  have ⟨j, a, b, c⟩ := (by decide +kernel : ∀ r ∈ _, ∃ j < 14, 0 < j ∧
    27 * ((Finset.range j).filter fun i => T^[i] r % 2 = 1).card ≤ 17 * j) _ h
  refine ⟨j, b, by omega, ?_⟩
  rwa [Finset.filter_congr fun i h => by
    rw [← L 13 i _ (n / 8192) (by grind), show n % 8192 + 2 ^ 13 * (n / 8192) = n by omega]] at c
