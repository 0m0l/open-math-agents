import OMAReductions.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1

/-!
Split the backward rank-trap band for slopes 23 and 24 into four balanced
subgoals: slope 23 as a single 850-step trap, and slope 24 broken into three
monotone trajectory segments (200 + 60 + 590 = 850 steps) with checkpoints at
3879183655 and 3214049251.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1_H1_R1

/-- Backward rank trap for slope 23 (all 850 iterations). -/
def H1 : Prop :=
  ((fun b : ℕ => min b (Nat.primeCounting (23 * (b + 1322164) - 20868473)))^[850])
    1748116320731 ≤ 1217243869

/-- Slope 24, segment 1: first 200 iterations reach 3879183655. -/
def H2 : Prop :=
  ((fun b : ℕ => min b (Nat.primeCounting (24 * (b + 1322164) - 20868473)))^[200])
    1748116320731 ≤ 3879183655

/-- Slope 24, segment 2: next 60 iterations reach 3214049251. -/
def H3 : Prop :=
  ((fun b : ℕ => min b (Nat.primeCounting (24 * (b + 1322164) - 20868473)))^[60])
    3879183655 ≤ 3214049251

/-- Slope 24, segment 3: final 590 iterations reach 3150831589. -/
def H4 : Prop :=
  ((fun b : ℕ => min b (Nat.primeCounting (24 * (b + 1322164) - 20868473)))^[590])
    3214049251 ≤ 3150831589

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 k hlo hhi
  by_cases h23 : k = 23
  · subst h23
    exact h1
  · have h24 : k = 24 := by omega
    subst h24
    set f : ℕ → ℕ := fun b => min b (Nat.primeCounting (24 * (b + 1322164) - 20868473))
    have hm : Monotone f := by
      intro a b hab
      exact min_le_min hab (Nat.monotone_primeCounting
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left 24 (Nat.add_le_add_right hab 1322164)) 20868473))
    have hiter : ∀ n, Monotone (f^[n]) := by
      intro n
      induction n with
      | zero => exact monotone_id
      | succ n ih =>
        intro a b hab
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hm (ih hab)
    have hsplit : f^[850] 1748116320731 = f^[590] (f^[60] (f^[200] 1748116320731)) := by
      rw [show (850 : ℕ) = 590 + (60 + 200) by decide, Function.iterate_add_apply,
        Function.iterate_add_apply]
    have hgoal : f^[850] 1748116320731 ≤ 3150831589 := by
      rw [hsplit]
      exact (hiter 590 ((hiter 60 h2).trans h3)).trans h4
    exact hgoal

end OMA.R_OeisA247824_conjecture_2_R2_H3_R1_H3_R1_H1_R1
