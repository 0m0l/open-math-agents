import OMAReductions.R_oeis_a135730_R2
import Mathlib

/-! The finite range `1 ≤ n < 1000`: the kernel runs the 3x - 1 map at most 300 steps from each `n`
(the longest trajectory below 1000 has 178 steps). -/

namespace ReachCore

/-- `reach f P k n`: some iterate `f^[t] n` with `t ≤ k` satisfies `P`. -/
def reach (f : ℕ → ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => P n || reach f P k (f n)

theorem reach_sound (f : ℕ → ℕ) (P : ℕ → Bool) :
    ∀ k n, reach f P k n = true → ∃ t, P (f^[t] n) = true := by
  intro k
  induction k with
  | zero => intro n h; exact ⟨0, h⟩
  | succ k ih =>
    intro n h
    simp only [reach, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih (f n) h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

end ReachCore

namespace A135730H1

def allok : Bool :=
  (List.range 1000).all fun n => n == 0 ||
    ReachCore.reach OMA.S_oeis_a135730.threexMinusOne (fun x => x == 1 || x == 5 || x == 17) 300 n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allok_true : allok = true := by decide +kernel

end A135730H1

theorem OMA.solution : OMA.R_oeis_a135730_R2.H1 := by
  intro n hn1 hn
  have h := A135730H1.allok_true
  simp only [A135730H1.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rcases h n hn with h0 | h1
  · omega
  · obtain ⟨t, ht⟩ := ReachCore.reach_sound _ _ _ _ h1
    refine ⟨t, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at ht
    rcases ht with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
