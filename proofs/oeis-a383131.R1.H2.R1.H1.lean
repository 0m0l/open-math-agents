import OMAReductions.R_oeis_a383131_R1_H2_R1

-- Step oeis-a383131.R1.H2.R1.H1
-- Credit: @shingokmg
-- Method: a computable copy of f, a fuel-bounded reachability test with its soundness,
-- and one kernel evaluation over the 2500 starting values.

namespace OMA.P_oeis_a383131_R1_H2_R1_H1

open OMA.S_oeis_a383131

def g (x : ℤ) : ℤ := if x % 2 = 0 then -(x / 2) else 3 * x + 1

lemma f_eq (x : ℤ) : f x = g x := by
  unfold f g
  by_cases h : x % 2 = 0
  · rw [if_pos (Int.even_iff.mpr h), if_pos h]
  · rw [if_neg (fun e => h (Int.even_iff.mp e)), if_neg h]

def reach : ℕ → ℤ → Bool
  | 0, x => x == 1
  | k + 1, x => x == 1 || reach k (g x)

lemma reach_sound : ∀ k : ℕ, ∀ x : ℤ, reach k x = true → ∃ j : ℕ, f^[j] x = 1 := by
  intro k
  induction k with
  | zero => intro x h; exact ⟨0, by simpa [reach] using h⟩
  | succ k ih =>
    intro x h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, f_eq]; exact hj⟩

lemma table : (List.range 2500).all (fun i => reach 400 (16 * (i : ℤ) - 19989)) = true := by
  decide +kernel

end OMA.P_oeis_a383131_R1_H2_R1_H1

open OMA.P_oeis_a383131_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a383131_R1_H2_R1.H1 := by
  intro n h11 hlo hhi
  have hi : ((n + 19989) / 16).toNat < 2500 := by omega
  have h := List.all_eq_true.mp table _ (List.mem_range.mpr hi)
  have e : 16 * (((n + 19989) / 16).toNat : ℤ) - 19989 = n := by omega
  rw [e] at h
  exact reach_sound _ _ h
