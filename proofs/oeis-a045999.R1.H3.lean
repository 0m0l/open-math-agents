import OMAReductions.R_oeis_a045999_R1

-- Step oeis-a045999.R1.H3: hypothesis H3 of reduction oeis-a045999.R1
-- Credit: @damred
-- H3 := ∀ t : ℕ, ∃ m : ℕ, 0 < m ∧ (word (t + 1)).length = 2 * m

/-!
Every describe step outputs (symbol, parity) pairs. `scanRuns` emits two letters per closed run
and two letters for the final open run, so its output has even, positive length. Hence every word
after the first one is nonempty, and `describe` of a nonempty word has even, positive length.
-/

namespace OMA.P_oeis_a045999_R1_H3

open OMA.S_oeis_a045999

theorem scanRuns_length (l : List Bool) :
    ∀ d o : Bool, ∃ m : ℕ, 0 < m ∧ (scanRuns d o l).length = 2 * m := by
  induction l with
  | nil => intro d o; exact ⟨1, Nat.one_pos, rfl⟩
  | cons c cs ih =>
    intro d o
    by_cases h : c = d
    · obtain ⟨m, hm, he⟩ := ih d (!o)
      exact ⟨m, hm, by simp [scanRuns, h, he]⟩
    · obtain ⟨m, hm, he⟩ := ih c true
      refine ⟨m + 1, Nat.succ_pos m, ?_⟩
      simp [scanRuns, h, he]
      ring

theorem describe_length (w : List Bool) (hw : w ≠ []) :
    ∃ m : ℕ, 0 < m ∧ (describe w).length = 2 * m := by
  unfold describe
  cases hr : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hw
  | cons d cs =>
    obtain ⟨m, hm, he⟩ := scanRuns_length cs d true
    exact ⟨m, hm, by simp [he]⟩

theorem word_ne_nil : ∀ t : ℕ, word t ≠ []
  | 0 => by simp [word]
  | t + 1 => by
    obtain ⟨m, hm, he⟩ := describe_length (word t) (word_ne_nil t)
    intro h
    have h0 : (describe (word t)).length = 0 := by
      show (word (t + 1)).length = 0
      rw [h]; rfl
    omega

end OMA.P_oeis_a045999_R1_H3

open OMA.P_oeis_a045999_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a045999_R1.H3 := by
  intro t
  exact describe_length _ (word_ne_nil t)
