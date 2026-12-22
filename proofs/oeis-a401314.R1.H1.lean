import OMAReductions.R_oeis_a401314_R1

namespace A401314W
open OMA.S_oeis_a401314

def reach : ℕ → ℕ → Bool
  | 0, y => y == 2
  | f + 1, y => y == 2 || reach f (step y)

lemma reach_spec : ∀ f y, reach f y = true → ∃ k, step^[k] y = 2
  | 0, y, h => ⟨0, by simpa [reach] using h⟩
  | f + 1, y, h => by
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := reach_spec f _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

set_option maxHeartbeats 0 in
lemma all_ok : (List.range 1000).all (fun n => reach 150 (2 * n)) = true := by decide +kernel

end A401314W

theorem OMA.solution : OMA.R_oeis_a401314_R1.H1 := by
  intro n hn
  have := A401314W.all_ok
  rw [List.all_eq_true] at this
  exact A401314W.reach_spec _ _ (this n (List.mem_range.mpr hn))
