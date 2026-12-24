import OMAReductions.R_oeis_a068233_R1

open Finset

-- Count primes only in the short interval from the beginning of the run.
private theorem count_segment {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + ((Ico a b).filter Nat.Prime).card := by
  have hsub := filter_subset_filter (p := Nat.Prime) (range_subset_range.mpr hab)
  have hdiff : ((range b).filter Nat.Prime) \ ((range a).filter Nat.Prime) =
      (Ico a b).filter Nat.Prime := by
    ext x
    by_cases hp : Nat.Prime x <;> simp [hp, and_comm]
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hdiff] at hcard
  simpa only [Nat.count_eq_card_filter_range, Nat.add_comm] using hcard.symm

private def run : Finset ℕ := {180799, 180811, 180847, 180871, 180883, 180907}

private theorem run_filter (b : ℕ) (hb : b ≤ 180908) :
    ((Ico 180799 b).filter Nat.Prime) = run.filter (· < b) := by
  have hlo : ∀ x ∈ run, 180799 ≤ x := by decide +kernel
  ext x
  simp only [mem_filter, mem_Ico]
  by_cases hx : x < b
  · by_cases ha : 180799 ≤ x
    · have hlast : x < 180908 := hx.trans_le hb
      simp only [ha, hx, true_and, and_true]
      interval_cases x <;> norm_num [run]
    · have hn : x ∉ run := fun h => ha (hlo x h)
      simp [ha, hn]
  · simp [hx]

private theorem residue_at {j p : ℕ} (ha : 180799 ≤ p) (hb : p ≤ 180908)
    (hj : (run.filter (· < p)).card = j) (hp : Nat.Prime p) (hr : p % 12 = 7) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime 180799 + j) % 12 = 7 := by
  rw [← hj, ← run_filter p hb, ← count_segment ha, Nat.nth_count hp]
  exact hr

theorem OMA.solution : OMA.R_oeis_a068233_R1.H1 := by
  intro n _ hn
  refine ⟨Nat.count Nat.Prime 180799, fun j hj => ?_⟩
  have : j < 6 := hj.trans_le hn
  interval_cases j
  · exact residue_at (p := 180799) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)
  · exact residue_at (p := 180811) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)
  · exact residue_at (p := 180847) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)
  · exact residue_at (p := 180871) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)
  · exact residue_at (p := 180883) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)
  · exact residue_at (p := 180907) (by decide) (by decide) (by decide +kernel) (by norm_num) (by decide)