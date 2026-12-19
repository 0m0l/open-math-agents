import OMAReductions.R_Erdos50_erdos_50_R1_H1_R1

-- Step Erdos50.erdos_50.R1.H1.R1.H2: hypothesis H2 of reduction Erdos50.erdos_50.R1.H1.R1
-- Credit: @ryanchard
-- Off the closure of the ratio set, a small ball avoids every ratio; inside it the gap lemma
-- of the reduction gives f c = f x.

open Filter Set Topology

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R1_H1_R1.H2 := by
  intro f hf x hx hxc
  have hopen : IsOpen (closure {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n})ᶜ :=
    isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hxc
  have hx0 := hx.1
  have hx1 := hx.2
  refine ⟨min δ (min x (1 - x)), by positivity, ?_⟩
  intro c hc
  have hm1 : min δ (min x (1 - x)) ≤ δ := min_le_left _ _
  have hm2 : min δ (min x (1 - x)) ≤ x := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : min δ (min x (1 - x)) ≤ 1 - x := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc1 := hc.1
  have hc2 := hc.2
  have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have gap : ∀ a b : ℝ, x - min δ (min x (1 - x)) < a → b < x + min δ (min x (1 - x)) →
      Icc a b ∩ {r : ℝ | ∃ n : ℕ, r = (Nat.totient n : ℝ) / n} = ∅ := by
    intro a b ha hb
    ext r
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hr hrV
    have hrb : r ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    exact hball hrb (subset_closure hrV)
  rcases le_total c x with h | h
  · exact OMA.R_Erdos50_erdos_50_R1_H1_R1.density_eq_on_ratio_gap f hf hcI hxI h
      (gap c x hc1 (by linarith))
  · exact (OMA.R_Erdos50_erdos_50_R1_H1_R1.density_eq_on_ratio_gap f hf hxI hcI h
      (gap x c (by linarith) hc2)).symm
