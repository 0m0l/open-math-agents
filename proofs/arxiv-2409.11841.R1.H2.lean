import OMAReductions.R_arxiv_2409_11841_R1
import Mathlib
open Set Filter Topology Metric

theorem OMA.solution : OMA.R_arxiv_2409_11841_R1.H2 := by
  classical
  intro X _ _ r hr cross td
  choose U hu using fun x : X => compact_exists_isClopen_in_isOpen
    (isOpen_ball : IsOpen (ball x (r / 2))) (mem_ball_self (half_pos hr))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hu x).1.isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,(hu x).2.1⟩)
  have st : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), ∀ x ∈ s, ∀ a b : X,
      dist a b < δ → a ∈ U x → b ∈ U x := by
    refine (eventually_all_finset s).mpr fun x _ => ?_
    have cont := (hu x).1.continuous_indicator (continuous_const (y := (1:ℝ)))
    obtain ⟨ε,hε,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous cont) 1 zero_lt_one
    filter_upwards [gt_mem_nhds hε] with δ hδ
    intro a b hab ha
    by_contra hb
    have := h (hab.trans hδ)
    simp [ha,hb] at this
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (pos.and (st.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨f,n,far,chain⟩ := cross δ hδ
  obtain ⟨x,hx,h0⟩ := mem_iUnion₂.mp (hs (mem_univ (f 0)))
  have mem (i : ℕ) (hi : i ≤ n) : f i ∈ U x := by
    induction i with
    | zero => exact h0
    | succ i ih => exact hd x hx _ _ (chain i hi) (ih (Nat.le_of_succ_le hi))
  have a := mem_ball.mp ((hu x).2.2 h0)
  have b := mem_ball.mp ((hu x).2.2 (mem n le_rfl))
  linarith [dist_triangle (f 0) x (f n),dist_comm x (f n)]
