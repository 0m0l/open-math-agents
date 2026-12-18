import OMAStatements.S_mo_433461
import Mathlib

-- Problem: mo-433461
-- Upstream: https://mathoverflow.net/questions/433461
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set Filter Topology OMA.S_mo_433461
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_433461.main := by
  let : MeasurableSpace OMA.S_mo_433461.Path := borel OMA.S_mo_433461.Path
  intro μ hμ _ T hT h
  obtain ⟨g, _, hg⟩ := h (fun _ => 1) (memLp_const 1)
  have init (x : ℝ) (ω : OMA.S_mo_433461.Path) : trajectory x ω 0 = x := by
    simp [trajectory]
  have zero (y : ℝ) : (Ioo (0 : ℝ) T).indicator g y = 0 := by
    by_cases hy : y ∈ Ioo (0 : ℝ) T
    · let d : ℝ≥0 := ⟨y, hy.1.le⟩
      have hd : 0 < d := hy.1
      have hl : d < T := hy.2
      have he (ω : OMA.S_mo_433461.Path) : exitBy (T - d) T 1 ω = 0 := by
        apply le_antisymm _ bot_le
        unfold exitBy
        apply hittingBtwn_le_of_mem le_rfl bot_le
        simp [init, tsub_pos_of_lt hl]
      have eq := (hg (T - d) (tsub_lt_self hT hd) 1).2
      simpa [payoff, he, init, tsub_tsub_cancel_of_le hl.le, hd.not_ge,
        show (d : ℝ) = y from rfl] using eq
    · exact indicator_of_notMem hy _
  let x : ℝ := 1 / 2
  obtain ⟨u, _, hu, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have allzero : ∀ᵐ ω ∂μ, ∀ n : ℕ, u n < T →
      payoff (T - u n) T x (fun _ => 1) g ω = 0 := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hn : u n < T
    · obtain ⟨hi, hz⟩ := hg (T - u n) (tsub_lt_self hT (hu n)) x
      have pos : 0 ≤ payoff (T - u n) T x (fun _ => 1) g := by
        intro ω
        simp only [Pi.zero_apply, payoff, zero, ite_self, add_zero]
        split
        · exact indicator_nonneg (fun _ _ => zero_le_one) _
        · exact le_rfl
      filter_upwards [(integral_eq_zero_iff_of_nonneg pos hi).mp hz] with ω hw
      exact fun _ => hw
    · simp [hn]
  obtain ⟨ω, hw⟩ := allzero.exists
  have inside : ∀ᶠ s in 𝓝 (0 : ℝ≥0), trajectory x ω s ∈ Ioo (0 : ℝ) 1 :=
    (trajectory x ω).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by rw [init]; norm_num [x]))
  obtain ⟨ε, hε, near⟩ := Metric.eventually_nhds_iff.mp inside
  obtain ⟨n, hn, hn'⟩ := ((lim.eventually (gt_mem_nhds hT)).and
    (lim.eventually (Metric.ball_mem_nhds _ hε))).exists
  have stays (s : ℝ≥0) (hs : s ≤ u n) : trajectory x ω s ∈ Ioo (0 : ℝ) 1 := by
    apply near
    change dist (u n) 0 < ε at hn'
    simp only [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hn' ⊢
    exact lt_of_le_of_lt hs hn'
  have he : exitBy (T - u n) T x ω = u n := by
    unfold exitBy
    rw [tsub_tsub_cancel_of_le hn.le, hittingBtwn_eq_end_iff]
    rintro ⟨s, hs, hbad⟩
    exact (hbad.2 (stays s hs.2)).elim
  have bad := hw n hn
  simp [payoff, he, tsub_tsub_cancel_of_le hn.le, stays _ le_rfl] at bad
