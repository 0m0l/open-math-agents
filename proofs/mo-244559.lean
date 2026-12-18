import OMAStatements.S_mo_244559

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_244559

private noncomputable def scale (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private theorem scale_succ (n : ℕ) : scale (n + 1) = scale n / 2 := by
  unfold scale
  rw [pow_succ]
  ring

private theorem scale_antitone : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [scale_succ]
  linarith [scale_pos n]

private theorem scale_for {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ n, scale n / 8 ≤ r ∧ r < scale n / 4 := by
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ k, scale k ≤ 4 * r := by
    obtain ⟨k, hk⟩ := ((tendsto_order.1 ht).2 (4 * r) (by positivity)).exists
    exact ⟨k, hk.le⟩
  let k := Nat.find hex
  have hk : scale k ≤ 4 * r := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hk
    norm_num [scale] at hk
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : n < Nat.find hex := by
    change n < k
    omega
  have hprev : ¬ scale n ≤ 4 * r := Nat.find_min hex hlt
  have hnext : scale (n + 1) ≤ 4 * r := by simpa [hn] using hk
  rw [scale_succ] at hnext
  exact ⟨n, by linarith, by linarith [lt_of_not_ge hprev]⟩

private def intervals (w : ℕ → ℝ) : Set ℝ :=
  ⋃ n, Ioo (scale n) (scale n + w n)

private theorem intervals_compact (w : ℕ → ℝ) (hw : ∀ n, w n ≤ scale n / 4) :
    IsCompact (closure (intervals w)) := by
  refine isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_Icc : IsClosed (Icc (0 : ℝ) 2)))
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  have hn₁ : scale n ≤ 1 := by simpa [scale] using scale_antitone (Nat.zero_le n)
  exact ⟨(scale_pos n).le.trans hn.1.le, by linarith [hn.2, hw n]⟩

/-- At the scale selected for interval `n`, the neighboring intervals lie
strictly farther away than the permitted diameter of a cover set. -/
private theorem interval_gap (w : ℕ → ℝ) (hw : ∀ n, w n ≤ scale n / 4) (n : ℕ) :
    closure (intervals w) ⊆
      (Iic (5 * scale n / 8) ∪ Icc (scale n) (scale n + w n)) ∪ Ici (2 * scale n) := by
  apply closure_minimal _ ((isClosed_Iic.union isClosed_Icc).union isClosed_Ici)
  intro x hx
  obtain ⟨m, hm⟩ := mem_iUnion.1 hx
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · right
    have hs := scale_antitone (Nat.succ_le_of_lt hmn)
    rw [scale_succ] at hs
    change 2 * scale n ≤ x
    linarith [hm.1]
  · exact Or.inl (Or.inr ⟨hm.1.le, hm.2.le⟩)
  · left
    left
    have hs := scale_antitone (Nat.succ_le_of_lt hnm)
    rw [scale_succ] at hs
    change x ≤ 5 * scale n / 8
    linarith [hm.2, hw m]

end OMA.S_mo_244559

open OMA.S_mo_244559

theorem OMA.solution : type_of% @OMA.S_mo_244559.main := by
  intro G hG hGpos
  let w (n : ℕ) : ℝ := min (scale n / 4) ((scale n / 16) / G (scale n / 8))
  have hwidth (n : ℕ) : w n ≤ scale n / 4 := min_le_left _ _
  have hden (n : ℕ) : 0 < G (scale n / 8) := hGpos _ (by linarith [scale_pos n])
  have hwidthpos (n : ℕ) : 0 < w n := by
    exact lt_min (by linarith [scale_pos n]) (div_pos (by linarith [scale_pos n]) (hden n))
  let X := closure (intervals w)
  have hc : IsCompact X := intervals_compact w hwidth
  have hp : Perfect X := (isOpen_iUnion fun _ => isOpen_Ioo).perfect_closure
  have hmid (n : ℕ) : scale n + w n / 2 ∈ X := by
    apply subset_closure
    apply mem_iUnion.2
    refine ⟨n, ?_⟩
    exact ⟨by linarith [hwidthpos n], by linarith [hwidthpos n]⟩
  refine ⟨X, hc, hp, ⟨_, hmid 0⟩, ?_, ?_⟩
  · intro s hs
    refine (Measure.hausdorffMeasure_zero_or_top hs X).resolve_right ?_
    rw [MeasureTheory.hausdorffMeasure_real]
    exact (hc.measure_lt_top (μ := volume)).ne
  intro r hr hr' C hcover hdiam
  obtain ⟨n, hlow, hhigh⟩ := scale_for hr hr'
  let p := scale n + w n / 2
  have hpcover : p ∈ ⋃ U ∈ C, U := hcover.symm ▸ hmid n
  simp only [mem_iUnion, exists_prop] at hpcover
  obtain ⟨U, hUC, hpU⟩ := hpcover
  have hUX : U ⊆ X := by
    intro y hy
    rw [← hcover]
    exact mem_iUnion.2 ⟨U, mem_iUnion.2 ⟨hUC, hy⟩⟩
  have hub := hc.isBounded.subset hUX
  have hUinterval : U ⊆ Icc (scale n) (scale n + w n) := by
    intro y hy
    have hdist : |p - y| ≤ r := by
      rw [← Real.dist_eq]
      exact (Metric.dist_le_diam_of_mem hub hpU hy).trans (hdiam U hUC)
    obtain ⟨hylo, hyhi⟩ := abs_le.1 hdist
    rcases interval_gap w hwidth n (hUX hy) with (hy | hy) | hy
    · change y ≤ 5 * scale n / 8 at hy
      exfalso
      dsimp [p] at hyhi
      linarith [scale_pos n, hwidthpos n]
    · exact hy
    · change 2 * scale n ≤ y at hy
      exfalso
      dsimp [p] at hylo
      linarith [scale_pos n, hwidth n]
  have hdiam' : Metric.diam U ≤ w n := by
    refine Metric.diam_le_of_forall_dist_le (hwidthpos n).le ?_
    intro x hx y hy
    obtain ⟨hx₁, hx₂⟩ := hUinterval hx
    obtain ⟨hy₁, hy₂⟩ := hUinterval hy
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine ⟨U, hUC, ?_⟩
  have hscale_pos : 0 < scale n / 8 := by linarith [scale_pos n]
  calc
    G r * Metric.diam U ≤ G (scale n / 8) * w n :=
      mul_le_mul (hG hscale_pos hr hlow) hdiam' Metric.diam_nonneg (hden n).le
    _ ≤ scale n / 16 := by
      rw [mul_comm]
      exact (le_div_iff₀ (hden n)).1 (min_le_right _ _)
    _ < r := by linarith [scale_pos n]
