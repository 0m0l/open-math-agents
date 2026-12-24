import OMAStatements.S_mo_89145
import Mathlib

-- Problem: mo-89145
-- Upstream: https://mathoverflow.net/questions/89145
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  let q : ℚ × ℚ → ℝ × ℝ := fun p => (p.1, p.2)
  have hd : Dense (range q) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hz : dimH (range q) = 0 := dimH_countable (countable_range q)
  refine ⟨⟨hd, hz, fun s hs => hausdorffMeasure_of_dimH_lt (hz ▸ ?_)⟩, ?_⟩
  · exact ENNReal.coe_pos.mpr hs
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  let p : ℤ → ℝ × ℝ := fun n =>
    if n = -2 then 0 else if n = -1 then (1, 0) else q (e n.toNat)
  let f : ℤ → ℝ → ℝ × ℝ := fun n t => (1 - t) • p n + t • p (n + 1)
  let g : ℝ → ℝ × ℝ := fun x => f ⌊x⌋ (x - ⌊x⌋)
  have node (n : ℤ) : g n = p n := by simp [g, f]
  have piece (n : ℤ) (x : ℝ) (hx : x ∈ Icc (n : ℝ) (n + 1)) :
      g x = f n (x - n) := by
    rcases hx.2.eq_or_lt with h | h
    · rw [h, ← Int.cast_one (R := ℝ), ← Int.cast_add, node]
      simp [f]
    · simp only [g, Int.floor_eq_iff.mpr ⟨hx.1, h⟩]
  have hc (n : ℤ) : ContinuousOn g (Icc (n : ℝ) (n + 1)) := by
    have h : Continuous (fun x : ℝ => f n (x - n)) := by unfold f; fun_prop
    exact h.continuousOn.congr (piece n)
  have hr : range g = ⋃ n : ℤ, segment ℝ (p n) (p (n + 1)) := by
    ext y
    simp only [mem_iUnion, segment_eq_image, mem_image, mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⌊x⌋, x - ⌊x⌋, ⟨sub_nonneg.mpr (Int.floor_le x),
        by linarith [Int.lt_floor_add_one x]⟩, rfl⟩
    · rintro ⟨n, t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨n + t, ?_⟩
      rw [piece n _ ⟨by linarith, by linarith⟩, add_sub_cancel_left]
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, hd.mono ?_, ?_⟩
  · intro x
    let n := ⌊x⌋
    have h := (hc (n - 1)).union_of_isClosed (hc n) isClosed_Icc isClosed_Icc
    push_cast at h
    rw [sub_add_cancel, Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
    exact h.continuousAt (Icc_mem_nhds (by dsimp [n]; linarith [Int.floor_le x])
      (Int.lt_floor_add_one x))
  · rintro _ ⟨a, rfl⟩
    obtain ⟨k, rfl⟩ := he a
    refine ⟨((k : ℤ) : ℝ), ?_⟩
    rw [node]
    have h₁ : (k : ℤ) ≠ -2 := by omega
    have h₂ : (k : ℤ) ≠ -1 := by omega
    simp [p, h₁, h₂]
  · rw [hr, dimH_iUnion]
    apply le_antisymm
    · refine iSup_le fun n => ?_
      by_cases h : p n = p (n + 1)
      · rw [h, segment_same, dimH_singleton]
        exact zero_le_one
      · exact (Real.dimH_segment h).le
    · have h : p (-2) ≠ p (-2 + 1) := by norm_num [p, Prod.ext_iff]
      exact (Real.dimH_segment h).ge.trans (le_iSup
        (fun n : ℤ => dimH (segment ℝ (p n) (p (n + 1)))) (-2))
