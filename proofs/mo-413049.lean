import OMAStatements.S_mo_413049
/- References:
Daniele Tampieri, MathOverflow question 413049, 2022, https://mathoverflow.net/questions/413049
-/

open Set OMA.S_mo_413049

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g _ hD hc hG hf hg hboundary
  let B := modulusGap f g '' frontier D
  have hpos : ∀ b ∈ B, 0 < b := by
    rintro _ ⟨z, hz, rfl⟩
    exact sub_pos.mpr (hboundary z hz)
  have hlower : 0 ∈ lowerBounds B := fun b hb => (hpos b hb).le
  have hnonneg : 0 ≤ sInf B := by
    rcases B.eq_empty_or_nonempty with he | hn
    · simp [he, Real.sInf_empty]
    · exact le_csInf hn hlower
  have hcont : ContinuousOn (modulusGap f g) (closure D) :=
    ((hf.continuousOn.mono hG).norm).sub ((hg.continuousOn.mono hG).norm)
  refine ⟨hc.of_isClosed_subset (isClosed_closure.isClosed_le hcont
    (continuousOn_const (c := sInf B / 2))) (fun z hz => hz.1), ?_, ?_⟩
  · intro z hz
    by_contra hout
    have hfront : z ∈ frontier D := ⟨hz.1, fun hi => hout (interior_subset hi)⟩
    have hm : modulusGap f g z ∈ B := ⟨z, hfront, rfl⟩
    have hle := csInf_le (show BddBelow B from ⟨0, hlower⟩) hm
    have hp := hpos _ hm
    have hhalf : modulusGap f g z ≤ sInf B / 2 := hz.2
    linarith
  · intro z hz hzero
    refine ⟨subset_closure hz, ?_⟩
    have heq : f z = -g z := eq_neg_of_add_eq_zero_left hzero
    change ‖f z‖ - ‖g z‖ ≤ sInf B / 2
    rw [heq, norm_neg, sub_self]
    exact div_nonneg hnonneg (by norm_num)
