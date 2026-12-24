import OMAReductions.R_mo_258842_R1_H1_R1

open Ordinal Cardinal in
theorem cnt (α : Ordinal.{0}) (h : α < (ω₁ : Ordinal.{0})) : (Set.Iio α).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    ← Cardinal.lt_aleph_one_iff]
  exact Cardinal.lt_omega_iff_card_lt.mp h

theorem OMA.solution : OMA.R_mo_258842_R1_H1_R1.H2 := by
  intro α hα
  classical
  obtain ⟨dec, hdec⟩ : ∃ dec : ℕ → Ordinal.{0}, insert 0 (Set.Iio α) = Set.range dec :=
    ((cnt α hα).insert 0).exists_eq_range (Set.insert_nonempty _ _)
  have surj : ∀ β < α, ∃ i, dec i = β := by
    intro β hβ
    have : β ∈ Set.range dec := by rw [← hdec]; exact Or.inr hβ
    exact this
  let S : Set (Set (ℕ → Bool)) := {s | ∃ i : ℕ, s = {z | z i = true}}
  refine ⟨fun i j => dec i < dec j,
    fun j => if dec j < α then MeasurableSpace.generateMeasurableRec S (dec j) else ∅,
    InvImage.wf dec Ordinal.lt_wf, ?_, ?_⟩
  · intro j s hs
    dsimp only at hs ⊢
    by_cases hj : dec j < α
    · rw [if_pos hj] at hs
      unfold MeasurableSpace.generateMeasurableRec at hs
      rcases hs with ((hs | hs) | hs) | hs
      · exact Or.inr (Or.inl hs)
      · exact Or.inl hs
      · obtain ⟨t, ht, rfl⟩ := hs
        simp only [Set.mem_iUnion] at ht
        obtain ⟨β, hβ, ht⟩ := ht
        obtain ⟨i, hi⟩ := surj β (hβ.trans hj)
        refine Or.inr (Or.inr (Or.inl ⟨i, t, by rw [hi]; exact hβ, ?_, rfl⟩))
        rw [if_pos (by rw [hi]; exact hβ.trans hj), hi]
        exact ht
      · obtain ⟨f, rfl⟩ := hs
        refine Or.inr (Or.inr (Or.inr ?_))
        have key : ∀ n, ∃ i, dec i < dec j ∧ (f n).1 ∈ MeasurableSpace.generateMeasurableRec S (dec i) := by
          intro n
          have h := (f n).2
          simp only [Set.mem_iUnion] at h
          obtain ⟨β, hβ, ht⟩ := h
          obtain ⟨i, hi⟩ := surj β (hβ.trans hj)
          exact ⟨i, by rw [hi]; exact hβ, by rw [hi]; exact ht⟩
        choose idx hidx using key
        refine ⟨idx, fun n => (f n).1, fun n => ⟨(hidx n).1, ?_⟩, rfl⟩
        show (f n).1 ∈ (if dec (idx n) < α then _ else ∅)
        rw [if_pos ((hidx n).1.trans hj)]
        exact (hidx n).2
    · rw [if_neg hj] at hs
      exact absurd hs (Set.notMem_empty s)
  · intro β hβ
    obtain ⟨i, hi⟩ := surj β hβ
    refine ⟨i, ?_⟩
    simp only [hi, if_pos hβ]
    rfl
