import OMAStatements.S_mo_487393
import Mathlib

-- Problem: mo-487393
-- Upstream: https://mathoverflow.net/questions/487393
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T ht
  constructor
  · rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    · intro hn
      constructor
      rintro ⟨g, hg⟩
      have len (n : ℕ) : n ≤ (g n).val.length := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          exact Nat.lt_of_le_of_lt ih (lt_of_not_ge fun h =>
            (hg n).2 ((hg n).1.eq_of_length_le h))
      have pref (i j : ℕ) (h : i ≤ j) : (g i).val <+: (g j).val := by
        induction h with
        | refl => exact List.prefix_refl _
        | step _ ih => exact ih.trans (hg _).1
      let f : ℕ → α := fun i => (g (i+1)).val[i]'(len (i+1))
      apply hn
      refine ⟨f, fun n => ht _ (g n).val ?_ (g n).property⟩
      refine List.prefix_iff_getElem.mpr ⟨by simpa using len n, ?_⟩
      intro i hi
      have hin : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact (pref (i+1) n hin).getElem (len (i+1))
    · rintro he ⟨f, hf⟩
      apply he.false
      refine ⟨fun n => ⟨_, hf n⟩, ?_⟩
      intro n
      constructor
      · simp only [List.range_succ, List.map_append]
        exact List.prefix_append _ _
      · intro h
        have := congrArg List.length h
        simp at this
  · constructor
    · intro hw
      exact ⟨fun s => (hw.apply s).rank, fun s _ h =>
        (hw.apply s).rank_lt_of_rel h⟩
    · rintro ⟨r, hr⟩
      exact Subrelation.wf (fun {_ _} h => hr _ _ h) (InvImage.wf r wellFounded_lt)
