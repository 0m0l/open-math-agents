import OMAStatements.S_mo_487393
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Order.WellFounded

open OMA.S_mo_487393

theorem OMA.solution : type_of% @OMA.S_mo_487393.main := by
  intro α T tree
  constructor
  · rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    · intro noBranch
      constructor
      rintro ⟨g, hg⟩
      have len (n : ℕ) : n ≤ (g n).val.length := by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih =>
          have lt : (g n).val.length < (g (n+1)).val.length := by
            by_contra! h
            exact (hg n).2 ((hg n).1.eq_of_length_le h)
          omega
      have pref (i j : ℕ) (h : i ≤ j) : (g i).val <+: (g j).val := by
        induction h with
        | refl => exact List.prefix_refl _
        | step _ ih => exact ih.trans (hg _).1
      let f : ℕ → α := fun i => (g (i+1)).val[i]'(len (i+1))
      apply noBranch
      refine ⟨f, fun n => tree _ _ ?_ (g n).property⟩
      rw [List.prefix_iff_eq_take, List.length_map, List.length_range]
      apply List.ext_getElem
      · simp [Nat.min_eq_left (len n)]
      · intro i hi hj
        simp only [List.length_map, List.length_range] at hi
        simp only [List.getElem_map, List.getElem_range, List.getElem_take]
        exact (pref (i+1) n hi).getElem (len (i+1))
    · rintro wf ⟨f, hf⟩
      apply wf.false
      refine ⟨fun n => ⟨_, hf n⟩, ?_⟩
      intro n
      change (List.range n).map f <+: (List.range (n+1)).map f ∧
        (List.range n).map f ≠ (List.range (n+1)).map f
      constructor
      · rw [List.range_succ, List.map_append]
        exact List.prefix_append _ _
      · intro h
        have := congrArg List.length h
        simp at this
  · constructor
    · intro wf
      exact ⟨fun x => (wf.apply x).rank, fun σ τ h => Acc.rank_lt_of_rel (wf.apply σ) h⟩
    · rintro ⟨r, hr⟩
      exact Subrelation.wf (fun {τ σ} h => hr σ τ h) (InvImage.wf r wellFounded_lt)
