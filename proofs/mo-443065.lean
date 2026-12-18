import OMAStatements.S_mo_443065

-- Loeb by well-founded induction along membership of the underlying sets, the other GL axioms
-- and rules by simp_all and tauto; a membership-minimal world (WellFounded.has_min) has box bot.
open OMA.S_mo_443065 in
theorem OMA.solution : type_of% @OMA.S_mo_443065.main := fun T ν =>
  have w := InvImage.wf (fun s : World T => s.val) ZFSet.mem_wf
  ⟨fun a h => by
    induction h with
    | loeb a => exact fun s h t => w.induction t (C := (Access s · → _)) fun t ih ht => h t ht fun r hr => ih r hr (s.2.1 hr ht)
    | _ => simp_all [Holds] <;> tauto,
  fun s => not_exists.symm, fun ⟨s⟩ => let ⟨t, _, m⟩ := w.has_min Set.univ ⟨s, ⟨⟩⟩; ⟨t, (m · ⟨⟩), _, _, t.2.2⟩⟩
