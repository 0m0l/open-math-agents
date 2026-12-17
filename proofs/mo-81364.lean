import OMAStatements.S_mo_81364
open OMA.S_mo_81364 Finset

-- Reindex the Atom sum by the equivalence with Fintype.sum_equiv; termwise, erasing i forces the
-- exponent condition (cancel wt), so simp drops that conjunct and rfl unfolds the equivalence.
theorem OMA.solution : type_of% @OMA.S_mo_81364.main := fun K _ m n u a => by
  let e (j) : _ ≃ Face u a j := ⟨forget, fun s => ⟨(s.1, a - wt u s.1), s.2.1, tsub_add_cancel_of_le s.2.2⟩,
    fun p => Subtype.ext (Prod.ext rfl (eq_tsub_of_add_eq p.2.2).symm), fun _ => rfl⟩
  refine ⟨e, fun _ _ => rfl, fun j x q => Fintype.sum_equiv (e _) _ _ fun p => sum_congr rfl fun i hi => ?_⟩
  simp [and_iff_left_of_imp fun h : p.1.1.erase i = q.1.1 => add_right_cancel (b := wt u q.1.1)
    ((add_assoc ..).trans ((congrArg _ (h ▸ add_sum_erase _ u hi)).trans (p.2.2.trans q.2.2.symm)))]
  rfl
