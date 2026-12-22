import OMAStatements.S_mo_350195

-- c = 3/2: below c the c-dimensional Hausdorff measure of s itself is zero; above c a countable
-- cover by sets of finite measure would force dimH s to be at most c.

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_350195.main :=
  ⟨3/2, by norm_num, by norm_num, fun X _ _ _ s =>
    ⟨fun ⟨_, h⟩ => ⟨fun _ => s, (iUnion_const s).ge, fun _ => (hausdorffMeasure_of_dimH_lt h).trans_lt ENNReal.zero_lt_top⟩,
     fun ⟨h, _⟩ ⟨t, ht, hf⟩ => h.not_ge <| (dimH_mono ht).trans <| dimH_iUnion t ▸ iSup_le fun n => dimH_le_of_hausdorffMeasure_ne_top (hf n).ne⟩⟩
