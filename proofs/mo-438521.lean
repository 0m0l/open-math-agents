import OMAStatements.S_mo_438521

open OMA.S_mo_438521 Algebra.GrothendieckAddGroup

-- Matrix facts by entrywise simp; non-surjectivity: write a = of m - of s, push through restriction and use injectivity of of.
theorem OMA.solution : type_of% @OMA.S_mo_438521.main := by
  refine ⟨fun R _ _ => ?_, fun E => ⟨E.dim 0, ⟨E.tr 0, E.cocycle 0⟩, fun n ⟨b, _⟩ => by simpa using (b 0).finrank_eq⟩, fun h => ?_⟩
  · refine ⟨fun t => !![1, t; 0, 1], fun s t h => by simpa using congrFun (congrFun h 0) 1, fun s t => ?_, fun t => ?_,
      fun M => ?_⟩ <;> simp [← Matrix.ext_iff, Fin.forall_fin_two, sq, add_comm, Matrix.mul_apply, eq_comm] <;> tauto
  obtain ⟨a, ha⟩ := h (of (Pi.single 0 1))
  obtain ⟨⟨m, s⟩, hs : a + of s.1 = of m⟩ := (AddLocalization.addMonoidOf ⊤).surj a
  have r x : restriction (of x) = of (forgetRanks x) := DFunLike.congr_fun (lift.symm_apply_apply _) x
  apply_fun restriction at hs
  rw [map_add, ha, r, r, ← map_add] at hs
  have e := of_injective hs
  have := congrFun e 0
  have := congrFun e 1
  simp_all [forgetRanks, constant]
