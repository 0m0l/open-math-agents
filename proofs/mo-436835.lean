import OMAStatements.S_mo_436835

/-!
Source: https://mathoverflow.net/questions/436835
Credit: @Kay0k1

Constant commutative vertex algebra of dual numbers: the regular module projects to its residue module without a module section. Modules are encoded by the action of epsilon, (a,b) mapped to (0,a) on the regular module and zero on the residue field. This obstructs general semisimplicity, not a classification of tensor structures.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436835.main := by
  intro K _ N
  refine ⟨fun x => ⟨(x,0),rfl⟩, fun p => rfl, ?_⟩
  rintro ⟨s,hs,hn⟩
  have h := hn 1
  rw [map_zero] at h
  have e : (s 1).1 = 0 := congrArg Prod.snd h
  exact one_ne_zero ((hs 1).symm.trans e)
