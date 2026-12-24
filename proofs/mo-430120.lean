import OMAStatements.S_mo_430120

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_430120.main := by
  intro Var Hom C X Y Y' f f' hf hf'
  obtain ⟨Z, g, g', hZ, hg, hg', heq⟩ :=
    C.common_domination f f' hf.1.1 hf.1.2 hf'.1 hf'.2
  let _ := C.cat X
  let _ := C.cat Y
  let _ := C.cat Y'
  let _ := C.cat Z
  have : IsIso (C.trace f) := (C.duality_iso_iff f).mp hf.2
  have : IsIso (C.trace g) := C.smooth_trace_iso g hZ hf.1.1 hg
  have : IsIso (C.trace g') := C.smooth_trace_iso g' hZ hf'.1 hg'
  have : IsIso (C.trace (C.comp f' g')) := by
    rw [← heq, C.trace_comp g f]
    infer_instance
  refine ⟨hf', (C.duality_iso_iff f').mpr ?_⟩
  have := IsIso.of_isIso_fac_left (C.trace_comp g' f').symm
  exact IsIso.of_isIso_comp_left ((C.Rpush f').map (C.trace g')) (C.trace f')
