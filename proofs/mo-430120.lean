import OMAStatements.S_mo_430120
import Mathlib

open CategoryTheory OMA.S_mo_430120

theorem OMA.solution : type_of% @OMA.S_mo_430120.main := by
  intro Var Hom C X Y Y' f f' hf hf'
  letI := C.cat X
  letI := C.cat Y
  letI := C.cat Y'
  refine ⟨hf', ?_⟩
  rw [C.duality_iso_iff f']
  have htf : IsIso (C.trace f) := (C.duality_iso_iff f).mp hf.2
  obtain ⟨Z, g, g', hZ, hg, hg', hcomm⟩ :=
    C.common_domination f f' hf.1.1 hf.1.2 hf'.1 hf'.2
  letI := C.cat Z
  have htg : IsIso (C.trace g) := C.smooth_trace_iso g hZ hf.1.1 hg
  have htg' : IsIso (C.trace g') := C.smooth_trace_iso g' hZ hf'.1 hg'
  have hcomp_fg : IsIso (C.trace (C.comp f g)) := by
    rw [C.trace_comp g f]
    infer_instance
  have hcomp_f'g' : IsIso (C.trace (C.comp f' g')) := hcomm ▸ hcomp_fg
  rw [C.trace_comp g' f'] at hcomp_f'g'
  have hmid : IsIso ((C.Rpush f').map (C.trace g') ≫ C.trace f') :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      ((C.Rpush_comp g' f').hom.app (C.ω Z))
      ((C.Rpush f').map (C.trace g') ≫ C.trace f')
      inferInstance hcomp_f'g'
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((C.Rpush f').map (C.trace g'))
    (C.trace f')
    inferInstance hmid
