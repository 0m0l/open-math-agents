import OMAStatements.S_mo_324454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD hl hr
  refine ⟨fun x p hp0 hps n => ?_, fun hall ⟨a, b, hab⟩ hassoc => ?_⟩
  · induction n with
    | zero => rw [hps, hp0]
    | succ n ih => rw [hps, ih, hLD, ← hps n, ih]
  · have k x : x = one :=
      (hall x x (fun _ => x) rfl rfl fun _ => by simpa [hr, hl] using hassoc x one x).choose_spec
    exact hab ((k a).trans (k b).symm)
