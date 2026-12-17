import OMAStatements.S_mo_15229
import Mathlib
open OMA.S_mo_15229 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_15229.main := by
  intro B _ i j h p hi hj hp
  obtain ⟨f, hu, hv⟩ := h (Matrix (Fin 2) (Fin 2) ℚ)ˣ
    ⟨⟨fun a => ⟨!![1, a.toAdd; 0, 1], !![1, -a.toAdd; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, Units.ext (by simp [one_fin_two])⟩, fun a b => Units.ext (by simp [add_comm])⟩
    ⟨⟨fun a => ⟨!![1, 0; a.toAdd, 1], !![1, 0; -a.toAdd, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, Units.ext (by simp [one_fin_two])⟩, fun a b => Units.ext (by simp)⟩
  have e := congrArg f (hp (a₁ := i (.ofAdd 1) * j (.ofAdd 1)) (a₂ := j (.ofAdd 1) * i (.ofAdd 1)) (by simp [hi, hj]))
  rw [map_mul, map_mul, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hu, hv] at e
  have := congrArg (fun x : (Matrix (Fin 2) (Fin 2) ℚ)ˣ => (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0) e
  norm_num at this
