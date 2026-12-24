import OMAStatements.S_mo_255325
import Mathlib

open OMA.S_mo_255325

theorem OMA.solution : type_of% @OMA.S_mo_255325.main := by
  refine ⟨fun p q s t u ps qt qu us h => ⟨(injective_iff_map_eq_one u).2 fun a ha => congrArg Subtype.val (h.1 (a₁ := ⟨a, by simpa [ha] using (DFunLike.congr_fun qu a).symm⟩) (a₂ := 1) (Subtype.ext (by simpa using ha))), fun e => ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := h.2 ⟨e * (t (q e))⁻¹, by simp [← MonoidHom.comp_apply q t, qt]⟩
    exact ⟨k * s (q e), by simp only [map_mul, ← MonoidHom.comp_apply u s, us]; rw [show u k = _ from congrArg Subtype.val hk]; group⟩
  let H := MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)
  refine ⟨H, _, _, _, H.subtype, fun h => ?_⟩
  obtain ⟨z, hz⟩ := h.2 ⟨_, Subgroup.normalClosure_normal.conj_mem _ (Subgroup.le_normalClosure (MonoidHom.mem_range.2 ⟨⟨Equiv.swap 0 1, by decide⟩, rfl⟩)) (Equiv.swap 1 2)⟩
  obtain ⟨w, hw⟩ := (QuotientGroup.quotientKerEquivRange H.subtype z).2
  have : (comparison H.subtype z : Equiv.Perm (Fin 3)) ∈ H := hw ▸ w.2
  rw [hz] at this
  revert this
  decide
