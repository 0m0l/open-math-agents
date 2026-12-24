import OMAStatements.S_mo_159339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159339.main := by
  intro d hd C hC I t e
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => (e (t i)).val, fun i => ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩, ?_⟩
    intro a ha
    funext i
    exact (ZMod.val_natCast_of_lt (ha i).1).symm.trans (congrArg ZMod.val (ha i).2)
  · intro i b
    constructor
    · intro h
      refine ⟨b / d, ?_⟩
      rw [← h, ZMod.val_natCast, Nat.mod_add_div]
    · rintro ⟨k, rfl⟩
      simp
  · intro i
    have h := ZMod.addOrderOf_coe (e (t i)).val (NeZero.ne d)
    rw [ZMod.natCast_zmod_val, e.addOrderOf_eq] at h
    exact h
  · intro f
    obtain ⟨u, hu⟩ := (ZMod.AddAutEquivUnits d).symm.surjective (e.symm.trans f)
    refine ⟨u.toMul, fun x => ?_⟩
    have h := DFunLike.congr_fun hu (e x)
    change (u.toMul : ZMod d) * e x = f (e.symm (e x)) at h
    rw [e.symm_apply_apply] at h
    exact h.symm
