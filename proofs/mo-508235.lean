import OMAStatements.S_mo_508235

-- Idea: P (f = h from all r-values) is fed to the conjunction as a lambda argument; the counting
-- parts reduce, after unfolding and f x = y iff x = f.symm y, to linear facts about f.symm k, f.symm m.
open OMA.S_mo_508235 Set

theorem OMA.solution : type_of% @OMA.S_mo_508235.main := by
  refine (fun P => ⟨fun f m k hkm => ⟨ncard_eq_two.2 ⟨m, f.symm m - f.symm k + m, ?_, ext fun x => ?_⟩,
    fun n hn => (ncard_le_ncard (t := {f.symm m - n}) fun x hx => ?_).trans_eq (by simp),
    sub_eq_zero.trans f.symm_apply_eq⟩, P, ⟨_, fun p _ => (Denumerable.eqv _).symm.surjective p,
    fun f h H => P f h fun m k hkm => by simpa [hkm] using H (Denumerable.eqv _ (m, k))⟩, fun f => ⟨0, ?_⟩⟩)
    fun f h H => Equiv.ext fun x => (by simpa [r, h.symm_apply_eq] using (H (f x + 1) (f x) (by omega)).symm) <;>
  simp [agrees, g, r, eq_ite_iff, ← Equiv.eq_symm_apply, infinite_univ] at * <;>
  have := f.symm.injective.ne hkm <;> omega
