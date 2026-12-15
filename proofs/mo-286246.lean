import OMAStatements.S_mo_286246
open OMA.S_mo_286246
-- One anonymous constructor: shear is bijective as Equiv.prodShear, the leaf derivative via HasDerivAt.congr_deriv,
-- and the bracket identity by simp with a fun_prop discharger for the deriv lemmas, then ring.
theorem OMA.solution : type_of% @OMA.S_mo_286246.main :=
  ⟨by unfold shear; fun_prop, (Equiv.prodShear (.refl _) fun x => .addRight (x^2)).bijective,
    fun _ _ _ => congrArg Prod.fst,
    fun c t => ((hasDerivAt_id t).prodMk ((hasDerivAt_pow 2 t).const_add c)).congr_deriv (by simp [anchor, leaf, shear]),
    fun c t => by simpa [leaf, shear, anchor] using (hasDerivAt_const t (1:ℝ)).prodMk ((hasDerivAt_id t).const_mul 2),
    fun _ _ ⟨_, h⟩ => h ▸ rfl,
    fun c t f g _ _ => ⟨by simp (disch := fun_prop) [push, anchor, leaf, shear, vbr, br]; ring, sub_self _⟩⟩
