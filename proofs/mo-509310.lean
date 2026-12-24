import OMAStatements.S_mo_509310
open OMA.S_mo_509310 TrivSqZeroExt DualNumber

-- The dual numbers over F2 have length 2. For any f : pt -> A and g : A -> pt, functoriality and the
-- normalisation give 1 = P (g.comp f) 1 = P g 2 = P g 1 + P g 1, impossible in the integers.
def A : Obj := @Obj.mk k[ε] _ _ (instFintypeProd k k) (fstHom k k k) fun x h => isNilpotent_iff_isNilpotent_fst.2 (by simp_all)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509310.main) := fun ⟨P, _, hc, hf⟩ => by
  obtain ⟨f, g⟩ : Hom pt A × Hom A pt := ⟨inlAlgHom k k k, A.aug⟩
  have := hf pt (g.comp f)
  rw [hc, AddMonoidHom.comp_apply, hf] at this
  change P g (1 + 1) = 1 at this
  rw [map_add] at this
  omega
