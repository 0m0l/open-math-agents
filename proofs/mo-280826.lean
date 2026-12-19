import OMAStatements.S_mo_280826
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  intro F _ f hsep
  classical
  have : Fact ((f.map (algebraMap F f.SplittingField)).Splits) := ⟨Polynomial.SplittingField.splits f⟩
  have hinj := Polynomial.Gal.galActionHom_injective f f.SplittingField
  have h1 : Nat.card f.Gal ∣ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) := by
    have := Subgroup.card_subgroup_dvd_card (Polynomial.Gal.galActionHom f f.SplittingField).range
    rwa [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv.symm] at this
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := f.rootSet f.SplittingField),
    Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits f)] at h1
  exact h1
