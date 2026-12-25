import OMAStatements.S_mo_500429

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_500429
open scoped DirectSum

namespace OMA.P_mo_500429

def concentrated (i : ℤ) : ModuleCat.{0} ℤ :=
  if i = 1 then ModuleCat.of ℤ ℤ else ModuleCat.of ℤ PUnit

lemma concentrated_subsingleton (i : ℤ) (hi : i ≠ 1) :
    Subsingleton (concentrated i) := by
  unfold concentrated
  rw [if_neg hi]
  exact inferInstanceAs (Subsingleton PUnit)

lemma shifted_hom_eq_zero (i : ℤ) (f : concentrated i ⟶ concentrated (i + 2)) :
    f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  by_cases hi : i = 1
  · have htarget := concentrated_subsingleton (i + 2) (by omega)
    exact htarget.elim _ _
  · have hsource := concentrated_subsingleton i hi
    rw [show x = 0 from hsource.elim _ _]
    simp

lemma graded_ext_eq_zero (a : GradedExt concentrated concentrated 0 2) : a = 0 := by
  apply Ext.addEquiv₀.injective
  rw [map_zero]
  apply NatTrans.ext
  funext i
  rw [NatTrans.app_zero]
  exact shifted_hom_eq_zero i.as _

lemma identity_ne_zero : 𝟙 (concentrated 1) ≠ 0 := by
  change 𝟙 (ModuleCat.of ℤ ℤ) ≠ 0
  intro h
  have he := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h
  exact one_ne_zero (by simpa only [ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.id_apply, LinearMap.zero_apply] using he)

end OMA.P_mo_500429

open OMA.P_mo_500429

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := by
  classical
  intro h
  obtain ⟨e⟩ := h ℤ concentrated concentrated 0 2
  let index : {ij : ℤ × ℤ // ij.1 + ij.2 = 2} := ⟨(1, 1), by norm_num⟩
  let component := fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = 2} =>
    Ext (concentrated ij.1.1) (concentrated ij.1.2) 0
  let a : component index := Ext.mk₀ (𝟙 (concentrated 1))
  have hv : DirectSum.of component index a = 0 := by
    simpa using congrArg e (graded_ext_eq_zero (e.symm (DirectSum.of component index a)))
  have ha : a = 0 :=
    DirectSum.of_injective (β := component) index (hv.trans (map_zero _).symm)
  exact identity_ne_zero ((Ext.mk₀_eq_zero_iff (𝟙 (concentrated 1))).mp ha)
