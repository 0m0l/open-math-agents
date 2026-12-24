import OMAStatements.S_mo_354009

open OMA.S_mo_354009
open CategoryTheory Limits

namespace OMA.P_mo_354009

lemma dim_coprod (X Y : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ (X ⨿ Y : FGModuleCat ℚ) =
      Module.finrank ℚ X + Module.finrank ℚ Y := by
  let F := forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  let e := (PreservesColimitPair.iso F X Y).symm ≪≫
    (biprod.isoCoprod (F.obj X) (F.obj Y)).symm ≪≫
    ModuleCat.biprodIsoProd (F.obj X) (F.obj Y)
  have he := e.toLinearEquiv.finrank_eq
  change Module.finrank ℚ (X ⨿ Y : FGModuleCat ℚ) =
    Module.finrank ℚ (X × Y) at he
  rw [he, Module.finrank_prod]

end OMA.P_mo_354009

open OMA.P_mo_354009

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354009.main) := by
  intro h
  let X : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let M := X ⨿ X
  let P : ObjectProperty (FGModuleCat.{0} ℚ) := fun V => Even (Module.finrank ℚ V)
  have hX : Module.finrank ℚ X = 1 := Module.finrank_self ℚ
  have hPM : P M := by
    change Even (Module.finrank ℚ (X ⨿ X : FGModuleCat ℚ))
    rw [dim_coprod, hX]
    decide
  have hp : IsAdditiveFullSubcategory P := by
    refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
    · intro V W e hv
      change Even (Module.finrank ℚ W)
      rw [← (FGModuleCat.isoToLinearEquiv e).finrank_eq]
      exact hv
    · let Z := FGModuleCat.of ℚ PUnit
      refine ⟨Z, IsZero.of_full_of_faithful_of_isZero
        (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) Z
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ PUnit)), ?_⟩
      change Even (Module.finrank ℚ PUnit)
      rw [Module.finrank_zero_of_subsingleton]
      decide
    · intro V W hv hw
      change Even (Module.finrank ℚ (V ⨿ W : FGModuleCat ℚ))
      rw [dim_coprod]
      exact Even.add hv hw
  have hx : addCat M X := by
    refine ⟨1, X, ⟨?_⟩⟩
    exact (coproductUniqueIso (fun _ : Fin 1 => M)).symm
  have hl := (h ℚ ℚ M).2
  have hle : addCat M ≤ P := @hl P ⟨hp, hPM⟩
  have bad := hle X hx
  change Even (Module.finrank ℚ X) at bad
  rw [hX] at bad
  exact (by decide : ¬ Even (1 : ℕ)) bad
