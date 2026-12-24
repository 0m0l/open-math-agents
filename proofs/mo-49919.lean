import OMAStatements.S_mo_49919
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Yoneda

open OMA.S_mo_49919
open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.solution : type_of% @OMA.S_mo_49919.main := by
  intro C _ Z X Y u v f hf hc
  obtain ⟨hc⟩ := hc
  have hop : f.op ≫ u.op = f.op ≫ v.op := congrArg Quiver.Hom.op hf
  have hlim := (Cofork.isColimitOfπEquivIsLimitOp f f hf hop rfl) hc
  let F := @coyoneda C _
  have hcond : F.map f.op ≫ F.map u.op = F.map f.op ≫ F.map v.op := by
    simp only [← F.map_comp, hop]
  have hm : IsLimit (Fork.ofι (F.map f.op) hcond) :=
    isLimitForkMapOfIsLimit F hop hlim
  exact ⟨hcond, ⟨hm⟩, mono_of_isLimit_fork hm⟩
