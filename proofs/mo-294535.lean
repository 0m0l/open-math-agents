import OMAStatements.S_mo_294535
import Mathlib

open CategoryTheory CategoryTheory.Limits

universe w

noncomputable def LJ {C : Type w} [Category.{w} C] (J : GrothendieckTopology C) (X : Type w)
    [HasColimitsOfShape (Discrete X) (Sheaf J (Type w))] :
    (constantSheaf J (Type w)).obj X ≅ ∐ (fun _ : X => ⊤_ (Sheaf J (Type w))) := by
  have hT : IsTerminal ((Functor.const Cᵒᵖ).obj (PUnit.{w+1} : Type w)) :=
    IsTerminal.ofUniqueHom (fun F => { app := fun _ => Types.isTerminalPUnit.from _ })
      (fun F f => NatTrans.ext (funext fun c => Types.isTerminalPUnit.hom_ext _ _))
  let iX : X ≅ ∐ (fun _ : X => (PUnit.{w+1} : Type w)) :=
    (Equiv.sigmaPUnit X).symm.toIso ≪≫ (Types.coproductIso (fun _ : X => (PUnit.{w+1} : Type w))).symm
  let T : (constantSheaf J (Type w)).obj PUnit ≅ ⊤_ (Sheaf J (Type w)) :=
    (presheafToSheaf J (Type w)).mapIso (hT.uniqueUpToIso terminalIsTerminal) ≪≫
      PreservesTerminal.iso (presheafToSheaf J (Type w))
  exact (constantSheaf J (Type w)).mapIso iX ≪≫ PreservesCoproduct.iso (constantSheaf J (Type w)) _ ≪≫
    Sigma.mapIso (fun _ => T)

theorem T294 : ∀
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : Sheaf K (Type w) ⥤ Sheaf J (Type w))
    [F.IsLeftAdjoint] [PreservesFiniteLimits F] (X : Type w),
    Nonempty (F.obj ((constantSheaf K (Type w)).obj X) ≅
      (constantSheaf J (Type w)).obj X) := by
  intro C D _ _ J K F _ _ X
  haveI : HasColimitsOfShape (Discrete X) (Sheaf K (Type w)) := Sheaf.instHasColimitsOfShape
  haveI : HasColimitsOfShape (Discrete X) (Sheaf J (Type w)) := Sheaf.instHasColimitsOfShape
  exact ⟨F.mapIso (LJ K X) ≪≫ PreservesCoproduct.iso F _ ≪≫
    Sigma.mapIso (fun _ => PreservesTerminal.iso F) ≪≫ (LJ J X).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_294535.main := by
  intro C D _ _ J K F _ _ X
  exact T294 J K F X
