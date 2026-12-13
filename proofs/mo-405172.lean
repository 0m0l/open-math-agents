import OMAStatements.S_mo_405172
import Mathlib
open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_405172.main := by
  intro V _ _ A _
  refine ⟨fun X Y P f hf => hf, ?_⟩
  intro T b hb
  let reg : OMA.S_mo_405172.Module A := ⟨A, MonObj.mul, MonObj.one_mul A, MonObj.mul_assoc A⟩
  let k : T ⟶ A := (ρ_ T).inv ≫ T ◁ MonObj.one ≫ b reg
  refine ⟨k, fun X => ?_, fun k' hk' => ?_⟩
  · have W := hb reg X X.obj X.act X.assoc_act
    change b reg ▷ X.obj ≫ X.act = (α_ T A X.obj).hom ≫ T ◁ X.act ≫ b X at W
    calc k ▷ X.obj ≫ X.act
        = (ρ_ T).inv ▷ X.obj ≫ (T ◁ MonObj.one) ▷ X.obj ≫ (b reg ▷ X.obj ≫ X.act) := by
          simp only [k, comp_whiskerRight, Category.assoc]
      _ = (ρ_ T).inv ▷ X.obj ≫ ((T ◁ MonObj.one) ▷ X.obj ≫ (α_ T A X.obj).hom) ≫ T ◁ X.act ≫ b X := by
          rw [W]; simp only [Category.assoc]
      _ = (ρ_ T).inv ▷ X.obj ≫ (α_ T _ X.obj).hom ≫ T ◁ (MonObj.one ▷ X.obj ≫ X.act) ≫ b X := by
          rw [associator_naturality_middle]; simp only [Category.assoc, whiskerLeft_comp]
      _ = b X := by
          rw [X.unit_act, ← Category.assoc, ← Category.assoc, Category.assoc ((ρ_ T).inv ▷ X.obj),
            triangle, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  · have h := hk' reg
    change k' ▷ A ≫ MonObj.mul = b reg at h
    show k' = (ρ_ T).inv ≫ T ◁ MonObj.one ≫ b reg
    rw [← h, whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]
