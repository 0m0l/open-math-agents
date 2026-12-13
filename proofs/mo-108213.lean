import OMAStatements.S_mo_108213
import Mathlib
open CategoryTheory MonoidalCategory OMA.S_mo_108213
universe u v
private inductive Gen {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : System C) : {A B : C} → (A ⟶ B) → Prop where
| arr {A B} (f : A ⟶ B) : S.arrows f → Gen S f
| cmp (X) : Gen S (S.compare X)
| id (A) : Gen S (𝟙 A)
| comp {A B E} {f : A ⟶ B} {g : B ⟶ E} : Gen S f → Gen S g → Gen S (f ≫ g)
| left (A) {B E} {g : B ⟶ E} : Gen S g → Gen S (A ◁ g)
| right {A B} {f : A ⟶ B} (E) : Gen S f → Gen S (f ▷ E)
private def Wg {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : System C) : MorphismProperty C := fun _ _ f => Gen S f
private instance {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : System C) : (Wg S).IsMonoidal where
 id_mem := Gen.id
 comp_mem := fun _ _ => Gen.comp
 whiskerLeft := fun A _ _ _ => Gen.left A
 whiskerRight := fun _ h E => Gen.right E h

theorem OMA.solution : type_of% @OMA.S_mo_108213.main := by
 intro C c m s S
 refine ⟨Wg S, inferInstance, fun _ _ f => Gen.arr f, Gen.cmp, ?_, ?_⟩
 · intro D d n t F fm
   constructor
   · intro h
     refine ⟨fun _ _ f hf => h f (Gen.arr f hf), fun X => ?_⟩
     have := h _ (Gen.cmp X)
     let e := Functor.Monoidal.μIso F X.val (S.partner X) ≪≫ asIso (F.map (S.compare X)) ≪≫ (Functor.Monoidal.εIso F).symm
     exact ⟨_, ⟨e⟩, ⟨(β_ _ _) ≪≫ e⟩⟩
   · rintro ⟨ha, ho⟩ A B f hf
     induction hf with
     | arr f h => exact ha f h
     | cmp X =>
       have h := ha _ (S.compatible X)
       rw [Functor.Monoidal.map_whiskerLeft] at h
       have h' := IsIso.of_isIso_comp_left (Functor.OplaxMonoidal.δ F X.val (X.val ⊗ S.partner X)) (F.obj X.val ◁ F.map (S.compare X) ≫ Functor.LaxMonoidal.μ F X.val (𝟙_ C))
       have := IsIso.of_isIso_comp_right (F.obj X.val ◁ F.map (S.compare X)) (Functor.LaxMonoidal.μ F X.val (𝟙_ C))
       obtain ⟨B, _, ⟨e⟩⟩ := ho X
       apply (NatIso.isIso_map_iff ((tensorLeftTensor B (F.obj X.val)).symm ≪≫ (tensoringLeft D).mapIso e ≪≫ leftUnitorNatIso D) _).mp
       change IsIso (B ◁ F.obj X.val ◁ F.map (S.compare X))
       infer_instance
     | id => rw [CategoryTheory.Functor.map_id]; infer_instance
     | comp => rw [Functor.map_comp]; infer_instance
     | left => rw [Functor.Monoidal.map_whiskerLeft]; infer_instance
     | right => rw [Functor.Monoidal.map_whiskerRight]; infer_instance
 · let W := Wg S
   let L := Localization.Monoidal.toMonoidalCategory W.Q W (Iso.refl _)
   refine ⟨_, inferInstance, inferInstance, L, inferInstance, ⟨inferInstance⟩, fun X => ?_⟩
   have := Localization.inverts L W _ (Gen.cmp X)
   let e := Functor.Monoidal.μIso L X.val (S.partner X) ≪≫ asIso (L.map (S.compare X)) ≪≫ (Functor.Monoidal.εIso L).symm
   exact ⟨_, ⟨e⟩, ⟨(Functor.Monoidal.μIso L _ _) ≪≫ L.mapIso (β_ _ _) ≪≫ (Functor.Monoidal.μIso L _ _).symm ≪≫ e⟩⟩
