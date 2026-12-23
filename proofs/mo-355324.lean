import OMAStatements.S_mo_355324
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_355324
universe u

variable {A : Type u} [SmallCategory A] [HasBinaryProducts A] {F : A ⥤ Type u}
private def act {X Y : A} (f : X ⟶ Y) : Q F X → Q F Y := Quot.map (Term.act f) (by intro a b h G p e; exact congrArg (G.map f) (h G p e))
private def R (F : A ⥤ Type u) : A ⥤ Type u where
 obj := Q F
 map := fun f => TypeCat.ofHom (act (F := F) f)
 map_id X := by ext x; induction x using Quot.ind with | _ a => apply Quot.sound; intro G p e; change G.map (𝟙 X) _ = _; rw [G.map_id]; rfl
 map_comp f g := by ext x; induction x using Quot.ind with | _ a => apply Quot.sound; intro G p e; change G.map (f ≫ g) _ = _; rw [G.map_comp]; rfl
private def unitMap (F : A ⥤ Type u) : F ⟶ R F where
 app := fun X => TypeCat.ofHom (fun x => Quot.mk (rel F X) (Term.gen x))
 naturality X Y f := by ext x; apply Quot.sound; intro G p e; exact ConcreteCategory.congr_hom (e.naturality f) x
private theorem pairlaw {G : A ⥤ Type u} (p : ProductModel G) (e : F ⟶ G) {X Y : A} (a : Term F X) (b : Term F Y) : (G.map prod.fst (eval p e (.pair a b)), G.map prod.snd (eval p e (.pair a b))) = (eval p e a, eval p e b) := (p X Y).surjective.hasRightInverse.choose_spec _
private theorem model (F : A ⥤ Type u) : ProductModel (R F) := by
 intro X Y
 constructor
 · intro x y
   induction x using Quot.ind with | _ a => _
   induction y using Quot.ind with | _ b => _
   intro h; apply Quot.sound; intro G p e; apply (p X Y).injective; apply Prod.ext
   · exact congrArg (Quot.lift (eval p e) (fun _ _ h => h G p e)) (congrArg Prod.fst h)
   · exact congrArg (Quot.lift (eval p e) (fun _ _ h => h G p e)) (congrArg Prod.snd h)
 · rintro ⟨x,y⟩
   induction x using Quot.ind
   rename_i a
   induction y using Quot.ind
   rename_i b
   refine ⟨Quot.mk _ (.pair a b), Prod.ext ?_ ?_⟩
   · apply Quot.sound; intro G p e; exact congrArg Prod.fst (pairlaw p e a b)
   · apply Quot.sound; intro G p e; exact congrArg Prod.snd (pairlaw p e a b)
theorem OMA.solution : type_of% @OMA.S_mo_355324.main := by
 intro A inst prods F
 refine ⟨R F, unitMap F, fun _ => Equiv.refl _, fun _ _ => rfl, model F, ?_⟩
 intro G p e
 let d : R F ⟶ G := { app := fun X => TypeCat.ofHom (Quot.lift (eval p e) (fun _ _ (h : rel F X _ _) => h G p e)), naturality := by intro X Y f; ext x; induction x using Quot.ind; rfl }
 refine ⟨d, ?_, ?_⟩
 · ext X x; rfl
 · intro c hc; ext X x; induction x using Quot.ind with | _ t => induction t with
   | gen x => exact ConcreteCategory.congr_hom (NatTrans.congr_app hc _) x
   | act f t ih => exact (ConcreteCategory.congr_hom (c.naturality f) (Quot.mk _ t)).trans (congrArg (G.map f) ih)
   | @pair U V a b ha hb =>
     apply (p _ _).injective
     apply Prod.ext
     · change (G.map prod.fst) ((c.app (U ⨯ V)) (Quot.mk _ (Term.pair a b))) = _
       have hn := ConcreteCategory.congr_hom (c.naturality (prod.fst : U ⨯ V ⟶ U)) (Quot.mk _ (Term.pair a b))
       have hs : Quot.mk (rel F U) (Term.act prod.fst (.pair a b)) = Quot.mk _ a := Quot.sound (fun H q j => congrArg Prod.fst (pairlaw q j a b))
       exact hn.symm.trans (((congrArg (c.app U) hs).trans ha).trans (congrArg Prod.fst (pairlaw p e a b)).symm)
     · change (G.map prod.snd) ((c.app (U ⨯ V)) (Quot.mk _ (Term.pair a b))) = _
       have hn := ConcreteCategory.congr_hom (c.naturality (prod.snd : U ⨯ V ⟶ V)) (Quot.mk _ (Term.pair a b))
       have hs : Quot.mk (rel F V) (Term.act prod.snd (.pair a b)) = Quot.mk _ b := Quot.sound (fun H q j => congrArg Prod.snd (pairlaw q j a b))
       exact hn.symm.trans (((congrArg (c.app V) hs).trans hb).trans (congrArg Prod.snd (pairlaw p e a b)).symm)
