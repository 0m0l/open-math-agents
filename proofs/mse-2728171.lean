import OMAStatements.S_mse_2728171
import Mathlib

-- Problem: mse-2728171
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mse_2728171
open OMA.S_mse_2728171

variable {G : SmallGroupoid} {b : G.Obj} (p : ∀ x, G.Hom b x)

lemma cancel (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) (s : F.stalk x) :
    F.act (G.inv g) (F.act g s) = s := by
  rw [← F.act_comp, G.inv_comp, F.act_id]

lemma back (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y) (s : F.stalk y) :
    F.act g (F.act (G.inv g) s) = s := by
  rw [← F.act_comp, G.comp_inv, F.act_id]

def forward (F : GpdAction G) :
    GpdActionHom (indAction G b p (resAction G b F)) F where
  app x s := F.act (p x) s
  equivar := by
    intro x y g s
    change F.act (p y) (F.act (G.comp (G.inv (p y)) (G.comp g (p x))) s) = _
    erw [F.act_comp, back, F.act_comp]

def reverseMap (F : GpdAction G) :
    GpdActionHom F (indAction G b p (resAction G b F)) where
  app x s := F.act (G.inv (p x)) s
  equivar := by
    intro x y g s
    change _ = F.act (G.comp (G.inv (p y)) (G.comp g (p x))) (F.act (G.inv (p x)) s)
    rw [F.act_comp, F.act_comp, back]

variable {A B : GpdAction G}

def restrictMap (f : GpdActionHom A B) :
    GpdActionHom (resAction G b A) (resAction G b B) where
  app _ := f.app b
  equivar := fun g s => f.equivar g s

def extendMap (f : GpdActionHom (resAction G b A) (resAction G b B)) :
    GpdActionHom A B where
  app x s := (forward p B).app x (f.app () ((reverseMap p A).app x s))
  equivar := by
    intro x y g s
    erw [(reverseMap p A).equivar, ← (forward p B).equivar]
    exact congrArg ((forward p B).app y)
      (f.equivar (x := ()) (y := ()) (G.comp (G.inv (p y)) (G.comp g (p x))) _)

lemma homEq {f g : GpdActionHom A B} (h : ∀ x s, f.app x s = g.app x s) : f = g := by
  cases f
  cases g
  congr
  exact funext fun x => funext (h x)

def pairG : SmallGroupoid where
  Obj := Bool
  Hom _ _ := Bool
  id _ := false
  comp h g := xor h g
  inv g := g
  id_comp := by intros x y g; cases g <;> rfl
  comp_id := by intros x y g; cases g <;> rfl
  comp_assoc := by intros w x y z h g f; cases h <;> cases g <;> cases f <;> rfl
  inv_comp := by intros x y g; cases g <;> rfl
  comp_inv := by intros x y g; cases g <;> rfl

def regular : GpdAction pairG where
  stalk _ := Bool
  act g s := xor g s
  act_id := by intro x s; cases s <;> rfl
  act_comp := by intro x y z h g s; cases h <;> cases g <;> cases s <;> rfl

def splitAct : GpdAction pairG where
  stalk _ := Bool
  act _ s := s
  act_id := by intros; rfl
  act_comp := by intros; rfl

end OMA.Aux_mse_2728171

open OMA.S_mse_2728171 OMA.Aux_mse_2728171

theorem OMA.solution : type_of% @OMA.S_mse_2728171.main := by
  refine ⟨fun G F _ _ g => ⟨cancel F g, back F g⟩, ?_, ?_, ?_⟩
  · intro G b p hp
    have hi : G.inv (p b) = G.id b := by
      rw [hp, ← G.comp_id (G.inv (G.id b)), G.inv_comp]
    refine ⟨?_, ?_, ?_⟩
    · intro S
      have loop (g : G.Hom b b) : G.comp (G.inv (p b)) (G.comp g (p b)) = g := by
        rw [hi, hp, G.id_comp, G.comp_id]
      refine ⟨⟨fun _ s => s, ?_⟩, ⟨fun _ s => s, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
      all_goals
        intro x y g s
        cases x
        cases y
        unfold resAction indAction
        dsimp only
        erw [loop]
    · intro F
      exact ⟨forward p F, reverseMap p F, fun x => cancel F (p x), fun x => back F (p x)⟩
    · intro A B
      refine ⟨restrictMap, extendMap p, ?_, ?_⟩
      · intro f
        apply homEq
        intro x s
        change B.act (p x) (f.app b (A.act (G.inv (p x)) s)) = _
        rw [f.equivar, back]
      · intro f
        apply homEq
        intro x s
        cases x
        change B.act (p b) (f.app () (A.act (G.inv (p b)) s)) = _
        erw [hi, hp, A.act_id, B.act_id]
  · intro G b S s
    let V := VertexGroup G b
    change (S.act (V.id ()) s = s) ∧ _
    refine ⟨S.act_id () s, ?_, ?_, ?_⟩
    · intro g h hg hh
      exact (S.act_comp (x := ()) (y := ()) (z := ()) g h s).trans
        ((congrArg (S.act (x := ()) (y := ()) g) hh).trans hg)
    · intro g hg
      exact (congrArg (S.act (x := ()) (y := ()) (G.inv g)) hg.symm).trans
        (cancel S (x := ()) (y := ()) g s)
    · intro g h
      refine iff_of_eq ?_
      change _ = (S.act (V.comp (V.inv (x := ()) (y := ()) h) g) s = s)
      erw [S.act_comp]
      apply propext
      constructor
      · intro e
        erw [e]
        exact cancel S h s
      · intro e
        exact (back S (x := ()) (y := ()) h (S.act g s)).symm.trans (congrArg (S.act (x := ()) (y := ()) h) e)
  · refine ⟨pairG, false, true, regular, splitAct, Bool.false_ne_true, ?_, ?_,
      ⟨false, true, Bool.false_ne_true, fun _ => rfl⟩, ?_⟩
    · intro a b
      exact ⟨xor a b, by cases a <;> cases b <;> rfl⟩
    · rintro g ⟨a, ha⟩
      cases g
      · rfl
      · cases a <;> contradiction
    · rintro ⟨f, _, hf⟩
      have e : f.app false true = f.app false false := f.equivar (x := false) (y := false) true false
      have h := hf false true
      erw [e, hf] at h
      exact Bool.false_ne_true h
