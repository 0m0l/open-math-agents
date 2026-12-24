import OMAStatements.S_mo_211876
import Mathlib

-- Problem: mo-211876
-- Upstream: https://mathoverflow.net/questions/211876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_211876
open OMA.S_mo_211876
variable {A C D : Strict2Cat}

lemma shift {X Y : A.Obj} {a b c d e : A.Hom1 X Y}
    (p : a = b) (q : c = d) (u : A.Hom2 a c) (v : A.Hom2 e d)
    (w : A.Hom2 b e) (h : cast2 p q u = A.vcomp v w) :
    cast2 rfl q u = A.vcomp v (cast2 p.symm rfl w) := by
  cases p
  exact h

lemma mapped {X Y : C.Obj} {a b c d : C.Hom1 X Y}
    (G : NormalOplaxFunctor C D) (p : a = b) (q : c = d) (u : C.Hom2 a c) :
    cast2 (congrArg G.map1 p) (congrArg G.map1 q) (G.map2 u) =
      G.map2 (cast2 p q u) := by
  cases p
  cases q
  rfl

def composite (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C D) :
    NormalBilaxFunctor A D (fun X => G.obj (F.obj X)) where
  map1 f := G.map1 (F.map1 f)
  map2 α := G.map2 (F.map2 α)
  map2_id f := by rw [F.map2_id, G.map2_id]
  map2_vcomp β α := by rw [F.map2_vcomp, G.map2_vcomp]
  map1_id X := by rw [F.map1_id, G.map1_id]
  bin g f := G.map1 (C.comp1 (F.map1 g) (F.map1 f))
  tern h g f := G.map1 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
  toOplax g f := G.oplaxComp (F.map1 g) (F.map1 f)
  toLax g f := G.map2 (F.laxComp g f)
  ternToLeftBin h g f := G.map2 (C.hcomp (F.laxComp h g) (C.id2 (F.map1 f)))
  ternToRightBin h g f := cast2
    (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
    (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.laxComp g f)))
  ternToLeftComp h g f := G.oplaxComp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)
  ternToRightComp h g f := cast2
    (congrArg G.map1 (C.assoc1 (F.map1 h) (F.map1 g) (F.map1 f))).symm rfl
    (G.oplaxComp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
  lax_square h g f := by
    apply shift
    rw [← G.map2_vcomp, ← G.map2_vcomp]
    exact (mapped G _ (congrArg F.map1 (A.assoc1 h g f)) _).trans
      (congrArg G.map2 (F.laxComp_assoc h g f))
  oplax_square h g f := by
    apply shift
    exact G.oplaxComp_assoc _ _ _

lemma castId {X Y : A.Obj} {a b : A.Hom1 X Y} (p : a = b) :
    cast2 p p (A.id2 a) = A.id2 b := by cases p; rfl

def laxId (A : Strict2Cat) : NormalLaxFunctor A A where
  obj X := X
  map1 f := f
  map2 α := α
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map1_id _ := rfl
  laxComp g f := A.id2 (A.comp1 g f)
  laxComp_nat _ _ := by rw [A.vcomp_id2, A.id2_vcomp]
  laxComp_assoc h g f := by
    rw [A.id2_vcomp, A.id2_vcomp, A.hcomp_id2, A.hcomp_id2]
    exact castId (A.assoc1 h g f)

def oplaxId (A : Strict2Cat) : NormalOplaxFunctor A A where
  obj X := X
  map1 f := f
  map2 α := α
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  map1_id _ := rfl
  oplaxComp g f := A.id2 (A.comp1 g f)
  oplaxComp_nat _ _ := by rw [A.vcomp_id2, A.id2_vcomp]
  oplaxComp_assoc h g f := by
    rw [A.vcomp_id2, A.vcomp_id2, A.hcomp_id2, A.hcomp_id2]
    exact castId (A.assoc1 h g f)

variable {F : NormalLaxFunctor A C} {G : NormalOplaxFunctor C A}

lemma twice {X Y : A.Obj} {a b c d e : A.Hom1 X Y}
    (p : a = b) (q : b = c) (r : d = e) (u : A.Hom2 a d) :
    cast2 q r (cast2 p rfl u) = cast2 (p.trans q) r u := by
  cases p
  rfl

def extractUnit (S : OpClivageAssignment F G) : BilaxUnitTrans F G where
  comp X := S.onObj (C.id1 (F.obj X))
  cell f := cast2 (S.pres_opclivage (F.map1 f)) rfl (S.onBase f)
  cell_id X := by rw [twice]; exact S.onBase_id X
  cell_bilax g f := S.onBase_comp g f

lemma injectUnit (S T : OpClivageAssignment F G)
    (h : extractUnit S = extractUnit T) : S = T := by
  have he := congrArg (fun U : BilaxUnitTrans F G => U.comp) h
  have ho : @S.onObj = @T.onObj := by
    funext X W k
    rw [S.pres_opclivage, T.pres_opclivage]
    exact congrArg (A.comp1 (G.map1 k)) (congrFun he X)
  cases S with
  | mk s p u i j =>
    cases T with
    | mk t q v l m =>
      change @s = @t at ho
      cases ho
      have huv : @u = @v := by
        funext X Y f
        have hc := (BilaxUnitTrans.mk.inj h).2
        have hh := congrFun (congrFun (congrFun (eq_of_heq hc) X) Y) f
        exact (show Function.Injective (fun z => cast2 (p (F.map1 f)) rfl
          (g₁ := A.comp1 (s (C.id1 (F.obj Y))) f) z) from by
            generalize p (F.map1 f) = e
            intro a b hab
            have hh' := congrArg (cast2 e.symm rfl) hab
            simp only [twice] at hh'
            exact hh') hh
      cases huv
      rfl

lemma realize (T : BilaxUnitTrans F G)
    (s : ∀ {X : A.Obj} {W : C.Obj}, C.Hom1 (F.obj X) W → A.Hom1 X (G.obj W))
    (p : ∀ {X : A.Obj} {W : C.Obj} (k : C.Hom1 (F.obj X) W),
      s k = A.comp1 (G.map1 k) (s (C.id1 (F.obj X))))
    (e : T.comp = fun X => s (C.id1 (F.obj X))) :
    ∃ S : OpClivageAssignment F G, extractUnit S = T := by
  cases T with
  | mk t u i j =>
    change t = _ at e
    subst t
    let S : OpClivageAssignment F G := {
      onObj := s
      pres_opclivage := p
      onBase := fun f => cast2 (p (F.map1 f)).symm rfl (u f)
      onBase_id := by
        intro X
        rw [twice]
        exact i X
      onBase_comp := by
        intro X Y Z g f
        simp only [twice]
        exact j g f }
    refine ⟨S, ?_⟩
    unfold extractUnit
    dsimp only [S]
    simp only [twice]
    rfl

lemma ontoUnit (T : BilaxUnitTrans F G) :
    ∃ S : OpClivageAssignment F G, extractUnit S = T := by
  have e (X : A.Obj) : T.comp X = A.comp1 (G.map1 (C.id1 (F.obj X))) (T.comp X) := by
    rw [G.map1_id, A.id1_comp1]
  apply realize T (fun {X _} k => A.comp1 (G.map1 k) (T.comp X))
  · intro X W k
    exact congrArg (A.comp1 (G.map1 k)) (e X)
  · exact funext e

end OMA.Aux_mo_211876

open OMA.S_mo_211876 OMA.Aux_mo_211876

theorem OMA.solution : type_of% @OMA.S_mo_211876.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A C F G
    exact ⟨composite F G, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩
  · intro A C F
    refine ⟨composite F (oplaxId C), fun _ _ _ => rfl, ?_⟩
    intro X Y Z g f
    exact ⟨rfl, rfl⟩
  · intro A C G
    refine ⟨composite (laxId A) G, fun _ _ _ => rfl, ?_⟩
    intro X Y Z g f
    exact ⟨rfl, G.map2_id (A.comp1 g f)⟩
  · intro A C F G
    let inv := fun T : BilaxUnitTrans F G => Classical.choose (ontoUnit T)
    have h (T : BilaxUnitTrans F G) : extractUnit (inv T) = T :=
      Classical.choose_spec (ontoUnit T)
    exact ⟨extractUnit, inv, fun S => injectUnit _ _ (h (extractUnit S)), h⟩
  · refine ⟨composite benchLax benchOplax, fun _ => rfl, fun _ _ => rfl,
      ?_, ?_, rfl, rfl, rfl⟩
    · intro h
      obtain ⟨e, _⟩ := @h () () () (1 : Nat) (1 : Nat)
      exact absurd (show (3 : Nat) = 4 from e) (by decide)
    · intro h
      obtain ⟨e, _⟩ := @h () () () (1 : Nat) (1 : Nat)
      exact absurd (show (3 : Nat) = 5 from e) (by decide)
