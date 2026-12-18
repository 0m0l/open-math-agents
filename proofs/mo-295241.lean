import OMAStatements.S_mo_295241

open OMA.S_mo_295241

namespace OMA.P_mo_295241

def evalPath {Q : StarQuiver} {C : StarCat}
    (F : StarQuiverHom Q (forgetStarCat C)) :
    ∀ {a b : Q.V}, Path Q a b → C.Hom (F.onV a) (F.onV b)
  | _, _, .nil a => C.id (F.onV a)
  | _, _, .cons e p => C.comp (evalPath F p) (F.onE e)

theorem evalAppend {Q : StarQuiver} {C : StarCat}
    (F : StarQuiverHom Q (forgetStarCat C)) {a b c : Q.V}
    (p : Path Q a b) (q : Path Q b c) :
    evalPath F (Path.append p q) = C.comp (evalPath F q) (evalPath F p) := by
  induction p with
  | nil a => exact (C.comp_id _).symm
  | cons e p ih =>
    change C.comp (evalPath F (Path.append p q)) (F.onE e) = _
    rw [ih]
    exact C.comp_assoc _ _ _

theorem evalSingle {Q : StarQuiver} {C : StarCat}
    (F : StarQuiverHom Q (forgetStarCat C)) {a b : Q.V} (e : Q.E a b) :
    evalPath F (singlePath Q e) = F.onE e := C.id_comp _

theorem compCongr (C : StarCat) {a a' b b' c c' : C.Obj}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (g : C.Hom b c) (g' : C.Hom b' c')
    (f : C.Hom a b) (f' : C.Hom a' b')
    (hg : HEq g g') (hf : HEq f f') :
    HEq (C.comp g f) (C.comp g' f') := by
  cases ha; cases hb; cases hc; cases hg; cases hf; rfl

theorem idCongr (C : StarCat) {a b : C.Obj} (h : a = b) :
    HEq (C.id a) (C.id b) := by
  cases h
  rfl

theorem evalStar {Q : StarQuiver} {C : StarCat}
    (F : StarQuiverHom Q (forgetStarCat C)) {a b : Q.V} (p : Path Q a b) :
    HEq (evalPath F (Path.star p)) (C.starHom (evalPath F p)) := by
  induction p with
  | nil a =>
    change HEq (C.id (F.onV (Q.starV a))) (C.starHom (C.id (F.onV a)))
    exact (idCongr C (F.onV_star a)).trans (heq_of_eq (C.starHom_id _).symm)
  | @cons a b c e p ih =>
    change HEq (evalPath F (Path.append (Path.star p) (singlePath Q (Q.starE e))))
      (C.starHom (C.comp (evalPath F p) (F.onE e)))
    rw [evalAppend, evalSingle]
    exact (compCongr C (F.onV_star c) (F.onV_star b) (F.onV_star a)
      _ _ _ _ (F.onE_star e) ih).trans (heq_of_eq (C.starHom_comp _ _).symm)

def extend {Q : StarQuiver} {C : StarCat}
    (F : StarQuiverHom Q (forgetStarCat C)) : StarCatHom (freeStarCat Q) C where
  obj := F.onV
  map := evalPath F
  map_id := fun _ => rfl
  map_comp := fun g f => evalAppend F f g
  obj_star := F.onV_star
  map_star := evalStar F

theorem evalRestrict {Q : StarQuiver} {C : StarCat} (F : StarCatHom (freeStarCat Q) C)
    {a b : Q.V} (p : Path Q a b) :
    evalPath (restrictStarCatHom Q C F) p = F.map p := by
  induction p with
  | nil a => exact (F.map_id a).symm
  | cons e p ih =>
    change C.comp (evalPath (restrictStarCatHom Q C F) p) (F.map (singlePath Q e)) = _
    rw [ih]
    exact (F.map_comp p (singlePath Q e)).symm

theorem homExt {C D : StarCat} {F G : StarCatHom C D}
    (h : F.obj = G.obj) (hm : HEq (@F.map) (@G.map)) : F = G := by
  cases F; cases G; cases h; cases hm; rfl

theorem quiverExt {Q R : StarQuiver} {F G : StarQuiverHom Q R}
    (h : F.onV = G.onV) (hm : HEq (@F.onE) (@G.onE)) : F = G := by
  cases F; cases G; cases h; cases hm; rfl

def periodEquiv (C : Cat) : { S : StarCat // S.toCat = C } ≃ PeriodTwoContraFunctor C where
  toFun := fun ⟨S, h⟩ => by
    cases S with
    | mk D o oi m mi mc mm =>
      cases h
      exact ⟨o, oi, m, mi, mc, mm⟩
  invFun := fun F => ⟨{
    toCat := C
    starObj := F.mapObj
    starObj_starObj := F.mapObj_inv
    starHom := F.mapHom
    starHom_id := F.map_id
    starHom_comp := F.map_comp
    starHom_starHom := F.map_inv }, rfl⟩
  left_inv := by
    rintro ⟨⟨D, o, oi, m, mi, mc, mm⟩, h⟩
    cases h
    rfl
  right_inv := by
    intro F
    cases F
    rfl

def flipQuiver : StarQuiver where
  V := Bool
  E := fun _ _ => Unit
  starV := Bool.not
  starV_starV := by intro v; cases v <;> rfl
  starE := fun _ => ()
  starE_starE := by intro a b e; cases e; rfl

def daggerQuiver : StarQuiver where
  V := Unit
  E := fun _ _ => Bool
  starV := id
  starV_starV := fun _ => rfl
  starE := Bool.not
  starE_starE := by intro a b e; cases e <;> rfl

end OMA.P_mo_295241

open OMA.P_mo_295241

theorem OMA.solution : type_of% @OMA.S_mo_295241.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q C
    refine ⟨{
      toFun := restrictStarCatHom Q C
      invFun := extend
      left_inv := ?_
      right_inv := ?_ }, fun _ => rfl⟩
    · intro F
      refine homExt (F := extend (restrictStarCatHom Q C F)) (G := F) rfl ?_
      apply heq_of_eq
      funext a b p
      exact evalRestrict F p
    · intro F
      refine quiverExt (F := restrictStarCatHom Q C (extend F)) (G := F) rfl ?_
      apply heq_of_eq
      funext a b e
      exact evalSingle F e
  · intros
    rfl
  · intro C
    exact ⟨periodEquiv C⟩
  · intro Q
    rfl
  · intro C a
    rfl
  · refine ⟨flipQuiver, false, false, false, (), (), ?_, ?_, ?_, ?_⟩
    · intro h
      exact Bool.noConfusion (h false)
    · intro h
      exact Bool.noConfusion (h false)
    · intro h; exact Bool.noConfusion h
    · apply StarCat.starHom_comp
  · exact ⟨daggerQuiver, (), false, true, fun _ => rfl, fun _ => rfl, by intro h; exact Bool.noConfusion h, HEq.rfl⟩
