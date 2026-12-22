import OMAStatements.S_mo_432572

namespace OMA.S_mo_432572

/-! ### Helper Lemmas for `LexCat` and `LexFunctor` -/

private theorem prodPair_proj1 (C : LexCat) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj1 C X Y) = p :=
  C.pbLift_proj1 (C.toTerm X) (C.toTerm Y) p q (C.toTerm_unique _ _)

private theorem prodPair_proj2 (C : LexCat) {W X Y : C.toCat.Obj}
    (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp (prodPair C p q) (prodProj2 C X Y) = q :=
  C.pbLift_proj2 (C.toTerm X) (C.toTerm Y) p q (C.toTerm_unique _ _)

private theorem prodPair_unique (C : LexCat) {W X Y : C.toCat.Obj}
    (u v : C.toCat.Hom W (binProd C X Y))
    (h1 : C.toCat.comp u (prodProj1 C X Y) = C.toCat.comp v (prodProj1 C X Y))
    (h2 : C.toCat.comp u (prodProj2 C X Y) = C.toCat.comp v (prodProj2 C X Y)) :
    u = v :=
  C.pbLift_unique (C.toTerm X) (C.toTerm Y) u v h1 h2

private theorem comp_prodPair (C : LexCat) {V W X Y : C.toCat.Obj}
    (h : C.toCat.Hom V W) (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    C.toCat.comp h (prodPair C p q) = prodPair C (C.toCat.comp h p) (C.toCat.comp h q) := by
  apply prodPair_unique C
  · rw [C.toCat.comp_assoc, prodPair_proj1, prodPair_proj1]
  · rw [C.toCat.comp_assoc, prodPair_proj2, prodPair_proj2]

private theorem lex_comp_toTerm {C D : LexCat} (F : LexFunctor C D)
    {W : D.toCat.Obj} {X Y : C.toCat.Obj}
    (p : D.toCat.Hom W (F.obj X)) (q : D.toCat.Hom W (F.obj Y)) :
    D.toCat.comp p (F.map (C.toTerm X)) = D.toCat.comp q (F.map (C.toTerm Y)) := by
  have h1 : D.toCat.comp (D.toCat.comp p (F.map (C.toTerm X))) F.presTerm.hom =
      D.toCat.comp (D.toCat.comp q (F.map (C.toTerm Y))) F.presTerm.hom :=
    D.toTerm_unique _ _
  have h2 := congrArg (fun u => D.toCat.comp u F.presTerm.inv) h1
  rw [D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right,
    D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right] at h2
  exact h2

/-- Canonical isomorphism `F X × F Y ≅ F (X × Y)` for a `LexFunctor`. -/
private def lexProdIso {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    CatIso D.toCat (binProd D (F.obj X) (F.obj Y)) (F.obj (binProd C X Y)) where
  hom := F.presPbLift (C.toTerm X) (C.toTerm Y)
    (prodProj1 D (F.obj X) (F.obj Y)) (prodProj2 D (F.obj X) (F.obj Y))
    (lex_comp_toTerm F _ _)
  inv := prodPair D (F.map (prodProj1 C X Y)) (F.map (prodProj2 C X Y))
  hom_inv := by
    apply prodPair_unique D
    · rw [D.toCat.comp_assoc, prodPair_proj1, F.presPbLift_proj1, D.toCat.id_left]
    · rw [D.toCat.comp_assoc, prodPair_proj2, F.presPbLift_proj2, D.toCat.id_left]
  inv_hom := by
    apply F.presPbLift_unique (C.toTerm X) (C.toTerm Y)
    · rw [D.toCat.comp_assoc, F.presPbLift_proj1, prodPair_proj1, D.toCat.id_left]
    · rw [D.toCat.comp_assoc, F.presPbLift_proj2, prodPair_proj2, D.toCat.id_left]

private theorem lexProdIso_hom_proj1 {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    D.toCat.comp (lexProdIso F X Y).hom (F.map (prodProj1 C X Y)) = prodProj1 D (F.obj X) (F.obj Y) :=
  F.presPbLift_proj1 _ _ _ _ _

private theorem lexProdIso_hom_proj2 {C D : LexCat} (F : LexFunctor C D) (X Y : C.toCat.Obj) :
    D.toCat.comp (lexProdIso F X Y).hom (F.map (prodProj2 C X Y)) = prodProj2 D (F.obj X) (F.obj Y) :=
  F.presPbLift_proj2 _ _ _ _ _

private theorem comp_lexProdIso_hom {C D : LexCat} (F : LexFunctor C D)
    {W : D.toCat.Obj} {X Y : C.toCat.Obj}
    (p : D.toCat.Hom W (F.obj X)) (q : D.toCat.Hom W (F.obj Y)) :
    D.toCat.comp (prodPair D p q) (lexProdIso F X Y).hom =
      F.presPbLift (C.toTerm X) (C.toTerm Y) p q (lex_comp_toTerm F p q) := by
  apply F.presPbLift_unique (C.toTerm X) (C.toTerm Y)
  · rw [D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1, F.presPbLift_proj1]
  · rw [D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2, F.presPbLift_proj2]

private theorem lex_map_prodPair {C D : LexCat} (F : LexFunctor C D)
    {W X Y : C.toCat.Obj} (p : C.toCat.Hom W X) (q : C.toCat.Hom W Y) :
    F.map (prodPair C p q) =
      D.toCat.comp (prodPair D (F.map p) (F.map q)) (lexProdIso F X Y).hom := by
  apply F.presPbLift_unique (C.toTerm X) (C.toTerm Y)
  · rw [← F.map_comp, prodPair_proj1, D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
  · rw [← F.map_comp, prodPair_proj2, D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]

private theorem lex_toTerm_eq {C D : LexCat} (F : LexFunctor C D) (X : C.toCat.Obj) :
    D.toCat.comp (D.toTerm (F.obj X)) F.presTerm.inv = F.map (C.toTerm X) := by
  have h : D.toCat.comp (D.toCat.comp (D.toTerm (F.obj X)) F.presTerm.inv) F.presTerm.hom =
      D.toCat.comp (F.map (C.toTerm X)) F.presTerm.hom := D.toTerm_unique _ _
  have h2 := congrArg (fun u => D.toCat.comp u F.presTerm.inv) h
  rw [D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right,
    D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right] at h2
  exact h2

/-- Pushforward of an internal abelian group object along any `LexFunctor`. -/
private def lexFunctorAb {C D : LexCat} (F : LexFunctor C D) (E : AbGroupObj C) : AbGroupObj D where
  carrier := F.obj E.carrier
  zero := D.toCat.comp F.presTerm.inv (F.map E.zero)
  add := D.toCat.comp (lexProdIso F E.carrier E.carrier).hom (F.map E.add)
  inv := F.map E.inv
  add_assoc := by
    let X := E.carrier
    let XX := binProd C X X
    let FX := F.obj X
    let FXX := binProd D FX FX
    let p3 := lexProdIso F XX X
    let p2 := lexProdIso F X X
    let α : D.toCat.Hom (binProd D FXX FX) (F.obj (binProd C XX X)) :=
      D.toCat.comp (prodMap D p2.hom (D.toCat.id FX)) p3.hom
    have hL : D.toCat.comp
        (prodPair D (D.toCat.comp (prodProj1 D FXX FX) (D.toCat.comp p2.hom (F.map E.add))) (prodProj2 D FXX FX))
        p2.hom =
      D.toCat.comp α
        (F.map (prodPair C (C.toCat.comp (prodProj1 C XX X) E.add) (prodProj2 C XX X))) := by
      apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
        rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp, ← D.toCat.comp_assoc]
        rw [D.toCat.comp_assoc (prodMap D p2.hom (D.toCat.id FX)), ← D.toCat.comp_assoc p3.hom,
          lexProdIso_hom_proj1, ← D.toCat.comp_assoc, prodPair_proj1, D.toCat.comp_assoc]
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]
        rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2]
        rw [D.toCat.comp_assoc (prodMap D p2.hom (D.toCat.id FX)), lexProdIso_hom_proj2, prodPair_proj2]
        rw [D.toCat.id_right]
    have hR : D.toCat.comp
        (prodPair D
          (D.toCat.comp (prodProj1 D FXX FX) (prodProj1 D FX FX))
          (D.toCat.comp
            (prodPair D
              (D.toCat.comp (prodProj1 D FXX FX) (prodProj2 D FX FX))
              (prodProj2 D FXX FX))
            (D.toCat.comp p2.hom (F.map E.add))))
        p2.hom =
      D.toCat.comp α
        (F.map (prodPair C
          (C.toCat.comp (prodProj1 C XX X) (prodProj1 C X X))
          (C.toCat.comp
            (prodPair C
              (C.toCat.comp (prodProj1 C XX X) (prodProj2 C X X))
              (prodProj2 C XX X))
            E.add))) := by
      apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
        rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp, ← D.toCat.comp_assoc]
        rw [D.toCat.comp_assoc (prodMap D p2.hom (D.toCat.id FX)), lexProdIso_hom_proj1, prodPair_proj1]
        rw [D.toCat.comp_assoc, lexProdIso_hom_proj1]
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]
        rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2, F.map_comp, ← D.toCat.comp_assoc, ← D.toCat.comp_assoc]
        congr 1
        apply F.presPbLift_unique (C.toTerm X) (C.toTerm X)
        · rw [D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
          rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp, ← D.toCat.comp_assoc]
          rw [D.toCat.comp_assoc (prodMap D p2.hom (D.toCat.id FX)),
            lexProdIso_hom_proj1, prodPair_proj1, D.toCat.comp_assoc, lexProdIso_hom_proj2]
        · rw [D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]
          rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2]
          rw [D.toCat.comp_assoc (prodMap D p2.hom (D.toCat.id FX)), lexProdIso_hom_proj2, prodPair_proj2]
          rw [D.toCat.id_right]
    rw [← D.toCat.comp_assoc, hL, D.toCat.comp_assoc, ← F.map_comp, E.add_assoc, F.map_comp, ← D.toCat.comp_assoc, ← hR, D.toCat.comp_assoc]
  add_zero_left := by
    have h := congrArg F.map E.add_zero_left
    rw [F.map_comp, F.map_id, lex_map_prodPair, F.map_comp, ← lex_toTerm_eq F E.carrier,
      D.toCat.comp_assoc (D.toTerm (F.obj E.carrier)), F.map_id] at h
    rw [← D.toCat.comp_assoc]
    exact h
  add_zero_right := by
    have h := congrArg F.map E.add_zero_right
    rw [F.map_comp, F.map_id, lex_map_prodPair, F.map_comp, ← lex_toTerm_eq F E.carrier,
      D.toCat.comp_assoc (D.toTerm (F.obj E.carrier)), F.map_id] at h
    rw [← D.toCat.comp_assoc]
    exact h
  add_inv_left := by
    have h := congrArg F.map E.add_inv_left
    rw [F.map_comp, F.map_comp, lex_map_prodPair, F.map_id, ← lex_toTerm_eq F E.carrier,
      D.toCat.comp_assoc (D.toTerm (F.obj E.carrier))] at h
    rw [← D.toCat.comp_assoc]
    exact h
  add_comm := by
    have h := congrArg F.map E.add_comm
    rw [F.map_comp, lex_map_prodPair] at h
    have hswap : D.toCat.comp (prodPair D (prodProj2 D (F.obj E.carrier) (F.obj E.carrier))
        (prodProj1 D (F.obj E.carrier) (F.obj E.carrier))) (lexProdIso F E.carrier E.carrier).hom =
      D.toCat.comp (lexProdIso F E.carrier E.carrier).hom
        (D.toCat.comp (prodPair D (F.map (prodProj2 C E.carrier E.carrier))
          (F.map (prodProj1 C E.carrier E.carrier))) (lexProdIso F E.carrier E.carrier).hom) := by
      apply F.presPbLift_unique (C.toTerm E.carrier) (C.toTerm E.carrier)
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
        rw [D.toCat.comp_assoc, D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1, lexProdIso_hom_proj2]
      · rw [D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]
        rw [D.toCat.comp_assoc, D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2, lexProdIso_hom_proj1]
    rw [← D.toCat.comp_assoc, hswap, D.toCat.comp_assoc, h]

private def lexFunctorAbHom {C D : LexCat} (F : LexFunctor C D)
    {E₁ E₂ : AbGroupObj C} (φ : AbGroupHom E₁ E₂) :
    AbGroupHom (lexFunctorAb F E₁) (lexFunctorAb F E₂) where
  hom := F.map φ.hom
  map_zero := by
    dsimp only [lexFunctorAb]
    rw [D.toCat.comp_assoc, ← F.map_comp, φ.map_zero]
  map_add := by
    dsimp only [lexFunctorAb]
    rw [D.toCat.comp_assoc, ← F.map_comp, φ.map_add, F.map_comp, ← D.toCat.comp_assoc, ← D.toCat.comp_assoc]
    congr 1
    apply F.presPbLift_unique (C.toTerm E₂.carrier) (C.toTerm E₂.carrier)
    · rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj1, F.map_comp, ← D.toCat.comp_assoc,
        lexProdIso_hom_proj1, D.toCat.comp_assoc, lexProdIso_hom_proj1, prodPair_proj1]
    · rw [D.toCat.comp_assoc, ← F.map_comp, prodPair_proj2, F.map_comp, ← D.toCat.comp_assoc,
        lexProdIso_hom_proj2, D.toCat.comp_assoc, lexProdIso_hom_proj2, prodPair_proj2]
  map_inv := by
    dsimp only [lexFunctorAb]
    rw [← F.map_comp, φ.map_inv, F.map_comp]

private def lexFunctorAbIso {C D : LexCat} (F : LexFunctor C D)
    {E₁ E₂ : AbGroupObj C} (e : AbGroupIso E₁ E₂) :
    AbGroupIso (lexFunctorAb F E₁) (lexFunctorAb F E₂) where
  toHom := lexFunctorAbHom F e.toHom
  invHom := lexFunctorAbHom F e.invHom
  left_inv := by
    dsimp only [lexFunctorAbHom, lexFunctorAb]
    rw [← F.map_comp, e.left_inv, F.map_id]
  right_inv := by
    dsimp only [lexFunctorAbHom, lexFunctorAb]
    rw [← F.map_comp, e.right_inv, F.map_id]

private def lexFunctorZeroIso {C D : LexCat} (F : LexFunctor C D) :
    AbGroupIso (lexFunctorAb F (ZeroAbGroup C)) (ZeroAbGroup D) where
  toHom :=
    { hom := F.presTerm.hom
      map_zero := D.toTerm_unique _ _
      map_add := D.toTerm_unique _ _
      map_inv := D.toTerm_unique _ _ }
  invHom :=
    { hom := F.presTerm.inv
      map_zero := by
        dsimp only [lexFunctorAb, ZeroAbGroup]
        rw [D.toCat.id_left, F.map_id, D.toCat.id_right]
      map_add := by
        dsimp only [lexFunctorAb, ZeroAbGroup]
        have h : D.toCat.comp (D.toCat.comp (D.toTerm (binProd D D.term D.term)) F.presTerm.inv) F.presTerm.hom =
            D.toCat.comp (D.toCat.comp (prodMap D F.presTerm.inv F.presTerm.inv)
              (D.toCat.comp (lexProdIso F C.term C.term).hom (F.map (C.toTerm (binProd C C.term C.term)))))
              F.presTerm.hom := D.toTerm_unique _ _
        have h2 := congrArg (fun u => D.toCat.comp u F.presTerm.inv) h
        rw [D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right,
          D.toCat.comp_assoc, F.presTerm.hom_inv, D.toCat.id_right] at h2
        exact h2
      map_inv := by
        dsimp only [lexFunctorAb, ZeroAbGroup]
        rw [D.toCat.id_left, F.map_id, D.toCat.id_right] }
  left_inv := F.presTerm.hom_inv
  right_inv := F.presTerm.inv_hom

/-! ### Part 1a: Slice Pushforward `LexFunctor` -/

private def sliceLexFunctor {C D : LexCat} (F : LexFunctor C D) (B : C.toCat.Obj) :
    LexFunctor (sliceLexCat C B) (sliceLexCat D (F.obj B)) where
  obj X := ⟨F.obj X.dom, F.map X.proj⟩
  map f := ⟨F.map f.hom, by rw [← F.map_comp, f.comm]⟩
  map_id X := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact F.map_id X.dom
  map_comp f g := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact F.map_comp f.hom g.hom
  presTerm :=
    { hom := ⟨D.toCat.id (F.obj B), by dsimp only [sliceLexCat]; rw [D.toCat.id_left, F.map_id]⟩
      inv := ⟨D.toCat.id (F.obj B), by dsimp only [sliceLexCat]; rw [D.toCat.id_left, F.map_id]⟩
      hom_inv := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact D.toCat.id_left _
      inv_hom := by dsimp only [sliceLexCat, sliceCat]; congr 1; exact D.toCat.id_left _ }
  presPbLift {X Y Z} f g {W} p q h :=
    ⟨F.presPbLift f.hom g.hom p.hom q.hom (congrArg SliceHom.hom h),
      (congrArg (D.toCat.comp _) (F.map_comp _ _)).trans
        ((D.toCat.comp_assoc _ _ _).symm.trans
          ((congrArg (fun k => D.toCat.comp k _) (F.presPbLift_proj1 _ _ _ _ _)).trans p.comm))⟩
  presPbLift_proj1 {X Y Z} f g {W} p q h := by
    cases p; dsimp only [sliceLexCat, sliceCat]; congr 1; exact F.presPbLift_proj1 _ _ _ _ _
  presPbLift_proj2 {X Y Z} f g {W} p q h := by
    cases q; dsimp only [sliceLexCat, sliceCat]; congr 1; exact F.presPbLift_proj2 _ _ _ _ _
  presPbLift_unique {X Y Z} f g {W} u v h1 h2 := by
    cases u with | mk uh uc =>
    cases v with | mk vh vc =>
    have h : uh = vh := F.presPbLift_unique f.hom g.hom uh vh
      (congrArg SliceHom.hom h1) (congrArg SliceHom.hom h2)
    subst h; rfl

/-! ### Part 1b: Base-Change Pullback `LexFunctor` -/

private theorem sliceHom_eq {C : Cat} {B : C.Obj} {X Y : SliceObj C B}
    {f g : SliceHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private def pullbackLexFunctor (C : LexCat) {A B : C.toCat.Obj} (f : C.toCat.Hom A B) :
    LexFunctor (sliceLexCat C B) (sliceLexCat C A) where
  obj X := ⟨C.pb X.proj f, C.pbProj2 X.proj f⟩
  map {X Y} u :=
    ⟨C.pbLift Y.proj f (C.toCat.comp (C.pbProj1 X.proj f) u.hom) (C.pbProj2 X.proj f)
      (by rw [C.toCat.comp_assoc, u.comm, C.pbComm]),
     C.pbLift_proj2 _ _ _ _ _⟩
  map_id X := by
    apply sliceHom_eq
    dsimp only [sliceLexCat, sliceCat]
    apply C.pbLift_unique X.proj f
    · exact (C.pbLift_proj1 _ _ _ _ _).trans ((C.toCat.id_right _).trans (C.toCat.id_left _).symm)
    · exact (C.pbLift_proj2 _ _ _ _ _).trans (C.toCat.id_left _).symm
  map_comp {X Y Z} u v := by
    apply sliceHom_eq
    dsimp only [sliceLexCat, sliceCat]
    apply C.pbLift_unique Z.proj f
    · exact (C.pbLift_proj1 _ _ _ _ _).trans ((C.toCat.comp_assoc _ _ _).symm.trans
        ((congrArg (fun k => C.toCat.comp k _) (C.pbLift_proj1 _ _ _ _ _).symm).trans
          ((C.toCat.comp_assoc _ _ _).trans
            ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _).symm).trans
              (C.toCat.comp_assoc _ _ _).symm))))
    · exact (C.pbLift_proj2 _ _ _ _ _).trans ((C.pbLift_proj2 _ _ _ _ _).symm.trans
        ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _).symm).trans
          (C.toCat.comp_assoc _ _ _).symm))
  presTerm :=
    { hom := ⟨C.pbProj2 (C.toCat.id B) f, C.toCat.id_right _⟩
      inv := ⟨C.pbLift (C.toCat.id B) f f (C.toCat.id A) ((C.toCat.id_right f).trans (C.toCat.id_left f).symm),
        C.pbLift_proj2 _ _ _ _ _⟩
      hom_inv := by
        apply sliceHom_eq
        dsimp only [sliceLexCat, sliceCat]
        apply C.pbLift_unique (C.toCat.id B) f
        · exact (C.toCat.comp_assoc _ _ _).trans
            ((congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans
              ((C.pbComm _ _).symm.trans ((C.toCat.id_right _).trans (C.toCat.id_left _).symm)))
        · exact (C.toCat.comp_assoc _ _ _).trans
            ((congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans
              ((C.toCat.id_right _).trans (C.toCat.id_left _).symm))
      inv_hom := by
        dsimp only [sliceLexCat, sliceCat]
        congr 1
        exact C.pbLift_proj2 _ _ _ _ _ }
  presPbLift {X Y Z} u v {W} p q h :=
    let p1 := C.toCat.comp p.hom (C.pbProj1 X.proj f)
    let q1 := C.toCat.comp q.hom (C.pbProj1 Y.proj f)
    have h1 : C.toCat.comp p1 u.hom = C.toCat.comp q1 v.hom := by
      have h' : C.toCat.comp p.hom (C.pbLift Z.proj f (C.toCat.comp (C.pbProj1 X.proj f) u.hom) (C.pbProj2 X.proj f) _) =
        C.toCat.comp q.hom (C.pbLift Z.proj f (C.toCat.comp (C.pbProj1 Y.proj f) v.hom) (C.pbProj2 Y.proj f) _) :=
        congrArg SliceHom.hom h
      have h'' := congrArg (fun k => C.toCat.comp k (C.pbProj1 Z.proj f)) h'
      dsimp only at h''
      rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbLift_proj1,
        ← C.toCat.comp_assoc, ← C.toCat.comp_assoc] at h''
      exact h''
    let m := C.pbLift u.hom v.hom p1 q1 h1
    ⟨C.pbLift (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f m W.proj (by
      rw [← C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbComm, ← C.toCat.comp_assoc, p.comm]),
     C.pbLift_proj2 _ _ _ _ _⟩
  presPbLift_proj1 {X Y Z} u v {W} p q h := by
    apply sliceHom_eq
    dsimp only [sliceLexCat, sliceCat]
    apply C.pbLift_unique X.proj f
    · refine (C.toCat.comp_assoc _ _ _).trans ?_
      refine (congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans ?_
      refine (C.toCat.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun k => C.toCat.comp k _) (C.pbLift_proj1 _ _ _ _ _)).trans ?_
      exact C.pbLift_proj1 _ _ _ _ _
    · refine (C.toCat.comp_assoc _ _ _).trans ?_
      refine (congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans ?_
      exact (C.pbLift_proj2 _ _ _ _ _).trans p.comm.symm
  presPbLift_proj2 {X Y Z} u v {W} p q h := by
    apply sliceHom_eq
    dsimp only [sliceLexCat, sliceCat]
    apply C.pbLift_unique Y.proj f
    · refine (C.toCat.comp_assoc _ _ _).trans ?_
      refine (congrArg (C.toCat.comp _) (C.pbLift_proj1 _ _ _ _ _)).trans ?_
      refine (C.toCat.comp_assoc _ _ _).symm.trans ?_
      refine (congrArg (fun k => C.toCat.comp k _) (C.pbLift_proj1 _ _ _ _ _)).trans ?_
      exact C.pbLift_proj2 _ _ _ _ _
    · refine (C.toCat.comp_assoc _ _ _).trans ?_
      refine (congrArg (C.toCat.comp _) (C.pbLift_proj2 _ _ _ _ _)).trans ?_
      exact (C.pbLift_proj2 _ _ _ _ _).trans q.comm.symm
  presPbLift_unique {X Y Z} u v {W} w₁ w₂ h1 h2 := by
    cases w₁ with | mk w1h w1c =>
    cases w₂ with | mk w2h w2c =>
    have h1' : C.toCat.comp (C.toCat.comp w1h (C.pbLift X.proj f (C.toCat.comp (C.pbProj1 ((sliceLexCat C B).pb u v).proj f) ((sliceLexCat C B).pbProj1 u v).hom) (C.pbProj2 ((sliceLexCat C B).pb u v).proj f) (by rw [C.toCat.comp_assoc, ((sliceLexCat C B).pbProj1 u v).comm, C.pbComm]))) (C.pbProj1 X.proj f) =
        C.toCat.comp (C.toCat.comp w2h (C.pbLift X.proj f (C.toCat.comp (C.pbProj1 ((sliceLexCat C B).pb u v).proj f) ((sliceLexCat C B).pbProj1 u v).hom) (C.pbProj2 ((sliceLexCat C B).pb u v).proj f) (by rw [C.toCat.comp_assoc, ((sliceLexCat C B).pbProj1 u v).comm, C.pbComm]))) (C.pbProj1 X.proj f) :=
      congrArg (fun k => C.toCat.comp k (C.pbProj1 X.proj f)) (congrArg SliceHom.hom h1)
    have h2' : C.toCat.comp (C.toCat.comp w1h (C.pbLift Y.proj f (C.toCat.comp (C.pbProj1 ((sliceLexCat C B).pb u v).proj f) ((sliceLexCat C B).pbProj2 u v).hom) (C.pbProj2 ((sliceLexCat C B).pb u v).proj f) (by rw [C.toCat.comp_assoc, ((sliceLexCat C B).pbProj2 u v).comm, C.pbComm]))) (C.pbProj1 Y.proj f) =
        C.toCat.comp (C.toCat.comp w2h (C.pbLift Y.proj f (C.toCat.comp (C.pbProj1 ((sliceLexCat C B).pb u v).proj f) ((sliceLexCat C B).pbProj2 u v).hom) (C.pbProj2 ((sliceLexCat C B).pb u v).proj f) (by rw [C.toCat.comp_assoc, ((sliceLexCat C B).pbProj2 u v).comm, C.pbComm]))) (C.pbProj1 Y.proj f) :=
      congrArg (fun k => C.toCat.comp k (C.pbProj1 Y.proj f)) (congrArg SliceHom.hom h2)
    rw [C.toCat.comp_assoc, C.pbLift_proj1, C.toCat.comp_assoc, C.pbLift_proj1,
      ← C.toCat.comp_assoc, ← C.toCat.comp_assoc] at h1' h2'
    have hm : C.toCat.comp w1h (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) =
        C.toCat.comp w2h (C.pbProj1 (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f) :=
      C.pbLift_unique u.hom v.hom _ _ h1' h2'
    have h : w1h = w2h := C.pbLift_unique (C.toCat.comp (C.pbProj1 u.hom v.hom) X.proj) f w1h w2h hm (w1c.trans w2c.symm)
    subst h; rfl

/-! ### Part 2: Groupoid Slice-Collapse Theorem -/

private theorem groupoidSlice_hom_unique (G : Groupoid) (M : G.toCat.Obj)
    {X Y : (groupoidSliceLexCat G M).toCat.Obj}
    (f g : (groupoidSliceLexCat G M).toCat.Hom X Y) : f = g := by
  cases f with | mk fh fc =>
  cases g with | mk gh gc =>
  have h1 : G.toCat.comp fh Y.proj = G.toCat.comp gh Y.proj := fc.trans gc.symm
  have h2 := congrArg (fun u => G.toCat.comp u (G.inv Y.proj)) h1
  rw [G.toCat.comp_assoc, G.toCat.comp_assoc, G.comp_inv_right, G.toCat.id_right, G.toCat.id_right] at h2
  subst h2; rfl

private theorem part2 (G : Groupoid) (M : G.toCat.Obj) (E : AbGroupObj (groupoidSliceLexCat G M)) :
    Nonempty (AbGroupIso E (ZeroAbGroup (groupoidSliceLexCat G M))) :=
  ⟨{ toHom :=
      { hom := (groupoidSliceLexCat G M).toTerm E.carrier
        map_zero := groupoidSlice_hom_unique G M _ _
        map_add := groupoidSlice_hom_unique G M _ _
        map_inv := groupoidSlice_hom_unique G M _ _ }
     invHom :=
      { hom := E.zero
        map_zero := groupoidSlice_hom_unique G M _ _
        map_add := groupoidSlice_hom_unique G M _ _
        map_inv := groupoidSlice_hom_unique G M _ _ }
     left_inv := groupoidSlice_hom_unique G M _ _
     right_inv := groupoidSlice_hom_unique G M _ _ }⟩

/-! ### Parts 3 & 4: Concrete `LexCat` (`Set` of Subtypes of `U`) and `Z_2`-Groupoid -/

private inductive U : Type
  | unit : U
  | b : Bool → U
  | prod : U → U → U

private def pbPred {X Y Z : U → Prop}
    (f : Subtype X → Subtype Z) (g : Subtype Y → Subtype Z) : U → Prop
  | U.prod a c => X a ∧ Y c ∧ ∀ (ha : X a) (hc : Y c), f ⟨a, ha⟩ = g ⟨c, hc⟩
  | _ => False

private def setLexCat : LexCat where
  toCat :=
    { Obj := U → Prop
      Hom := fun X Y => Subtype X → Subtype Y
      id := fun _ x => x
      comp := fun f g x => g (f x)
      id_left := fun _ => rfl
      id_right := fun _ => rfl
      comp_assoc := fun _ _ _ => rfl }
  term := fun u => u = U.unit
  toTerm := fun _ _ => ⟨U.unit, rfl⟩
  toTerm_unique := fun f g => by
    funext x
    apply Subtype.ext
    exact (f x).2.trans (g x).2.symm
  pb := fun f g => pbPred f g
  pbProj1 := fun _ _ ⟨u, hu⟩ =>
    match u, hu with
    | U.prod a _, hu => ⟨a, hu.1⟩
  pbProj2 := fun _ _ ⟨u, hu⟩ =>
    match u, hu with
    | U.prod _ c, hu => ⟨c, hu.2.1⟩
  pbComm := fun _ _ => by
    funext ⟨u, hu⟩
    match u, hu with
    | U.prod a c, hu => exact hu.2.2 hu.1 hu.2.1
  pbLift := fun _ _ p q h w =>
    ⟨U.prod (p w).1 (q w).1, (p w).2, (q w).2, fun _ _ => congrFun h w⟩
  pbLift_proj1 := fun _ _ _ _ _ => rfl
  pbLift_proj2 := fun _ _ _ _ _ => rfl
  pbLift_unique := fun _ _ u v h1 h2 => by
    funext w
    have hu := (u w).2
    have hv := (v w).2
    cases hwu : (u w).1 with
    | unit => rw [hwu] at hu; exact False.elim hu
    | b _ => rw [hwu] at hu; exact False.elim hu
    | prod a1 c1 =>
      cases hwv : (v w).1 with
      | unit => rw [hwv] at hv; exact False.elim hv
      | b _ => rw [hwv] at hv; exact False.elim hv
      | prod a2 c2 =>
        have ha : a1 = a2 := by
          have h1w := congrArg Subtype.val (congrFun h1 w)
          dsimp only at h1w
          generalize huw : u w = uw at hwu h1w
          generalize hvw : v w = vw at hwv h1w
          rcases uw with ⟨u1, hu1⟩; rcases vw with ⟨v1, hv1⟩
          dsimp only at hwu hwv; subst hwu; subst hwv
          exact h1w
        have hc : c1 = c2 := by
          have h2w := congrArg Subtype.val (congrFun h2 w)
          dsimp only at h2w
          generalize huw : u w = uw at hwu h2w
          generalize hvw : v w = vw at hwv h2w
          rcases uw with ⟨u1, hu1⟩; rcases vw with ⟨v1, hv1⟩
          dsimp only at hwu hwv; subst hwu; subst hwv
          exact h2w
        subst ha; subst hc
        exact Subtype.ext (hwu.trans hwv.symm)

private def boolPred : U → Prop
  | U.b _ => True
  | _ => False

private def boolAbGroup : BeckTangentFiber setLexCat setLexCat.term where
  carrier := ⟨boolPred, setLexCat.toTerm boolPred⟩
  zero := ⟨fun _ => ⟨U.b false, trivial⟩, setLexCat.toTerm_unique _ _⟩
  add := ⟨fun ⟨u, hu⟩ =>
    match u, hu with
    | U.prod (U.b x) (U.b y), _ => ⟨U.b (xor x y), trivial⟩
    | U.prod U.unit _, ⟨hx, _, _⟩ => False.elim hx
    | U.prod (U.prod _ _) _, ⟨hx, _, _⟩ => False.elim hx
    | U.prod (U.b _) U.unit, ⟨_, hy, _⟩ => False.elim hy
    | U.prod (U.b _) (U.prod _ _), ⟨_, hy, _⟩ => False.elim hy, rfl⟩
  inv := ⟨fun x => x, rfl⟩
  add_assoc := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨u, hu⟩
    match u, hu with
    | U.prod (U.prod (U.b x) (U.b y)) (U.b z), _ =>
      apply Subtype.ext; cases x <;> cases y <;> cases z <;> rfl
    | U.prod (U.prod U.unit _) _, ⟨⟨hx, _, _⟩, _, _⟩ => exact False.elim hx
    | U.prod (U.prod (U.prod _ _) _) _, ⟨⟨hx, _, _⟩, _, _⟩ => exact False.elim hx
    | U.prod (U.prod (U.b _) U.unit) _, ⟨⟨_, hy, _⟩, _, _⟩ => exact False.elim hy
    | U.prod (U.prod (U.b _) (U.prod _ _)) _, ⟨⟨_, hy, _⟩, _, _⟩ => exact False.elim hy
    | U.prod (U.prod (U.b _) (U.b _)) U.unit, ⟨_, hz, _⟩ => exact False.elim hz
    | U.prod (U.prod (U.b _) (U.b _)) (U.prod _ _), ⟨_, hz, _⟩ => exact False.elim hz
    | U.prod U.unit _, ⟨hxy, _, _⟩ => exact False.elim hxy
    | U.prod (U.b _) _, ⟨hxy, _, _⟩ => exact False.elim hxy
  add_zero_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨u, hu⟩
    match u, hu with
    | U.b x, _ => apply Subtype.ext; cases x <;> rfl
  add_zero_right := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨u, hu⟩
    match u, hu with
    | U.b x, _ => apply Subtype.ext; cases x <;> rfl
  add_inv_left := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨u, hu⟩
    match u, hu with
    | U.b x, _ => apply Subtype.ext; cases x <;> rfl
  add_comm := by
    dsimp only [sliceLexCat, sliceCat]
    congr 1
    funext ⟨u, hu⟩
    match u, hu with
    | U.prod (U.b x) (U.b y), _ =>
      apply Subtype.ext; cases x <;> cases y <;> rfl
    | U.prod U.unit _, ⟨hx, _, _⟩ => exact False.elim hx
    | U.prod (U.prod _ _) _, ⟨hx, _, _⟩ => exact False.elim hx
    | U.prod (U.b _) U.unit, ⟨_, hy, _⟩ => exact False.elim hy
    | U.prod (U.b _) (U.prod _ _), ⟨_, hy, _⟩ => exact False.elim hy

private theorem boolAbGroup_not_zero :
    ¬ Nonempty (AbGroupIso boolAbGroup (ZeroAbGroup (sliceLexCat setLexCat setLexCat.term))) := by
  rintro ⟨iso⟩
  have h1 : iso.toHom.hom.hom ⟨U.b false, trivial⟩ = iso.toHom.hom.hom ⟨U.b true, trivial⟩ := by
    apply Subtype.ext
    exact (iso.toHom.hom.hom ⟨U.b false, trivial⟩).2.trans (iso.toHom.hom.hom ⟨U.b true, trivial⟩).2.symm
  have h2 := congrArg iso.invHom.hom.hom h1
  have hl := congrArg SliceHom.hom iso.left_inv
  have hlf := congrFun hl ⟨U.b false, trivial⟩
  have hlt := congrFun hl ⟨U.b true, trivial⟩
  dsimp only [setLexCat, sliceLexCat, sliceCat] at hlf hlt
  rw [hlf, hlt] at h2
  exact Bool.noConfusion (U.b.inj (congrArg Subtype.val h2))

private def z2Groupoid : Groupoid where
  toCat :=
    { Obj := Unit
      Hom := fun _ _ => Bool
      id := fun _ => false
      comp := fun a b => xor a b
      id_left := fun a => by cases a <;> rfl
      id_right := fun a => by cases a <;> rfl
      comp_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl }
  inv := fun a => a
  comp_inv_right := fun a => by cases a <;> rfl
  comp_inv_left := fun a => by cases a <;> rfl

private theorem boolAbGroup_has_nonid_endo :
    ∃ σ : setLexCat.toCat.Hom boolAbGroup.carrier.dom boolAbGroup.carrier.dom,
      σ ≠ setLexCat.toCat.id boolAbGroup.carrier.dom := by
  refine ⟨fun ⟨u, hu⟩ => match u, hu with
    | U.b x, _ => ⟨U.b (!x), trivial⟩
    | U.unit, h => False.elim h
    | U.prod _ _, h => False.elim h, ?_⟩
  intro h
  have h0 := congrArg Subtype.val (congrFun h ⟨U.b false, trivial⟩)
  exact Bool.noConfusion (U.b.inj h0)

private theorem setLexCat_not_groupoid :
    ∃ (X Y : setLexCat.toCat.Obj) (h : setLexCat.toCat.Hom X Y),
      ¬ ∃ g : setLexCat.toCat.Hom Y X,
        setLexCat.toCat.comp h g = setLexCat.toCat.id X ∧
        setLexCat.toCat.comp g h = setLexCat.toCat.id Y := by
  refine ⟨boolPred, setLexCat.term, setLexCat.toTerm boolPred, ?_⟩
  rintro ⟨g, hg1, _⟩
  have h0 := congrFun hg1 ⟨U.b false, trivial⟩
  have h1 := congrFun hg1 ⟨U.b true, trivial⟩
  dsimp only [setLexCat] at h0 h1
  have heq : (⟨U.b false, trivial⟩ : Subtype boolPred) = ⟨U.b true, trivial⟩ :=
    h0.symm.trans h1
  exact Bool.noConfusion (U.b.inj (congrArg Subtype.val heq))

end OMA.S_mo_432572

theorem OMA.solution : type_of% @OMA.S_mo_432572.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C D F B
    refine ⟨OMA.S_mo_432572.lexFunctorAb (OMA.S_mo_432572.sliceLexFunctor F B),
      fun _ => rfl,
      ⟨OMA.S_mo_432572.lexFunctorZeroIso (OMA.S_mo_432572.sliceLexFunctor F B)⟩,
      fun _ _ ⟨e⟩ => ⟨OMA.S_mo_432572.lexFunctorAbIso (OMA.S_mo_432572.sliceLexFunctor F B) e⟩⟩
  · intro C A B f
    refine ⟨OMA.S_mo_432572.lexFunctorAb (OMA.S_mo_432572.pullbackLexFunctor C f),
      fun _ => rfl,
      ⟨OMA.S_mo_432572.lexFunctorZeroIso (OMA.S_mo_432572.pullbackLexFunctor C f)⟩,
      fun _ _ ⟨e⟩ => ⟨OMA.S_mo_432572.lexFunctorAbIso (OMA.S_mo_432572.pullbackLexFunctor C f) e⟩⟩
  · exact OMA.S_mo_432572.part2
  · refine ⟨OMA.S_mo_432572.setLexCat, OMA.S_mo_432572.z2Groupoid,
      ⟨(), true, Bool.noConfusion⟩,
      OMA.S_mo_432572.part2 OMA.S_mo_432572.z2Groupoid,
      ⟨OMA.S_mo_432572.boolAbGroup,
        OMA.S_mo_432572.boolAbGroup_has_nonid_endo,
        OMA.S_mo_432572.boolAbGroup_not_zero⟩⟩
  · exact ⟨OMA.S_mo_432572.setLexCat,
      OMA.S_mo_432572.setLexCat_not_groupoid,
      ⟨OMA.S_mo_432572.boolAbGroup, OMA.S_mo_432572.boolAbGroup_not_zero⟩⟩
