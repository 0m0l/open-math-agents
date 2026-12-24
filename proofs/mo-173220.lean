import OMAStatements.S_mo_173220

namespace OMA.S_mo_173220

/-! ### Helper lemmas for CatIso and castHom -/

private def idIso (C : SmallCat) (x : C.Obj) : CatIso C x x where
  hom := C.id x
  inv := C.id x
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private def symmIso {C : SmallCat} {x y : C.Obj} (e : CatIso C x y) : CatIso C y x where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def compIso {C : SmallCat} {x y z : C.Obj} (e1 : CatIso C x y) (e2 : CatIso C y z) :
    CatIso C x z where
  hom := C.comp e1.hom e2.hom
  inv := C.comp e2.inv e1.inv
  hom_inv := by rw [C.comp_assoc, ← C.comp_assoc e2.hom, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by rw [C.comp_assoc, ← C.comp_assoc e1.inv, e1.inv_hom, C.id_comp, e2.inv_hom]

private def castIso {C : SmallCat} {x y : C.Obj} (h : x = y) : CatIso C x y where
  hom := castHom h
  inv := castHom h.symm
  hom_inv := by cases h; exact C.id_comp _
  inv_hom := by cases h; exact C.id_comp _

private def mapIso {C D : SmallCat} (F : CatFunctor C D) {x y : C.Obj} (e : CatIso C x y) :
    CatIso D (F.obj x) (F.obj y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

private theorem comp_castHom_castHom {C : SmallCat} {x y z : C.Obj} (h1 : x = y) (h2 : y = z) :
    C.comp (castHom h1) (castHom h2) = castHom (h1.trans h2) := by
  cases h1; cases h2; exact C.id_comp _

private theorem map_castHom {C D : SmallCat} (F : CatFunctor C D) {x y : C.Obj} (h : x = y) :
    F.map (castHom h) = castHom (congrArg F.obj h) := by
  cases h; exact F.map_id _

private theorem nerveSimplex_ext {C : SmallCat} {n : Nat} {s t : NerveSimplex C n}
    (hv : ∀ i, s.vert i = t.vert i)
    (he : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      HEq (s.edge i j hij) (t.edge i j hij)) : s = t := by
  cases s with | mk v1 e1 _ _ =>
  cases t with | mk v2 e2 _ _ =>
  have hv' : v1 = v2 := funext hv
  subst hv'
  have he' : e1 = e2 := by
    funext i j hij
    exact eq_of_heq (he i j hij)
  subst he'
  rfl

/-! ### Part 1: IsJoyalEquiv (nerveMap F) ↔ IsEquivFunctor F -/

private def jHomotopyOfNatIso {C D : SmallCat} {F G : CatFunctor C D}
    (η : NatIso F G) : JHomotopy (nerveMap F) (nerveMap G) where
  homotopy :=
    { app := fun n p =>
        let s := p.1
        let t := p.2
        { vert := fun i =>
            match t.vert i with
            | false => F.obj (s.vert i)
            | true => G.obj (s.vert i)
          edge := fun i j hij => by
            cases hti : t.vert i <;> cases htj : t.vert j
            · exact F.map (s.edge i j hij)
            · exact D.comp (F.map (s.edge i j hij)) (η.app (s.vert j)).hom
            · exact D.comp (η.app (s.vert i)).inv (F.map (s.edge i j hij))
            · exact G.map (s.edge i j hij)
          edge_id := fun i => by
            dsimp only
            cases hti : t.vert i
            · dsimp only; rw [s.edge_id, F.map_id]
            · dsimp only; rw [s.edge_id, G.map_id]
          edge_comp := fun i j k hij hjk => by
            dsimp only
            cases hti : t.vert i <;> cases htj : t.vert j <;> cases htk : t.vert k
            · dsimp only; rw [← F.map_comp, s.edge_comp]
            · dsimp only; rw [← D.comp_assoc, ← F.map_comp, s.edge_comp]
            · dsimp only
              rw [D.comp_assoc, ← D.comp_assoc (η.app _).hom, (η.app _).hom_inv, D.id_comp,
                ← F.map_comp, s.edge_comp]
            · dsimp only
              rw [D.comp_assoc, ← η.naturality, ← D.comp_assoc, ← F.map_comp, s.edge_comp]
            · dsimp only
              rw [D.comp_assoc, ← F.map_comp, s.edge_comp]
            · dsimp only
              rw [D.comp_assoc, ← D.comp_assoc (F.map _), ← F.map_comp, s.edge_comp]
              rw [η.naturality, ← D.comp_assoc, (η.app _).inv_hom, D.id_comp]
            · dsimp only
              have hinv : D.comp (G.map (s.edge i j hij)) (η.app (s.vert j)).inv =
                  D.comp (η.app (s.vert i)).inv (F.map (s.edge i j hij)) := by
                calc
                  D.comp (G.map (s.edge i j hij)) (η.app (s.vert j)).inv
                      = D.comp (D.id _) (D.comp (G.map (s.edge i j hij)) (η.app (s.vert j)).inv) :=
                        (D.id_comp _).symm
                  _ = D.comp (D.comp (η.app (s.vert i)).inv (η.app (s.vert i)).hom)
                        (D.comp (G.map (s.edge i j hij)) (η.app (s.vert j)).inv) := by
                        rw [(η.app _).inv_hom]
                  _ = D.comp (η.app (s.vert i)).inv
                        (D.comp (D.comp (η.app (s.vert i)).hom (G.map (s.edge i j hij)))
                          (η.app (s.vert j)).inv) := by
                        rw [D.comp_assoc, D.comp_assoc]
                  _ = D.comp (η.app (s.vert i)).inv
                        (D.comp (D.comp (F.map (s.edge i j hij)) (η.app (s.vert j)).hom)
                          (η.app (s.vert j)).inv) := by
                        rw [← η.naturality]
                  _ = D.comp (η.app (s.vert i)).inv (F.map (s.edge i j hij)) := by
                        rw [D.comp_assoc, (η.app _).hom_inv, D.comp_id]
              rw [← D.comp_assoc, hinv, D.comp_assoc, ← F.map_comp, s.edge_comp]
            · dsimp only; rw [← G.map_comp, s.edge_comp] }
      naturality := fun f p => by
        cases p with | mk s t =>
        apply nerveSimplex_ext
        · intro i; rfl
        · intro i j hij
          exact HEq.rfl }
  at_false := fun n s => by
    apply nerveSimplex_ext
    · intro i; rfl
    · intro i j hij; exact HEq.rfl
  at_true := fun n s => by
    apply nerveSimplex_ext
    · intro i; rfl
    · intro i j hij; exact HEq.rfl

private def constSimplex {C : SmallCat} (x : C.Obj) (n : Nat) : NerveSimplex C n where
  vert _ := x
  edge _ _ _ := C.id x
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := C.id_comp (C.id x)

private def edgeSimplex {C : SmallCat} {x y : C.Obj} (f : C.Hom x y) : NerveSimplex C 1 where
  vert i := if i.val = 0 then x else y
  edge i j hij :=
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id y
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
  edge_id i := match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  edge_comp i j k hij hjk := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 => exact C.id_comp _
    | 0, 0, 1 => exact C.id_comp _
    | 0, 1, 1 => exact C.comp_id _
    | 1, 1, 1 => exact C.id_comp _
    | 1, 0, _ => exact absurd hij (Nat.not_succ_le_zero 0)
    | _, 1, 0 => exact absurd hjk (Nat.not_succ_le_zero 0)
    | _ + 2, _, _ | _, _ + 2, _ | _, _, _ + 2 => omega

private def triSimplex {C : SmallCat} {x y z : C.Obj} (f : C.Hom x y) (g : C.Hom y z) :
    NerveSimplex C 2 where
  vert i := match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z
  edge i j hij :=
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨0, _⟩, ⟨2, _⟩, _ => C.comp f g
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id y
    | ⟨1, _⟩, ⟨2, _⟩, _ => g
    | ⟨2, _⟩, ⟨2, _⟩, _ => C.id z
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 0)
    | ⟨2, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero 1)
    | ⟨2, _⟩, ⟨1, _⟩, h => absurd h (Nat.not_le.mpr (Nat.lt_succ_self 1))
  edge_id i := match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  edge_comp i j k hij hjk := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    match i, j, k with
    | 0, 0, 0 => exact C.id_comp _
    | 0, 0, 1 => exact C.id_comp _
    | 0, 0, 2 => exact C.id_comp _
    | 0, 1, 1 => exact C.comp_id _
    | 0, 1, 2 => rfl
    | 0, 2, 2 => exact C.comp_id _
    | 1, 1, 1 => exact C.id_comp _
    | 1, 1, 2 => exact C.id_comp _
    | 1, 2, 2 => exact C.comp_id _
    | 2, 2, 2 => exact C.id_comp _
    | 1, 0, _ => exact absurd hij (Nat.not_succ_le_zero 0)
    | 2, 0, _ => exact absurd hij (Nat.not_succ_le_zero 1)
    | 2, 1, _ => exact absurd hij (Nat.not_le.mpr (Nat.lt_succ_self 1))
    | _, 1, 0 => exact absurd hjk (Nat.not_succ_le_zero 0)
    | _, 2, 0 => exact absurd hjk (Nat.not_succ_le_zero 1)
    | _, 2, 1 => exact absurd hjk (Nat.not_le.mpr (Nat.lt_succ_self 1))
    | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

private def simplexConst0 (n : Nat) (k : Fin (n + 1)) : SimplexHom 0 n where
  toFun _ := k
  mono _ := Nat.le_refl _

private def simplexEdge (n : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) : SimplexHom 1 n where
  toFun i := if i.val = 0 then a else b
  mono {i j} hij := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => exact Nat.le_refl _
    | 0, 1 => exact hab
    | 1, 1 => exact Nat.le_refl _
    | 1, 0 => exact absurd hij (Nat.not_succ_le_zero 0)

private def simplexDegen0 : SimplexHom 1 0 where
  toFun _ := ⟨0, by omega⟩
  mono _ := Nat.le_refl _

private def functorOfSSetHom_obj {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D))
    (x : C.Obj) : D.Obj :=
  (φ.app 0 (constSimplex x 0)).vert ⟨0, by omega⟩

private theorem functorOfSSetHom_vert0 {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) :
    (φ.app 1 (edgeSimplex f)).vert ⟨0, by omega⟩ = functorOfSSetHom_obj φ x := by
  have h1 := φ.naturality (simplexConst0 1 ⟨0, by omega⟩) (edgeSimplex f)
  have h2 : (nerve C).map (simplexConst0 1 ⟨0, by omega⟩) (edgeSimplex f) = constSimplex x 0 := by
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl
    · intro i j hij; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl
  rw [h2] at h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1).symm

private theorem functorOfSSetHom_vert1 {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) :
    (φ.app 1 (edgeSimplex f)).vert ⟨1, by omega⟩ = functorOfSSetHom_obj φ y := by
  have h1 := φ.naturality (simplexConst0 1 ⟨1, by omega⟩) (edgeSimplex f)
  have h2 : (nerve C).map (simplexConst0 1 ⟨1, by omega⟩) (edgeSimplex f) = constSimplex y 0 := by
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl
    · intro i j hij; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl
  rw [h2] at h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1).symm

private def functorOfSSetHom_map {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D))
    {x y : C.Obj} (f : C.Hom x y) :
    D.Hom (functorOfSSetHom_obj φ x) (functorOfSSetHom_obj φ y) :=
  D.comp (castHom (functorOfSSetHom_vert0 φ f).symm)
    (D.comp ((φ.app 1 (edgeSimplex f)).edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      (castHom (functorOfSSetHom_vert1 φ f)))

private theorem tri_edge_comp_helper {D : SmallCat} {x y z : D.Obj} (T : NerveSimplex D 2)
    (s01 s12 s02 : NerveSimplex D 1)
    (e01 : s01 = (nerve D).map (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) T)
    (e12 : s12 = (nerve D).map (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) T)
    (e02 : s02 = (nerve D).map (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) T)
    (a0 : s01.vert ⟨0, by omega⟩ = x) (a1 : s01.vert ⟨1, by omega⟩ = y)
    (b0 : s12.vert ⟨0, by omega⟩ = y) (b1 : s12.vert ⟨1, by omega⟩ = z)
    (c0 : s02.vert ⟨0, by omega⟩ = x) (c1 : s02.vert ⟨1, by omega⟩ = z) :
    D.comp
      (D.comp (castHom a0.symm) (D.comp (s01.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom a1)))
      (D.comp (castHom b0.symm) (D.comp (s12.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom b1))) =
    D.comp (castHom c0.symm) (D.comp (s02.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom c1)) := by
  subst e01; subst e12; subst e02
  dsimp only [nerve, simplexEdge] at a0 a1 b0 b1 c0 c1 ⊢
  subst a0; subst a1; subst b1
  dsimp only [castHom]
  rw [D.id_comp, D.comp_id, D.id_comp, D.comp_id, D.id_comp, D.comp_id]
  exact T.edge_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 1) (Nat.le_succ 1)

private def functorOfSSetHom {C D : SmallCat} (φ : SSetHom (nerve C) (nerve D)) :
    CatFunctor C D where
  obj := functorOfSSetHom_obj φ
  map := functorOfSSetHom_map φ
  map_id x := by
    have h1 := φ.naturality simplexDegen0 (constSimplex x 0)
    have h2 : (nerve C).map simplexDegen0 (constSimplex x 0) = edgeSimplex (C.id x) := by
      apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl
        | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    rw [h2] at h1
    have haux : ∀ (s : NerveSimplex D 1) (h : s = (nerve D).map simplexDegen0 (φ.app 0 (constSimplex x 0)))
        (h0 : s.vert ⟨0, by omega⟩ = functorOfSSetHom_obj φ x)
        (h1' : s.vert ⟨1, by omega⟩ = functorOfSSetHom_obj φ x),
        D.comp (castHom h0.symm) (D.comp (s.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom h1')) =
          D.id (functorOfSSetHom_obj φ x) := by
      intro s h h0 h1'
      subst h
      dsimp only [nerve, simplexDegen0, castHom]
      exact (D.id_comp _).trans ((D.comp_id _).trans ((φ.app 0 (constSimplex x 0)).edge_id ⟨0, by omega⟩))
    exact haux _ h1 (functorOfSSetHom_vert0 φ (C.id x)) (functorOfSSetHom_vert1 φ (C.id x))
  map_comp {x y z} f g := by
    let T := φ.app 2 (triSimplex f g)
    have h01 := φ.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (triSimplex f g)
    have h12 := φ.naturality (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (triSimplex f g)
    have h02 := φ.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (triSimplex f g)
    have he01 : (nerve C).map (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (triSimplex f g) =
        edgeSimplex f := by
      apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    have he12 : (nerve C).map (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (triSimplex f g) =
        edgeSimplex g := by
      apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    have he02 : (nerve C).map (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (triSimplex f g) =
        edgeSimplex (C.comp f g) := by
      apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    rw [he01] at h01; rw [he12] at h12; rw [he02] at h02
    exact (tri_edge_comp_helper T _ _ _ h01 h12 h02
      (functorOfSSetHom_vert0 φ f) (functorOfSSetHom_vert1 φ f)
      (functorOfSSetHom_vert0 φ g) (functorOfSSetHom_vert1 φ g)
      (functorOfSSetHom_vert0 φ (C.comp f g)) (functorOfSSetHom_vert1 φ (C.comp f g))).symm

private def jEdgeFT : walkingIsoSSet.obj 1 :=
  edgeSimplex (C := walkingIsoCat) (x := false) (y := true) ()

private def jEdgeTF : walkingIsoSSet.obj 1 :=
  edgeSimplex (C := walkingIsoCat) (x := true) (y := false) ()

private theorem jHom_hvF {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    (H.homotopy.app 1 (constSimplex x 1, jEdgeFT)).vert ⟨0, by omega⟩ =
    (functorOfSSetHom φ).obj x := by
  have h1 := H.homotopy.naturality (simplexConst0 1 ⟨0, by omega⟩) (constSimplex x 1, jEdgeFT)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (simplexConst0 1 ⟨0, by omega⟩)
      (constSimplex x 1, jEdgeFT) = (constSimplex x 0, walkingIsoEndpoint false 0) :=
    Prod.ext
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
  rw [h2] at h1
  have h1' := (H.at_false 0 (constSimplex x 0)).symm.trans h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1').symm

private theorem jHom_hvT {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    (H.homotopy.app 1 (constSimplex x 1, jEdgeFT)).vert ⟨1, by omega⟩ =
    (functorOfSSetHom ψ).obj x := by
  have h1 := H.homotopy.naturality (simplexConst0 1 ⟨1, by omega⟩) (constSimplex x 1, jEdgeFT)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (simplexConst0 1 ⟨1, by omega⟩)
      (constSimplex x 1, jEdgeFT) = (constSimplex x 0, walkingIsoEndpoint true 0) :=
    Prod.ext
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
  rw [h2] at h1
  have h1' := (H.at_true 0 (constSimplex x 0)).symm.trans h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1').symm

private theorem jHom_hvTF0 {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    (H.homotopy.app 1 (constSimplex x 1, jEdgeTF)).vert ⟨0, by omega⟩ =
    (functorOfSSetHom ψ).obj x := by
  have h1 := H.homotopy.naturality (simplexConst0 1 ⟨0, by omega⟩) (constSimplex x 1, jEdgeTF)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (simplexConst0 1 ⟨0, by omega⟩)
      (constSimplex x 1, jEdgeTF) = (constSimplex x 0, walkingIsoEndpoint true 0) :=
    Prod.ext
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
  rw [h2] at h1
  have h1' := (H.at_true 0 (constSimplex x 0)).symm.trans h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1').symm

private theorem jHom_hvTF1 {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    (H.homotopy.app 1 (constSimplex x 1, jEdgeTF)).vert ⟨1, by omega⟩ =
    (functorOfSSetHom φ).obj x := by
  have h1 := H.homotopy.naturality (simplexConst0 1 ⟨1, by omega⟩) (constSimplex x 1, jEdgeTF)
  have h2 : (sSetProd (nerve C) walkingIsoSSet).map (simplexConst0 1 ⟨1, by omega⟩)
      (constSimplex x 1, jEdgeTF) = (constSimplex x 0, walkingIsoEndpoint false 0) :=
    Prod.ext
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
      (nerveSimplex_ext (fun ⟨0, _⟩ => rfl) (fun ⟨0, _⟩ ⟨0, _⟩ _ => HEq.rfl))
  rw [h2] at h1
  have h1' := (H.at_false 0 (constSimplex x 0)).symm.trans h1
  exact (congrArg (fun s => s.vert ⟨0, by omega⟩) h1').symm

private def jHom_homFn {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    D.Hom ((functorOfSSetHom φ).obj x) ((functorOfSSetHom ψ).obj x) :=
  D.comp (castHom (jHom_hvF H x).symm)
    (D.comp ((H.homotopy.app 1 (constSimplex x 1, jEdgeFT)).edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      (castHom (jHom_hvT H x)))

private def jHom_invFn {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    D.Hom ((functorOfSSetHom ψ).obj x) ((functorOfSSetHom φ).obj x) :=
  D.comp (castHom (jHom_hvTF0 H x).symm)
    (D.comp ((H.homotopy.app 1 (constSimplex x 1, jEdgeTF)).edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
      (castHom (jHom_hvTF1 H x)))

private theorem jHom_hom_inv {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    D.comp (jHom_homFn H x) (jHom_invFn H x) = D.id ((functorOfSSetHom φ).obj x) := by
  let tFTF : walkingIsoSSet.obj 2 :=
    triSimplex (C := walkingIsoCat) (x := false) (y := true) (z := false) () ()
  let T := H.homotopy.app 2 (constSimplex x 2, tFTF)
  have h01 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
    (constSimplex x 2, tFTF)
  have h12 := H.homotopy.naturality (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1))
    (constSimplex x 2, tFTF)
  have h02 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2))
    (constSimplex x 2, tFTF)
  have he01 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (constSimplex x 2, tFTF) =
      (constSimplex x 1, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i j hij; match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he12 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (constSimplex x 2, tFTF) =
      (constSimplex x 1, jEdgeTF) := by
    dsimp only [sSetProd]; congr 1
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i j hij; match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he02 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (constSimplex x 2, tFTF) =
      (edgeSimplex (C.id x), walkingIsoEndpoint false 1) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  rw [he01] at h01; rw [he12] at h12; rw [he02] at h02
  have h02' := (H.at_false 1 (edgeSimplex (C.id x))).symm.trans h02
  exact (tri_edge_comp_helper T _ _ _ h01 h12 h02'
    (jHom_hvF H x) (jHom_hvT H x) (jHom_hvTF0 H x) (jHom_hvTF1 H x)
    (functorOfSSetHom_vert0 φ (C.id x)) (functorOfSSetHom_vert1 φ (C.id x))).trans
    ((functorOfSSetHom φ).map_id x)

private theorem jHom_inv_hom {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) (x : C.Obj) :
    D.comp (jHom_invFn H x) (jHom_homFn H x) = D.id ((functorOfSSetHom ψ).obj x) := by
  let tTFT : walkingIsoSSet.obj 2 :=
    triSimplex (C := walkingIsoCat) (x := true) (y := false) (z := true) () ()
  let T := H.homotopy.app 2 (constSimplex x 2, tTFT)
  have h01 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
    (constSimplex x 2, tTFT)
  have h12 := H.homotopy.naturality (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1))
    (constSimplex x 2, tTFT)
  have h02 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2))
    (constSimplex x 2, tTFT)
  have he01 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (constSimplex x 2, tTFT) =
      (constSimplex x 1, jEdgeTF) := by
    dsimp only [sSetProd]; congr 1
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i j hij; match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he12 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (constSimplex x 2, tTFT) =
      (constSimplex x 1, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i j hij; match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
      | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he02 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (constSimplex x 2, tTFT) =
      (edgeSimplex (C.id x), walkingIsoEndpoint true 1) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  rw [he01] at h01; rw [he12] at h12; rw [he02] at h02
  have h02' := (H.at_true 1 (edgeSimplex (C.id x))).symm.trans h02
  exact (tri_edge_comp_helper T _ _ _ h01 h12 h02'
    (jHom_hvTF0 H x) (jHom_hvTF1 H x) (jHom_hvF H x) (jHom_hvT H x)
    (functorOfSSetHom_vert0 ψ (C.id x)) (functorOfSSetHom_vert1 ψ (C.id x))).trans
    ((functorOfSSetHom ψ).map_id x)

private theorem jHom_nat {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) {x y : C.Obj} (f : C.Hom x y) :
    D.comp ((functorOfSSetHom φ).map f) (jHom_homFn H y) =
    D.comp (jHom_homFn H x) ((functorOfSSetHom ψ).map f) := by
  let s1 := triSimplex f (C.id y)
  let t1 : walkingIsoSSet.obj 2 :=
    triSimplex (C := walkingIsoCat) (x := false) (y := false) (z := true) () ()
  let s2 := triSimplex (C.id x) f
  let t2 : walkingIsoSSet.obj 2 :=
    triSimplex (C := walkingIsoCat) (x := false) (y := true) (z := true) () ()
  let T1 := H.homotopy.app 2 (s1, t1)
  let T2 := H.homotopy.app 2 (s2, t2)
  have h1_01 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (s1, t1)
  have h1_12 := H.homotopy.naturality (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (s1, t1)
  have h1_02 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (s1, t1)
  have h2_01 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (s2, t2)
  have h2_12 := H.homotopy.naturality (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (s2, t2)
  have h2_02 := H.homotopy.naturality (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (s2, t2)
  have he1_01 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (s1, t1) =
      (edgeSimplex f, walkingIsoEndpoint false 1) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he1_12 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (s1, t1) =
      (constSimplex y 1, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he1_02 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (s1, t1) =
      (edgeSimplex f, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact heq_of_eq (C.comp_id f)
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he2_01 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (s2, t2) =
      (constSimplex x 1, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he2_12 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) (s2, t2) =
      (edgeSimplex f, walkingIsoEndpoint true 1) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  have he2_02 : (sSetProd (nerve C) walkingIsoSSet).map
      (simplexEdge 2 ⟨0, by omega⟩ ⟨2, by omega⟩ (Nat.zero_le 2)) (s2, t2) =
      (edgeSimplex f, jEdgeFT) := by
    dsimp only [sSetProd]; congr 1
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact heq_of_eq (C.id_comp f)
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
    · apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      · intro i j hij; match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => exact HEq.rfl | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
        | ⟨1, _⟩, ⟨1, _⟩ => exact HEq.rfl | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_succ_le_zero 0)
  rw [he1_01] at h1_01; rw [he1_12] at h1_12; rw [he1_02] at h1_02
  rw [he2_01] at h2_01; rw [he2_12] at h2_12; rw [he2_02] at h2_02
  have h1_01' : φ.app 1 (edgeSimplex f) = (nerve D).map (simplexEdge 2 ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) T1 :=
    (H.at_false 1 (edgeSimplex f)).symm.trans h1_01
  have h2_12' : ψ.app 1 (edgeSimplex f) = (nerve D).map (simplexEdge 2 ⟨1, by omega⟩ ⟨2, by omega⟩ (Nat.le_succ 1)) T2 :=
    (H.at_true 1 (edgeSimplex f)).symm.trans h2_12
  have hdiag0 : (H.homotopy.app 1 (edgeSimplex f, jEdgeFT)).vert ⟨0, by omega⟩ =
      (functorOfSSetHom φ).obj x := by
    have h := congrArg (fun s => s.vert ⟨0, by omega⟩) h1_02
    have h' := congrArg (fun s => s.vert ⟨0, by omega⟩) h1_01'
    exact h.trans (h'.symm.trans (functorOfSSetHom_vert0 φ f))
  have hdiag1 : (H.homotopy.app 1 (edgeSimplex f, jEdgeFT)).vert ⟨1, by omega⟩ =
      (functorOfSSetHom ψ).obj y := by
    have h := congrArg (fun s => s.vert ⟨1, by omega⟩) h1_02
    have h' := congrArg (fun s => s.vert ⟨1, by omega⟩) h1_12
    exact h.trans (h'.symm.trans (jHom_hvT H y))
  have hL := tri_edge_comp_helper T1 _ _ _ h1_01' h1_12 h1_02
    (functorOfSSetHom_vert0 φ f) (functorOfSSetHom_vert1 φ f)
    (jHom_hvF H y) (jHom_hvT H y) hdiag0 hdiag1
  have hR := tri_edge_comp_helper T2 _ _ _ h2_01 h2_12' h2_02
    (jHom_hvF H x) (jHom_hvT H x)
    (functorOfSSetHom_vert0 ψ f) (functorOfSSetHom_vert1 ψ f) hdiag0 hdiag1
  exact hL.trans hR.symm

private def natIsoOfJHomotopy {C D : SmallCat} {φ ψ : SSetHom (nerve C) (nerve D)}
    (H : JHomotopy φ ψ) : NatIso (functorOfSSetHom φ) (functorOfSSetHom ψ) where
  app x :=
    { hom := jHom_homFn H x
      inv := jHom_invFn H x
      hom_inv := jHom_hom_inv H x
      inv_hom := jHom_inv_hom H x }
  naturality f := jHom_nat H f

private theorem functorOfSSetHom_nerveMap {C D : SmallCat} (F : CatFunctor C D) :
    functorOfSSetHom (nerveMap F) = F := by
  cases F with | mk o m mid mcomp =>
  dsimp only [functorOfSSetHom, functorOfSSetHom_obj, functorOfSSetHom_map, nerveMap]
  congr 1
  funext X Y f
  exact (D.id_comp _).trans (D.comp_id _)

private theorem functorOfSSetHom_comp {C D E : SmallCat}
    (F : CatFunctor C D) (ψ : SSetHom (nerve D) (nerve E)) :
    functorOfSSetHom (sSetComp (nerveMap F) ψ) = compFunctor F (functorOfSSetHom ψ) := by
  have hobj : (functorOfSSetHom (sSetComp (nerveMap F) ψ)).obj =
      (compFunctor F (functorOfSSetHom ψ)).obj := by
    funext x
    dsimp only [functorOfSSetHom, sSetComp, compFunctor, nerveMap]
    have h : (nerveMap F).app 0 (constSimplex x 0) = constSimplex (F.obj x) 0 := by
      apply nerveSimplex_ext
      · intro i; match i with | ⟨0, _⟩ => rfl
      · intro i j hij; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => exact heq_of_eq (F.map_id x)
    exact congrArg (fun s => (ψ.app 0 s).vert ⟨0, by omega⟩) h
  have haux : ∀ (G H : CatFunctor C E) (ho : G.obj = H.obj)
      (hm : ∀ (x y : C.Obj) (f : C.Hom x y),
        E.comp (castHom (congrFun ho x).symm) (E.comp (G.map f) (castHom (congrFun ho y))) = H.map f),
      G = H := by
    intro G H ho hm
    cases G with | mk o1 m1 _ _ =>
    cases H with | mk o2 m2 _ _ =>
    dsimp only at ho hm; subst ho
    have hm' : @Eq ({x y : C.Obj} → C.Hom x y → E.Hom (o1 x) (o1 y)) m1 m2 := by
      funext x y f
      have h := hm x y f
      dsimp only [castHom] at h
      rw [E.id_comp, E.comp_id] at h
      exact h
    -- use explicit wrapper
    have hstep : ∀ (a b : (x y : C.Obj) → C.Hom x y → E.Hom (o1 x) (o1 y)) (hab : a = b)
        (ia ib : _) (ca cb : _),
        CatFunctor.mk o1 (fun {x y} f => a x y f) ia ca =
        CatFunctor.mk o1 (fun {x y} f => b x y f) ib cb := by
      intro a b hab ia ib ca cb; subst hab; rfl
    exact hstep (fun x y f => m1 f) (fun x y f => m2 f)
      (by funext x y f; have h := hm x y f; dsimp only [castHom] at h; rw [E.id_comp, E.comp_id] at h; exact h)
      _ _ _ _
  refine haux _ _ hobj ?_
  intro x y f
  dsimp only [functorOfSSetHom, sSetComp, compFunctor]
  have he : (nerveMap F).app 1 (edgeSimplex f) = edgeSimplex (F.map f) := by
    apply nerveSimplex_ext
    · intro i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
    · intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => dsimp only [nerveMap, edgeSimplex]; exact heq_of_eq (F.map_id x)
      | ⟨0, _⟩, ⟨1, _⟩ => exact HEq.rfl
      | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [nerveMap, edgeSimplex]; exact heq_of_eq (F.map_id y)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hij (Nat.not_le_of_gt Nat.zero_lt_one)
  have hstep : ∀ (s1 s2 : NerveSimplex E 1) (hs : s1 = s2)
      (a0 b0 : E.Obj) (ha0 : a0 = s1.vert ⟨0, by omega⟩) (hb0 : b0 = a0) (hc0 : b0 = s2.vert ⟨0, by omega⟩)
      (a1 b1 : E.Obj) (ha1 : s1.vert ⟨1, by omega⟩ = a1) (hb1 : a1 = b1) (hc1 : s2.vert ⟨1, by omega⟩ = b1),
      E.comp (castHom hb0)
        (E.comp (E.comp (castHom ha0) (E.comp (s1.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom ha1)))
          (castHom hb1)) =
      E.comp (castHom hc0) (E.comp (s2.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (castHom hc1)) := by
    intro s1 s2 hs a0 b0 ha0 hb0 hc0 a1 b1 ha1 hb1 hc1
    subst hs; subst ha0; subst hb0; subst ha1; subst hb1
    dsimp only [castHom]; rw [E.id_comp, E.id_comp, E.comp_id, E.comp_id]
  exact hstep _ _ (congrArg (ψ.app 1) he) _ _ _ (congrFun hobj x).symm _ _ _ _ (congrFun hobj y) _

private theorem functorOfSSetHom_comp_right {C D E : SmallCat}
    (φ : SSetHom (nerve C) (nerve D)) (G : CatFunctor D E) :
    functorOfSSetHom (sSetComp φ (nerveMap G)) = compFunctor (functorOfSSetHom φ) G := by
  have haux : ∀ (F1 F2 : CatFunctor C E) (ho : F1.obj = F2.obj)
      (hm : ∀ (x y : C.Obj) (f : C.Hom x y),
        E.comp (castHom (congrFun ho x).symm) (E.comp (F1.map f) (castHom (congrFun ho y))) = F2.map f),
      F1 = F2 := by
    intro F1 F2 ho hm
    cases F1 with | mk o1 m1 _ _ =>
    cases F2 with | mk o2 m2 _ _ =>
    dsimp only at ho hm; subst ho
    have hstep : ∀ (a b : (x y : C.Obj) → C.Hom x y → E.Hom (o1 x) (o1 y)) (hab : a = b)
        (ia ib : _) (ca cb : _),
        CatFunctor.mk o1 (fun {x y} f => a x y f) ia ca =
        CatFunctor.mk o1 (fun {x y} f => b x y f) ib cb := by
      intro a b hab ia ib ca cb; subst hab; rfl
    exact hstep (fun x y f => m1 f) (fun x y f => m2 f)
      (by funext x y f; have h := hm x y f; dsimp only [castHom] at h; rw [E.id_comp, E.comp_id] at h; exact h)
      _ _ _ _
  refine haux _ _ rfl ?_
  intro x y f
  dsimp only [functorOfSSetHom, sSetComp, compFunctor, nerveMap]
  have hm : ∀ (a b c d : D.Obj) (hab : a = b) (hcd : c = d) (g : D.Hom b c),
      E.comp (castHom (rfl : G.obj a = G.obj a))
        (E.comp (E.comp (castHom (congrArg G.obj hab)) (E.comp (G.map g) (castHom (congrArg G.obj hcd))))
          (castHom (rfl : G.obj d = G.obj d))) =
      G.map (D.comp (castHom hab) (D.comp g (castHom hcd))) := by
    intro a b c d hab hcd g
    subst hab; subst hcd
    dsimp only [castHom]
    rw [E.id_comp, E.comp_id, E.id_comp, E.comp_id, D.id_comp, D.comp_id]
  exact hm _ _ _ _ _ _ _

private theorem part1 (C D : SmallCat) (F : CatFunctor C D) :
    IsJoyalEquiv (nerveMap F) ↔ IsEquivFunctor F := by
  constructor
  · rintro ⟨⟨inv, unit, counit⟩⟩
    let invF := functorOfSSetHom inv
    have hU := natIsoOfJHomotopy unit
    have hC := natIsoOfJHomotopy counit
    have hEqU1 : functorOfSSetHom (sSetComp (nerveMap F) inv) = compFunctor F invF :=
      functorOfSSetHom_comp F inv
    have hEqU2 : functorOfSSetHom (sSetId (nerve C)) = idFunctor C :=
      functorOfSSetHom_nerveMap (idFunctor C)
    have hEqC1 : functorOfSSetHom (sSetComp inv (nerveMap F)) = compFunctor invF F :=
      functorOfSSetHom_comp_right inv F
    have hEqC2 : functorOfSSetHom (sSetId (nerve D)) = idFunctor D :=
      functorOfSSetHom_nerveMap (idFunctor D)
    rw [hEqU1, hEqU2] at hU
    rw [hEqC1, hEqC2] at hC
    exact ⟨⟨invF, hU, hC⟩⟩
  · rintro ⟨⟨inv, unit, counit⟩⟩
    exact ⟨⟨nerveMap inv, jHomotopyOfNatIso unit, jHomotopyOfNatIso counit⟩⟩

/-! ### Part 2: Every SheafOfCat has Fully Faithful descComparison -/

private theorem part2 (S : MeetSite) (F : SheafOfCat S) (u : S.OpenSet) (c : S.Cov u) :
    IsFullyFaithful (descComparison F.toPresheafOfCat u c) := by
  intro x y
  constructor
  · intro f g hfg
    have hfam : ∀ i : S.covIdx c,
        (morPresheaf F.toPresheafOfCat).res (S.covLe c i) (TotalMor.mk x y f) =
        (morPresheaf F.toPresheafOfCat).res (S.covLe c i) (TotalMor.mk x y g) := by
      intro i
      dsimp only [morPresheaf]
      have hi : (F.res (S.covLe c i)).map f = (F.res (S.covLe c i)).map g :=
        congrFun (congrArg DescHom.mor hfg) i
      rw [hi]
    have heq := F.morSheaf.glue_unique c (TotalMor.mk x y f) (TotalMor.mk x y g) hfam
    cases heq; rfl
  · intro h
    let mf : MatchingFamily (morPresheaf F.toPresheafOfCat) c :=
      { fam := fun i => TotalMor.mk ((F.res (S.covLe c i)).obj x) ((F.res (S.covLe c i)).obj y) (h.mor i)
        compat := fun i j => by
          dsimp only [morPresheaf]
          have haux : ∀ {C : SmallCat} {a1 b1 a2 b2 : C.Obj} {f1 : C.Hom a1 b1} {f2 : C.Hom a2 b2}
              (ha : a1 = a2) (hb : b1 = b2),
              C.comp f1 (castHom hb) = C.comp (castHom ha) f2 →
              TotalMor.mk a1 b1 f1 = TotalMor.mk a2 b2 f2 := by
            intro C a1 b1 a2 b2 f1 f2 ha hb hm
            cases ha; cases hb; simp [castHom, C.id_comp, C.comp_id] at hm; rw [hm]
          exact haux ((F.res_comp_obj _ _ x).trans (F.res_comp_obj _ _ x).symm)
            ((F.res_comp_obj _ _ y).trans (F.res_comp_obj _ _ y).symm) (h.compat i j) }
    let m := F.morSheaf.glue c mf
    have hm_res : ∀ i : S.covIdx c,
        (morPresheaf F.toPresheafOfCat).res (S.covLe c i) m = mf.fam i :=
      F.morSheaf.glue_res c mf
    have hsrc : m.src = x :=
      F.objSheaf.glue_unique c m.src x (fun i => congrArg TotalMor.src (hm_res i))
    have htgt : m.tgt = y :=
      F.objSheaf.glue_unique c m.tgt y (fun i => congrArg TotalMor.tgt (hm_res i))
    let f : (F.cat u).Hom x y := (F.cat u).comp (castHom hsrc.symm) ((F.cat u).comp m.mor (castHom htgt))
    refine ⟨f, ?_⟩
    cases h with | mk hm hcompat =>
    dsimp only [descComparison]
    congr 1
    funext i
    have hi := hm_res i
    dsimp only [morPresheaf, mf] at hi
    have hstep : ∀ {C : SmallCat} {a1 b1 a2 b2 : C.Obj} (f1 : C.Hom a1 b1) (f2 : C.Hom a2 b2)
        (ha : a1 = a2) (hb : b1 = b2),
        TotalMor.mk a1 b1 f1 = TotalMor.mk a2 b2 f2 →
        C.comp (castHom ha.symm) (C.comp f1 (castHom hb)) = f2 := by
      intro C a1 b1 a2 b2 f1 f2 ha hb he
      cases ha; cases hb; cases he; dsimp only [castHom]; rw [C.id_comp, C.comp_id]
    have hmap : (F.res (S.covLe c i)).map f =
        (F.cat (S.covObj c i)).comp (castHom (congrArg (F.res (S.covLe c i)).obj hsrc.symm))
          ((F.cat (S.covObj c i)).comp ((F.res (S.covLe c i)).map m.mor)
            (castHom (congrArg (F.res (S.covLe c i)).obj htgt))) := by
      dsimp only [f]; rw [(F.res _).map_comp, (F.res _).map_comp, map_castHom, map_castHom]
    rw [hmap]
    exact hstep _ _ (congrArg (F.res (S.covLe c i)).obj hsrc)
      (congrArg (F.res (S.covLe c i)).obj htgt) hi

/-! ### Part 3: SatisfiesHomotopyDescent ↔ HasStrictification -/

private theorem equivOfFullyFaithfulAndEssSurj {C D : SmallCat} (F : CatFunctor C D)
    (hff : IsFullyFaithful F)
    (hes : ∀ d : D.Obj, ∃ c : C.Obj, Nonempty (CatIso D (F.obj c) d)) :
    IsEquivFunctor F := by
  let invObj : D.Obj → C.Obj := fun d => Classical.choose (hes d)
  let eps : ∀ d : D.Obj, CatIso D (F.obj (invObj d)) d :=
    fun d => Classical.choice (Classical.choose_spec (hes d))
  have hfull : ∀ {x y : C.Obj} (h : D.Hom (F.obj x) (F.obj y)), ∃ f : C.Hom x y, F.map f = h :=
    fun {x y} h => (hff x y).2 h
  have hfaith : ∀ {x y : C.Obj} {f g : C.Hom x y}, F.map f = F.map g → f = g :=
    fun {x y} {f g} h => (hff x y).1 f g h
  let invMap : ∀ {d1 d2 : D.Obj}, D.Hom d1 d2 → C.Hom (invObj d1) (invObj d2) :=
    fun {d1 d2} g => Classical.choose (hfull (D.comp (eps d1).hom (D.comp g (eps d2).inv)))
  have invMap_spec : ∀ {d1 d2 : D.Obj} (g : D.Hom d1 d2),
      F.map (invMap g) = D.comp (eps d1).hom (D.comp g (eps d2).inv) :=
    fun {d1 d2} g => Classical.choose_spec (hfull (D.comp (eps d1).hom (D.comp g (eps d2).inv)))
  let invF : CatFunctor D C :=
    { obj := invObj
      map := invMap
      map_id := fun d => hfaith (by
        rw [invMap_spec, F.map_id, D.id_comp, (eps d).hom_inv])
      map_comp := fun {d1 d2 d3} f g => hfaith (by
        rw [F.map_comp, invMap_spec, invMap_spec, invMap_spec]
        rw [D.comp_assoc, D.comp_assoc, D.comp_assoc f (eps d2).inv,
          ← D.comp_assoc (eps d2).inv (eps d2).hom, (eps d2).inv_hom, D.id_comp]) }
  let counit : NatIso (compFunctor invF F) (idFunctor D) :=
    { app := eps
      naturality := fun {d1 d2} g => by
        dsimp only [compFunctor, idFunctor, invF]
        rw [invMap_spec, D.comp_assoc, D.comp_assoc, (eps d2).inv_hom, D.comp_id] }
  let unitHom : ∀ c : C.Obj, C.Hom (invObj (F.obj c)) c :=
    fun c => Classical.choose (hfull (eps (F.obj c)).hom)
  let unitInv : ∀ c : C.Obj, C.Hom c (invObj (F.obj c)) :=
    fun c => Classical.choose (hfull (eps (F.obj c)).inv)
  have unitHom_spec : ∀ c, F.map (unitHom c) = (eps (F.obj c)).hom :=
    fun c => Classical.choose_spec (hfull (eps (F.obj c)).hom)
  have unitInv_spec : ∀ c, F.map (unitInv c) = (eps (F.obj c)).inv :=
    fun c => Classical.choose_spec (hfull (eps (F.obj c)).inv)
  let unit : NatIso (compFunctor F invF) (idFunctor C) :=
    { app := fun c =>
        { hom := unitHom c
          inv := unitInv c
          hom_inv := hfaith (by
            dsimp only [compFunctor, idFunctor, invF]
            rw [F.map_comp, unitHom_spec, unitInv_spec, (eps _).hom_inv, F.map_id])
          inv_hom := hfaith (by
            dsimp only [compFunctor, idFunctor, invF]
            rw [F.map_comp, unitInv_spec, unitHom_spec, (eps _).inv_hom, F.map_id]) }
      naturality := fun {c1 c2} f => hfaith (by
        dsimp only [compFunctor, idFunctor, invF]
        rw [F.map_comp, F.map_comp, invMap_spec, unitHom_spec, unitHom_spec]
        rw [D.comp_assoc, D.comp_assoc, (eps _).inv_hom, D.comp_id]) }
  exact ⟨⟨invF, unit, counit⟩⟩

private theorem joyalEquiv_iff_hasStrictification {S : MeetSite} (F : SheafOfCat S)
    (u : S.OpenSet) (c : S.Cov u) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) ↔ HasStrictification F u c := by
  rw [part1]
  constructor
  · rintro ⟨⟨inv, _, counit⟩⟩
    refine ⟨{
      strictFam := fun X =>
        { fam := fun i => (F.res (S.covLe c i)).obj (inv.obj X)
          compat := fun i j => (F.res_comp_obj _ _ _).trans (F.res_comp_obj _ _ _).symm }
      splitIso := fun X i =>
        { hom := (counit.app X).hom.mor i
          inv := (counit.app X).inv.mor i
          hom_inv := congrFun (congrArg DescHom.mor (counit.app X).hom_inv) i
          inv_hom := congrFun (congrArg DescHom.mor (counit.app X).inv_hom) i }
      splitCompat := fun X i j => (counit.app X).hom.compat i j }⟩
  · rintro ⟨st⟩
    refine equivOfFullyFaithfulAndEssSurj (descComparison F.toPresheafOfCat u c) (part2 S F u c) ?_
    intro X
    change DescObj F.toPresheafOfCat c at X
    let x : (F.cat u).Obj := F.objSheaf.glue c (st.strictFam X)
    let famObj : ∀ i : S.covIdx c, (F.cat (S.covObj c i)).Obj := fun i => (st.strictFam X).fam i
    have hx : ∀ i : S.covIdx c, (F.res (S.covLe c i)).obj x = famObj i :=
      F.objSheaf.glue_res c (st.strictFam X)
    let isoHom : DescHom ((descComparison F.toPresheafOfCat u c).obj x) X :=
      { mor := fun i => (F.cat (S.covObj c i)).comp (castHom (hx i)) (st.splitIso X i).hom
        compat := fun i j => by
          dsimp only [descComparison]
          rw [(F.res _).map_comp, (F.res _).map_comp, map_castHom, map_castHom]
          rw [(F.cat _).comp_assoc, st.splitCompat X i j]
          rw [← (F.cat _).comp_assoc, comp_castHom_castHom]
          let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
          have hcast : ∀ (a b c' d : Cij.Obj) (h1 : a = b) (h2 : b = c') (f : Cij.Hom c' d),
              Cij.comp (castHom (h1.trans h2)) f = Cij.comp (castHom h1) (Cij.comp (castHom h2) f) := by
            intro a b c' d h1 h2 f; subst h1; subst h2; dsimp only [castHom]; rw [Cij.id_comp, Cij.id_comp]
          exact (hcast _ _ _ _ _ _ _).symm }
    let isoInv : DescHom X ((descComparison F.toPresheafOfCat u c).obj x) :=
      { mor := fun i => (F.cat (S.covObj c i)).comp (st.splitIso X i).inv (castHom (hx i).symm)
        compat := fun i j => by
          dsimp only [descComparison]
          let Cij := F.cat (S.meet (S.covObj c i) (S.covObj c j))
          have h1 := st.splitCompat X i j
          have h2 : Cij.comp (X.phi i j).hom
              ((F.res (S.meet_le_right _ _)).map (st.splitIso X j).inv) =
            Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv)
              (castHom ((st.strictFam X).compat i j)) := by
            have hL := (mapIso (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))) (st.splitIso X i)).inv_hom
            have hR := (mapIso (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))) (st.splitIso X j)).hom_inv
            dsimp only [mapIso] at hL hR
            have hstep1 := congrArg (fun k => Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv)
              (Cij.comp k ((F.res (S.meet_le_right _ _)).map (st.splitIso X j).inv))) h1
            rw [← Cij.comp_assoc ((F.res _).map (st.splitIso X i).inv),
              ← Cij.comp_assoc ((F.res _).map (st.splitIso X i).inv), hL, Cij.id_comp] at hstep1
            refine hstep1.trans (congrArg (Cij.comp _) ?_)
            exact (Cij.comp_assoc _ _ _).trans ((congrArg (Cij.comp _) hR).trans (Cij.comp_id _))
          have hLmap : (F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).map
              ((F.cat (S.covObj c i)).comp (st.splitIso X i).inv (castHom (hx i).symm)) =
              Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv)
                (castHom (congrArg (F.res (S.meet_le_left _ _)).obj (hx i).symm)) :=
            ((F.res _).map_comp _ _).trans (congrArg (Cij.comp _) (map_castHom _ _))
          have hRmap : (F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).map
              ((F.cat (S.covObj c j)).comp (st.splitIso X j).inv (castHom (hx j).symm)) =
              Cij.comp ((F.res (S.meet_le_right _ _)).map (st.splitIso X j).inv)
                (castHom (congrArg (F.res (S.meet_le_right _ _)).obj (hx j).symm)) :=
            ((F.res _).map_comp _ _).trans (congrArg (Cij.comp _) (map_castHom _ _))
          exact calc
            Cij.comp ((F.res (S.meet_le_left _ _)).map ((F.cat (S.covObj c i)).comp (st.splitIso X i).inv (castHom (hx i).symm))) _
              = Cij.comp (Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv) (castHom _)) _ := congrArg (fun k => Cij.comp k _) hLmap
            _ = Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv) (Cij.comp (castHom _) _) := Cij.comp_assoc _ _ _
            _ = Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv) (castHom _) := congrArg (Cij.comp _) (comp_castHom_castHom _ _)
            _ = Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv) (Cij.comp (castHom _) (castHom _)) := (congrArg (Cij.comp _) (comp_castHom_castHom _ _)).symm
            _ = Cij.comp (Cij.comp ((F.res (S.meet_le_left _ _)).map (st.splitIso X i).inv) (castHom _)) (castHom _) := (Cij.comp_assoc _ _ _).symm
            _ = Cij.comp (Cij.comp (X.phi i j).hom ((F.res (S.meet_le_right _ _)).map (st.splitIso X j).inv)) (castHom _) := (congrArg (fun k => Cij.comp k _) h2).symm
            _ = Cij.comp (X.phi i j).hom (Cij.comp ((F.res (S.meet_le_right _ _)).map (st.splitIso X j).inv) (castHom _)) := Cij.comp_assoc _ _ _
            _ = Cij.comp (X.phi i j).hom ((F.res (S.meet_le_right _ _)).map ((F.cat (S.covObj c j)).comp (st.splitIso X j).inv (castHom (hx j).symm))) := (congrArg (Cij.comp (X.phi i j).hom) hRmap).symm }
    refine ⟨x, ⟨{
      hom := isoHom
      inv := isoInv
      hom_inv := by
        show DescHom.mk _ _ = DescHom.mk _ _
        congr 1; funext i
        exact (compIso (castIso (hx i)) (st.splitIso X i)).hom_inv
      inv_hom := by
        show DescHom.mk _ _ = DescHom.mk _ _
        congr 1; funext i
        exact (compIso (castIso (hx i)) (st.splitIso X i)).inv_hom }⟩⟩

private theorem part3 (S : MeetSite) (F : SheafOfCat S) :
    SatisfiesHomotopyDescent F ↔ (∀ (u : S.OpenSet) (c : S.Cov u), HasStrictification F u c) := by
  constructor
  · intro h u c; exact (joyalEquiv_iff_hasStrictification F u c).mp (h u c)
  · intro h u c; exact (joyalEquiv_iff_hasStrictification F u c).mpr (h u c)

/-! ### Part 4: Gaunt Sheaf of Categories Satisfies Homotopy Descent -/

private theorem part4 (S : MeetSite) (F : SheafOfCat S)
    (hgaunt : ∀ u : S.OpenSet, IsGaunt (F.cat u)) : SatisfiesHomotopyDescent F := by
  rw [part3]
  intro u c
  refine ⟨{
    strictFam := fun X =>
      { fam := X.obj
        compat := fun i j => Classical.choose (hgaunt _ (X.phi i j)) }
    splitIso := fun X i => idIso (F.cat (S.covObj c i)) (X.obj i)
    splitCompat := fun X i j => by
      dsimp only [idIso, objPresheaf]
      rw [(F.res _).map_id, (F.res _).map_id, (F.cat _).id_comp, (F.cat _).comp_id]
      exact Classical.choose_spec (hgaunt _ (X.phi i j)) }⟩

/-! ### Part 5: Binary Cover with One Leg an Isofibration -/

private theorem phi_inv_eq {S : MeetSite} {F : PresheafOfCat S} {u : S.OpenSet} {c : S.Cov u}
    (X : DescObj F c) (i j : S.covIdx c) :
    let w := S.meet (S.covObj c j) (S.covObj c i)
    let le_ij : S.le w (S.meet (S.covObj c i) (S.covObj c j)) :=
      S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _)
    let Cw := F.cat w
    let h1 : (F.res le_ij).obj ((F.res (S.meet_le_left (S.covObj c i) (S.covObj c j))).obj (X.obj i)) =
        (F.res (S.meet_le_right (S.covObj c j) (S.covObj c i))).obj (X.obj i) :=
      F.res_comp_obj (S.meet_le_left (S.covObj c i) (S.covObj c j)) le_ij (X.obj i)
    let h2 : (F.res le_ij).obj ((F.res (S.meet_le_right (S.covObj c i) (S.covObj c j))).obj (X.obj j)) =
        (F.res (S.meet_le_left (S.covObj c j) (S.covObj c i))).obj (X.obj j) :=
      F.res_comp_obj (S.meet_le_right (S.covObj c i) (S.covObj c j)) le_ij (X.obj j)
    (X.phi j i).hom = Cw.comp (castHom h2.symm) (Cw.comp ((F.res le_ij).map (X.phi i j).inv) (castHom h1)) := by
  intro w le_ij Cw h1 h2
  have hcoc := X.phi_cocycle j i j
  have hw_eq : tripleOverlap S c j i j = w := by
    apply S.le_antisymm
    · exact S.meet_le_left _ _
    · exact S.le_meet (S.le_refl _) (S.meet_le_left _ _)
  have haux : ∀ (w' : S.OpenSet) (heq : w' = w)
      (le1 : S.le w' (S.meet (S.covObj c j) (S.covObj c i)))
      (le2 : S.le w' (S.meet (S.covObj c i) (S.covObj c j)))
      (le3 : S.le w' (S.meet (S.covObj c j) (S.covObj c j)))
      (ci cj ck : _),
      (F.cat w').comp
        ((F.cat w').comp ((F.res le1).map (X.phi j i).hom) (castHom cj))
        ((F.cat w').comp ((F.res le2).map (X.phi i j).hom) (castHom ck)) =
      (F.cat w').comp (castHom ci) ((F.res le3).map (X.phi j j).hom) →
      (X.phi j i).hom = Cw.comp (castHom h2.symm) (Cw.comp ((F.res le_ij).map (X.phi i j).inv) (castHom h1)) := by
    intro w' heq le1 le2 le3 ci cj ck h
    subst heq
    rw [X.phi_diag j, (F.res le3).map_id, Cw.comp_id] at h
    have hci : ∀ {a b : Cw.Obj} (e : a = b), Cw.comp (castHom e) (castHom e.symm) = Cw.id a := by
      intro a b e; cases e; exact Cw.id_comp _
    have hres1 : (F.res le1).map (X.phi j i).hom =
        Cw.comp (castHom (F.res_id_obj w _)) (Cw.comp (X.phi j i).hom (castHom (F.res_id_obj w _).symm)) := by
      have hm := F.res_id_map w (X.phi j i).hom
      have h' := congrArg (fun k => Cw.comp k (castHom (F.res_id_obj w _).symm)) hm
      rw [Cw.comp_assoc, hci, Cw.comp_id] at h'
      rw [h', Cw.comp_assoc]
    rw [hres1] at h
    have hinv : Cw.comp ((F.res le_ij).map (X.phi i j).hom) ((F.res le_ij).map (X.phi i j).inv) = Cw.id _ := by
      rw [← (F.res le_ij).map_comp, (X.phi i j).hom_inv, (F.res le_ij).map_id]
    have hle2 : le2 = le_ij := rfl
    rw [hle2] at h
    have h' := congrArg (fun k => Cw.comp (castHom (F.res_id_obj w _).symm)
      (Cw.comp k (Cw.comp (castHom ck.symm) (Cw.comp ((F.res le_ij).map (X.phi i j).inv) (castHom h1))))) h
    dsimp only [Cw] at h' ⊢
    simp only [(F.cat w).comp_assoc] at h'
    rw [← Cw.comp_assoc (castHom ck) (castHom ck.symm), hci, Cw.id_comp] at h'
    rw [← Cw.comp_assoc ((F.res le_ij).map (X.phi i j).hom), hinv, Cw.id_comp] at h'
    rw [← Cw.comp_assoc (castHom (F.res_id_obj w _).symm) (castHom (F.res_id_obj w _)), hci, Cw.id_comp] at h'
    rw [← Cw.comp_assoc (castHom (F.res_id_obj w _).symm) (castHom cj), comp_castHom_castHom] at h'
    rw [comp_castHom_castHom] at h'
    have hr3 : (((F.res_id_obj w _).symm.trans cj).trans h1) = rfl := rfl
    rw [hr3, show castHom (rfl : (F.res (S.meet_le_right (S.covObj c j) (S.covObj c i))).obj (X.obj i) = _) =
      (F.cat w).id _ from rfl, (F.cat w).comp_id] at h'
    rw [h']
    rw [← (F.cat w).comp_assoc (castHom _) (castHom ci), comp_castHom_castHom,
      ← (F.cat w).comp_assoc (castHom _) (castHom ck.symm), comp_castHom_castHom]
  exact haux _ hw_eq _ _ _ _ _ _ hcoc

private theorem part5_left {S : MeetSite} (F : SheafOfCat S)
    (u v0 v1 : S.OpenSet) (c : S.Cov u) (bc : BinaryCoverData S c v0 v1)
    (hfib : IsoFibrationData (F.res (S.meet_le_left v0 v1))) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) := by
  rw [joyalEquiv_iff_hasStrictification]
  let i0 := bc.ofBool false
  let i1 := bc.ofBool true
  have hv0 : S.covObj c i0 = v0 := bc.obj_false
  have hv1 : S.covObj c i1 = v1 := bc.obj_true
  have hlift : ∀ (X : DescObj F.toPresheafOfCat c),
      ∃ (y0 : (F.cat (S.covObj c i0)).Obj)
        (iso0 : CatIso (F.cat (S.covObj c i0)) y0 (X.obj i0))
        (heq : (F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).obj y0 =
               (F.res (S.meet_le_right (S.covObj c i0) (S.covObj c i1))).obj (X.obj i1)),
        (F.cat (S.meet (S.covObj c i0) (S.covObj c i1))).comp
          ((F.res (S.meet_le_left (S.covObj c i0) (S.covObj c i1))).map iso0.hom) (X.phi i0 i1).hom =
        castHom heq := by
    intro X
    have haux : ∀ (u0 u1 : S.OpenSet) (e0 : u0 = v0) (e1 : u1 = v1)
        (x0 : (F.cat u0).Obj) (x1 : (F.cat u1).Obj)
        (φ : CatIso (F.cat (S.meet u0 u1))
          ((F.res (S.meet_le_left u0 u1)).obj x0) ((F.res (S.meet_le_right u0 u1)).obj x1)),
        ∃ (y0 : (F.cat u0).Obj) (iso0 : CatIso (F.cat u0) y0 x0)
          (heq : (F.res (S.meet_le_left u0 u1)).obj y0 = (F.res (S.meet_le_right u0 u1)).obj x1),
          (F.cat (S.meet u0 u1)).comp ((F.res (S.meet_le_left u0 u1)).map iso0.hom) φ.hom = castHom heq := by
      intro u0 u1 e0 e1 x0 x1 φ
      subst e0; subst e1
      let y0 := hfib.liftObj x0 ((F.res (S.meet_le_right u0 u1)).obj x1) φ
      let iso0 := symmIso (hfib.liftIso x0 ((F.res (S.meet_le_right u0 u1)).obj x1) φ)
      let heq := hfib.liftObj_eq x0 ((F.res (S.meet_le_right u0 u1)).obj x1) φ
      refine ⟨y0, iso0, heq, ?_⟩
      have hL := hfib.liftIso_eq x0 ((F.res (S.meet_le_right u0 u1)).obj x1) φ
      let Cm := F.cat (S.meet u0 u1)
      calc
        Cm.comp ((F.res (S.meet_le_left u0 u1)).map iso0.hom) φ.hom
            = Cm.comp ((F.res (S.meet_le_left u0 u1)).map (hfib.liftIso _ _ φ).inv)
                (Cm.comp ((F.res (S.meet_le_left u0 u1)).map (hfib.liftIso _ _ φ).hom) (castHom heq)) := by
              dsimp only [iso0, symmIso]; rw [hL]
        _ = Cm.comp (Cm.comp ((F.res (S.meet_le_left u0 u1)).map (hfib.liftIso _ _ φ).inv)
                ((F.res (S.meet_le_left u0 u1)).map (hfib.liftIso _ _ φ).hom)) (castHom heq) := by
              rw [Cm.comp_assoc]
        _ = castHom heq := by
              rw [← (F.res _).map_comp, (hfib.liftIso _ _ φ).inv_hom, (F.res _).map_id, Cm.id_comp]
    exact haux _ _ hv0 hv1 (X.obj i0) (X.obj i1) (X.phi i0 i1)
  let famFn : ∀ (X : DescObj F.toPresheafOfCat c) (i : S.covIdx c), (F.cat (S.covObj c i)).Obj :=
    fun X i =>
      if h : bc.toBool i = false then
        (congrArg (fun k => (F.cat (S.covObj c k)).Obj) (by rw [← bc.left_inv i, h])).mpr
          (Classical.choose (hlift X))
      else X.obj i
  have hfam_i0 : ∀ X, famFn X i0 = Classical.choose (hlift X) := by
    intro X; dsimp only [famFn]; rw [dif_pos (bc.right_inv false)]; rfl
  have hfam_i1 : ∀ X, famFn X i1 = X.obj i1 := by
    intro X; dsimp only [famFn]; rw [dif_neg (by rw [bc.right_inv true]; exact Bool.false_ne_true.symm)]
  let splitIsoFn : ∀ (X : DescObj F.toPresheafOfCat c) (i : S.covIdx c),
      CatIso (F.cat (S.covObj c i)) (famFn X i) (X.obj i) :=
    fun X i =>
      let hy0 := Classical.choose_spec (hlift X)
      let iso0 := Classical.choose hy0
      if h : bc.toBool i = false then
        by
          have ei : i = i0 := by rw [← bc.left_inv i, h]
          subst ei
          exact compIso (castIso (hfam_i0 X)) iso0
      else
        by
          have ei : i = i1 := by
            have ht : bc.toBool i = true := by cases h' : bc.toBool i <;> simp_all
            rw [← bc.left_inv i, ht]
          subst ei
          exact castIso (hfam_i1 X)
  have hiso_i0 : ∀ X, splitIsoFn X i0 =
      compIso (castIso (hfam_i0 X)) (Classical.choose (Classical.choose_spec (hlift X))) := by
    intro X; dsimp only [splitIsoFn]; rw [dif_pos (bc.right_inv false)]
  have hiso_i1 : ∀ X, splitIsoFn X i1 = castIso (hfam_i1 X) := by
    intro X; dsimp only [splitIsoFn]
    rw [dif_neg (by rw [bc.right_inv true]; exact Bool.false_ne_true.symm)]
  have hcov_cases : ∀ i : S.covIdx c, i = i0 ∨ i = i1 := by
    intro i
    cases h : bc.toBool i
    · left; rw [← bc.left_inv i, h]
    · right; rw [← bc.left_inv i, h]
  refine ⟨{
    strictFam := fun X =>
      let y0 := Classical.choose (hlift X)
      let hy0 := Classical.choose_spec (hlift X)
      let hiso0 := Classical.choose_spec hy0
      let heq := Classical.choose hiso0
      { fam := famFn X
        compat := fun i j => by
          rcases hcov_cases i with rfl | rfl <;> rcases hcov_cases j with rfl | rfl
          · rfl
          · dsimp only [objPresheaf]; rw [hfam_i0, hfam_i1]; exact heq
          · dsimp only [objPresheaf]; rw [hfam_i0, hfam_i1]
            have hcomm : S.meet (S.covObj c i1) (S.covObj c i0) = S.meet (S.covObj c i0) (S.covObj c i1) :=
              S.le_antisymm (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
                (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
            have hstep : ∀ (w1 w2 : S.OpenSet) (hw : w1 = w2)
                (h1 : S.le w1 (S.covObj c i1)) (h2 : S.le w1 (S.covObj c i0))
                (h3 : S.le w2 (S.covObj c i0)) (h4 : S.le w2 (S.covObj c i1)),
                (F.res h3).obj y0 = (F.res h4).obj (X.obj i1) →
                (F.res h1).obj (X.obj i1) = (F.res h2).obj y0 := by
              intro w1 w2 hw h1 h2 h3 h4 h; subst hw; exact h.symm
            exact hstep _ _ hcomm _ _ _ _ heq
          · rfl }
    splitIso := splitIsoFn
    splitCompat := fun X i j => by
      let y0 := Classical.choose (hlift X)
      let hy0 := Classical.choose_spec (hlift X)
      let iso0 := Classical.choose hy0
      let hiso0 := Classical.choose_spec hy0
      let heq := Classical.choose hiso0
      have hspec := Classical.choose_spec hiso0
      rcases hcov_cases i with rfl | rfl <;> rcases hcov_cases j with rfl | rfl
      · dsimp only [objPresheaf]; rw [X.phi_diag i0, (F.cat _).comp_id]
        dsimp only [castHom]; rw [(F.cat _).id_comp]
      · dsimp only [objPresheaf]; rw [hiso_i0, hiso_i1]
        dsimp only [compIso, castIso]
        rw [(F.res _).map_comp, map_castHom, map_castHom, (F.cat _).comp_assoc, hspec,
          comp_castHom_castHom]
        exact (comp_castHom_castHom _ _).symm
      · dsimp only [objPresheaf]; rw [hiso_i1, hiso_i0]
        dsimp only [compIso, castIso]
        rw [(F.res _).map_comp, map_castHom, map_castHom]
        rw [phi_inv_eq X i0 i1]
        have hcomm : S.meet (S.covObj c i1) (S.covObj c i0) = S.meet (S.covObj c i0) (S.covObj c i1) :=
          S.le_antisymm (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
            (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
        have hstep : ∀ (w1 w2 : S.OpenSet) (hw : w1 = w2)
            (le_ji : S.le w1 w2)
            (l0 : S.le w2 (S.covObj c i0)) (r1 : S.le w2 (S.covObj c i1))
            (l1 : S.le w1 (S.covObj c i1)) (r0 : S.le w1 (S.covObj c i0))
            (φ : CatIso (F.cat w2) ((F.res l0).obj (X.obj i0)) ((F.res r1).obj (X.obj i1)))
            (heq' : (F.res l0).obj y0 = (F.res r1).obj (X.obj i1))
            (heq_sym : (F.res l1).obj (X.obj i1) = (F.res r0).obj y0)
            (h1 : (F.res le_ji).obj ((F.res l0).obj (X.obj i0)) = (F.res r0).obj (X.obj i0))
            (h2 : (F.res le_ji).obj ((F.res r1).obj (X.obj i1)) = (F.res l1).obj (X.obj i1)),
            (F.cat w2).comp ((F.res l0).map iso0.hom) φ.hom = castHom heq' →
            (F.cat w1).comp (castHom h2.symm) ((F.cat w1).comp ((F.res le_ji).map φ.inv) (castHom h1)) =
            (F.cat w1).comp (castHom heq_sym) ((F.res r0).map iso0.hom) := by
          intro w1 w2 hw le_ji l0 r1 l1 r0 φ heq' heq_sym h1 h2 hsp
          subst hw
          have hmap_inv : (F.res le_ji).map φ.inv =
              (F.cat w1).comp (castHom (F.res_id_obj w1 _))
                ((F.cat w1).comp φ.inv (castHom (F.res_id_obj w1 _).symm)) := by
            have hci : ∀ {a b : (F.cat w1).Obj} (e : a = b),
                (F.cat w1).comp (castHom e) (castHom e.symm) = (F.cat w1).id a := by
              intro a b e; cases e; exact (F.cat w1).id_comp _
            have hm := F.res_id_map w1 φ.inv
            have h' := congrArg (fun k => (F.cat w1).comp k (castHom (F.res_id_obj w1 _).symm)) hm
            rw [(F.cat w1).comp_assoc, hci, (F.cat w1).comp_id] at h'
            rw [h', (F.cat w1).comp_assoc]
          rw [hmap_inv]
          rw [(F.cat w1).comp_assoc, (F.cat w1).comp_assoc, comp_castHom_castHom]
          rw [← (F.cat w1).comp_assoc (castHom h2.symm), comp_castHom_castHom]
          have hr1 : (h2.symm.trans (F.res_id_obj w1 _)) = rfl := rfl
          have hr2 : ((F.res_id_obj w1 _).symm.trans h1) = rfl := rfl
          rw [hr1, hr2]; dsimp only [castHom]; rw [(F.cat w1).id_comp, (F.cat w1).comp_id]
          have hfin := congrArg (fun k => (F.cat w1).comp (castHom heq'.symm)
            ((F.cat w1).comp k φ.inv)) hsp
          rw [(F.cat w1).comp_assoc ((F.res l0).map iso0.hom), φ.hom_inv, (F.cat w1).comp_id] at hfin
          rw [← (F.cat w1).comp_assoc (castHom heq'.symm) (castHom heq'), comp_castHom_castHom] at hfin
          have hr3 : (heq'.symm.trans heq') = rfl := rfl
          rw [hr3] at hfin; dsimp only [castHom] at hfin; rw [(F.cat w1).id_comp] at hfin
          exact hfin.symm
        have hcore := hstep _ _ hcomm
          (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
          (S.meet_le_left (S.covObj c i0) (S.covObj c i1))
          (S.meet_le_right (S.covObj c i0) (S.covObj c i1))
          (S.meet_le_left (S.covObj c i1) (S.covObj c i0))
          (S.meet_le_right (S.covObj c i1) (S.covObj c i0))
          (X.phi i0 i1) heq
          (by
            have haux : ∀ (w1 w2 : S.OpenSet) (hw : w1 = w2)
                (h1 : S.le w1 (S.covObj c i1)) (h2 : S.le w1 (S.covObj c i0))
                (h3 : S.le w2 (S.covObj c i0)) (h4 : S.le w2 (S.covObj c i1)),
                (F.res h3).obj y0 = (F.res h4).obj (X.obj i1) →
                (F.res h1).obj (X.obj i1) = (F.res h2).obj y0 := by
              intro w1 w2 hw h1 h2 h3 h4 h; subst hw; exact h.symm
            exact haux _ _ hcomm _ _ _ _ heq)
          (F.res_comp_obj _ _ _) (F.res_comp_obj _ _ _) hspec
        rw [hcore, ← (F.cat _).comp_assoc, comp_castHom_castHom, ← (F.cat _).comp_assoc]
        congr 1
        exact (comp_castHom_castHom _ _).symm
      · dsimp only [objPresheaf]; rw [X.phi_diag i1, (F.cat _).comp_id]
        dsimp only [castHom]; rw [(F.cat _).id_comp] }⟩

private theorem part5 (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u)
    (hbin : IsBinaryCover S c v0 v1)
    (hfib : IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∨
            IsIsoFibration (F.res (S.meet_le_right v0 v1))) :
    IsJoyalEquiv (nerveMap (descComparison F.toPresheafOfCat u c)) := by
  rcases hbin with ⟨bc⟩
  cases hfib with
  | inl hf =>
    rcases hf with ⟨hf⟩
    exact part5_left F u v0 v1 c bc hf
  | inr hf =>
    rcases hf with ⟨hf⟩
    let bc' : BinaryCoverData S c v1 v0 :=
      { toBool := fun i => !(bc.toBool i)
        ofBool := fun b => bc.ofBool (!b)
        left_inv := fun i => by simp [bc.left_inv]
        right_inv := fun b => by cases b <;> simp [bc.right_inv]
        obj_false := bc.obj_true
        obj_true := bc.obj_false }
    have hcomm : S.meet v1 v0 = S.meet v0 v1 :=
      S.le_antisymm (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
        (S.le_meet (S.meet_le_right _ _) (S.meet_le_left _ _))
    have hfib' : IsoFibrationData (F.res (S.meet_le_left v1 v0)) := by
      have haux : ∀ (w1 w2 : S.OpenSet) (hw : w1 = w2)
          (l1 : S.le w1 v1) (r2 : S.le w2 v1),
          IsoFibrationData (F.res r2) → IsoFibrationData (F.res l1) := by
        intro w1 w2 hw l1 r2 h; subst hw; exact h
      exact haux _ _ hcomm _ _ hf
    exact part5_left F u v1 v0 c bc' hfib'

/-! ### Part 6: Sharpness Witnesses -/

private def bool2Site : MeetSite where
  OpenSet := Bool × Bool
  le a b := (a.1 = true → b.1 = true) ∧ (a.2 = true → b.2 = true)
  meet a b := (a.1 && b.1, a.2 && b.2)
  le_refl _ := ⟨fun h => h, fun h => h⟩
  le_trans h1 h2 := ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  le_antisymm {a b} h1 h2 := by
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp at h1 h2 ⊢
  meet_le_left a b := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp
  meet_le_right a b := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp
  le_meet {w u v} h1 h2 := by
    cases w with | mk w1 w2 => cases u with | mk u1 u2 => cases v with | mk v1 v2 =>
    cases w1 <;> cases w2 <;> cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> simp at h1 h2 ⊢
  Cov u := if u = (true, true) then Unit else Empty
  covIdx {u} c := match u, c with | (true, true), () => Bool | (false, _), c => Empty.elim c | (true, false), c => Empty.elim c
  covObj {u} c i :=
    match u, c, i with
    | (true, true), (), false => (true, false)
    | (true, true), (), true => (false, true)
    | (false, _), c, _ => Empty.elim c
    | (true, false), c, _ => Empty.elim c
  covLe {u} c i := by
    match u, c, i with
    | (true, true), (), false => exact ⟨fun h => h, fun h => Bool.noConfusion h⟩
    | (true, true), (), true => exact ⟨fun h => Bool.noConfusion h, fun h => h⟩
    | (false, _), c, _ => exact Empty.elim c
    | (true, false), c, _ => exact Empty.elim c

private def emptyCat : SmallCat where
  Obj := Empty
  Hom x _ := Empty.elim x
  id x := Empty.elim x
  comp {x} _ _ := Empty.elim x
  id_comp {x} _ := Empty.elim x
  comp_id {x} _ := Empty.elim x
  comp_assoc {x} _ _ _ := Empty.elim x

private def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def constWalkFunctor (b : Bool) : CatFunctor unitCat walkingIsoCat where
  obj _ := b
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def emptyFunctor (C : SmallCat) : CatFunctor emptyCat C where
  obj x := Empty.elim x
  map {x} _ := Empty.elim x
  map_id x := Empty.elim x
  map_comp {x} _ _ := Empty.elim x

private def wit6aPresheaf : PresheafOfCat bool2Site where
  cat u :=
    match u with
    | (false, false) => walkingIsoCat
    | (true, false) => unitCat
    | (false, true) => unitCat
    | (true, true) => emptyCat
  res {u v} h :=
    match u, v with
    | (false, false), (false, false) => idFunctor walkingIsoCat
    | (true, false), (true, false) => idFunctor unitCat
    | (false, true), (false, true) => idFunctor unitCat
    | (true, true), (true, true) => idFunctor emptyCat
    | (true, false), (false, false) => constWalkFunctor false
    | (false, true), (false, false) => constWalkFunctor true
    | (true, true), (true, false) => emptyFunctor unitCat
    | (true, true), (false, true) => emptyFunctor unitCat
    | (true, true), (false, false) => emptyFunctor walkingIsoCat
    | (false, false), (true, false) => absurd (h.1 rfl) Bool.false_ne_true
    | (false, false), (false, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (false, false), (true, true) => absurd (h.1 rfl) Bool.false_ne_true
    | (true, false), (false, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (true, false), (true, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (false, true), (true, false) => absurd (h.1 rfl) Bool.false_ne_true
    | (false, true), (true, true) => absurd (h.1 rfl) Bool.false_ne_true
  res_id_obj u x := by
    match u with
    | (false, false) => rfl
    | (true, false) => rfl
    | (false, true) => rfl
    | (true, true) => exact Empty.elim x
  res_id_map u {x y} f := by
    match u with
    | (false, false) => rfl
    | (true, false) => rfl
    | (false, true) => rfl
    | (true, true) => exact Empty.elim x
  res_comp_obj {u v w} h1 h2 x := by
    match u, v, w with
    | (false, false), (false, false), (false, false) => rfl
    | (true, false), (true, false), (true, false) => rfl
    | (true, false), (true, false), (false, false) => rfl
    | (true, false), (false, false), (false, false) => rfl
    | (false, true), (false, true), (false, true) => rfl
    | (false, true), (false, true), (false, false) => rfl
    | (false, true), (false, false), (false, false) => rfl
    | (true, true), _, _ => exact Empty.elim x
    | (false, false), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (false, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (true, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (false, true), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (false, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
  res_comp_map {u v w} h1 h2 {x y} f := by
    match u, v, w with
    | (false, false), (false, false), (false, false) => rfl
    | (true, false), (true, false), (true, false) => rfl
    | (true, false), (true, false), (false, false) => rfl
    | (true, false), (false, false), (false, false) => rfl
    | (false, true), (false, true), (false, true) => rfl
    | (false, true), (false, true), (false, false) => rfl
    | (false, true), (false, false), (false, false) => rfl
    | (true, true), _, _ => exact Empty.elim x
    | (false, false), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (false, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (true, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (false, true), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (false, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true

private def wit6a : SheafOfCat bool2Site where
  toPresheafOfCat := wit6aPresheaf
  objSheaf :=
    { glue := fun {u} c m =>
        match u, c with
        | (true, true), () => absurd (m.compat false true) Bool.false_ne_true
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_res := fun {u} c m _ =>
        match u, c with
        | (true, true), () => absurd (m.compat false true) Bool.false_ne_true
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_unique := fun {u} c x _ _ =>
        match u, c with
        | (true, true), () => Empty.elim x
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c }
  morSheaf :=
    { glue := fun {u} c m =>
        match u, c with
        | (true, true), () => absurd (congrArg TotalMor.src (m.compat false true)) Bool.false_ne_true
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_res := fun {u} c m _ =>
        match u, c with
        | (true, true), () => absurd (congrArg TotalMor.src (m.compat false true)) Bool.false_ne_true
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_unique := fun {u} c x _ _ =>
        match u, c with
        | (true, true), () => Empty.elim x.src
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c }

private theorem part6a :
    ∃ (S : MeetSite) (F : SheafOfCat S),
      (∀ u : S.OpenSet, IsGroupoid (F.cat u)) ∧ ¬ SatisfiesHomotopyDescent F := by
  refine ⟨bool2Site, wit6a, ?_, ?_⟩
  · intro u x y f
    match u with
    | (false, false) => exact ⟨(), rfl, rfl⟩
    | (true, false) => exact ⟨(), rfl, rfl⟩
    | (false, true) => exact ⟨(), rfl, rfl⟩
    | (true, true) => exact Empty.elim x
  · intro hdesc
    have hst := (part3 bool2Site wit6a).mp hdesc (true, true) ()
    rcases hst with ⟨st⟩
    let X : DescObj wit6a.toPresheafOfCat (u := (true, true)) () :=
      { obj := fun i => match i with | false => () | true => ()
        phi := fun i j =>
          match i, j with
          | false, false => { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
          | false, true => { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
          | true, false => { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
          | true, true => { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl }
        phi_diag := fun i => by cases i <;> rfl
        phi_cocycle := fun i j k => by cases i <;> cases j <;> cases k <;> rfl }
    exact Bool.false_ne_true ((st.strictFam X).compat false true)

private def wit6bPresheaf : PresheafOfCat bool2Site where
  cat u :=
    match u with
    | (false, false) => walkingIsoCat
    | (true, false) => unitCat
    | (false, true) => unitCat
    | (true, true) => unitCat
  res {u v} h :=
    match u, v with
    | (false, false), (false, false) => idFunctor walkingIsoCat
    | (true, false), (true, false) => idFunctor unitCat
    | (false, true), (false, true) => idFunctor unitCat
    | (true, true), (true, true) => idFunctor unitCat
    | (true, false), (false, false) => constWalkFunctor false
    | (false, true), (false, false) => constWalkFunctor false
    | (true, true), (true, false) => idFunctor unitCat
    | (true, true), (false, true) => idFunctor unitCat
    | (true, true), (false, false) => constWalkFunctor false
    | (false, false), (true, false) => absurd (h.1 rfl) Bool.false_ne_true
    | (false, false), (false, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (false, false), (true, true) => absurd (h.1 rfl) Bool.false_ne_true
    | (true, false), (false, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (true, false), (true, true) => absurd (h.2 rfl) Bool.false_ne_true
    | (false, true), (true, false) => absurd (h.1 rfl) Bool.false_ne_true
    | (false, true), (true, true) => absurd (h.1 rfl) Bool.false_ne_true
  res_id_obj u x := by
    match u with
    | (false, false) => rfl
    | (true, false) => rfl
    | (false, true) => rfl
    | (true, true) => rfl
  res_id_map u {x y} f := by
    match u with
    | (false, false) => rfl
    | (true, false) => rfl
    | (false, true) => rfl
    | (true, true) => rfl
  res_comp_obj {u v w} h1 h2 x := by
    match u, v, w with
    | (false, false), (false, false), (false, false) => rfl
    | (true, false), (true, false), (true, false) => rfl
    | (true, false), (true, false), (false, false) => rfl
    | (true, false), (false, false), (false, false) => rfl
    | (false, true), (false, true), (false, true) => rfl
    | (false, true), (false, true), (false, false) => rfl
    | (false, true), (false, false), (false, false) => rfl
    | (true, true), (true, true), (true, true) => rfl
    | (true, true), (true, true), (true, false) => rfl
    | (true, true), (true, true), (false, true) => rfl
    | (true, true), (true, true), (false, false) => rfl
    | (true, true), (true, false), (true, false) => rfl
    | (true, true), (true, false), (false, false) => rfl
    | (true, true), (false, true), (false, true) => rfl
    | (true, true), (false, true), (false, false) => rfl
    | (true, true), (false, false), (false, false) => rfl
    | (false, false), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (false, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (true, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (false, true), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (false, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, true), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
  res_comp_map {u v w} h1 h2 {x y} f := by
    match u, v, w with
    | (false, false), (false, false), (false, false) => rfl
    | (true, false), (true, false), (true, false) => rfl
    | (true, false), (true, false), (false, false) => rfl
    | (true, false), (false, false), (false, false) => rfl
    | (false, true), (false, true), (false, true) => rfl
    | (false, true), (false, true), (false, false) => rfl
    | (false, true), (false, false), (false, false) => rfl
    | (true, true), (true, true), (true, true) => rfl
    | (true, true), (true, true), (true, false) => rfl
    | (true, true), (true, true), (false, true) => rfl
    | (true, true), (true, true), (false, false) => rfl
    | (true, true), (true, false), (true, false) => rfl
    | (true, true), (true, false), (false, false) => rfl
    | (true, true), (false, true), (false, true) => rfl
    | (true, true), (false, true), (false, false) => rfl
    | (true, true), (false, false), (false, false) => rfl
    | (false, false), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (false, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (false, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (true, false), (true, true), _ => exact absurd (h1.2 rfl) Bool.false_ne_true
    | (false, true), (true, _), _ => exact absurd (h1.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, false), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, false), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (false, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (false, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (true, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, true), (true, false), (true, true) => exact absurd (h2.2 rfl) Bool.false_ne_true
    | (true, true), (false, true), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (false, false), (true, _) => exact absurd (h2.1 rfl) Bool.false_ne_true
    | (true, true), (false, false), (false, true) => exact absurd (h2.2 rfl) Bool.false_ne_true

private def wit6b : SheafOfCat bool2Site where
  toPresheafOfCat := wit6bPresheaf
  objSheaf :=
    { glue := fun {u} c _ =>
        match u, c with
        | (true, true), () => ()
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_res := fun {u} c m i => by
        match u, c, i with
        | (true, true), (), false => cases (m.fam false); rfl
        | (true, true), (), true => cases (m.fam true); rfl
        | (false, _), c, _ => exact Empty.elim c
        | (true, false), c, _ => exact Empty.elim c
      glue_unique := fun {u} c x y _ => by
        match u, c with
        | (true, true), () => cases x; cases y; rfl
        | (false, _), c => exact Empty.elim c
        | (true, false), c => exact Empty.elim c }
  morSheaf :=
    { glue := fun {u} c _ =>
        match u, c with
        | (true, true), () => TotalMor.mk () () ()
        | (false, _), c => Empty.elim c
        | (true, false), c => Empty.elim c
      glue_res := fun {u} c m i => by
        match u, c, i with
        | (true, true), (), false => cases (m.fam false); rfl
        | (true, true), (), true => cases (m.fam true); rfl
        | (false, _), c, _ => exact Empty.elim c
        | (true, false), c, _ => exact Empty.elim c
      glue_unique := fun {u} c x y _ => by
        match u, c with
        | (true, true), () => cases x; cases y; rfl
        | (false, _), c => exact Empty.elim c
        | (true, false), c => exact Empty.elim c }

private theorem part6b :
    ∃ (S : MeetSite) (F : SheafOfCat S) (u v0 v1 : S.OpenSet) (c : S.Cov u),
      IsBinaryCover S c v0 v1 ∧
      SatisfiesHomotopyDescent F ∧
      ¬ IsGaunt (F.cat (S.meet v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_left v0 v1)) ∧
      ¬ IsIsoFibration (F.res (S.meet_le_right v0 v1)) := by
  refine ⟨bool2Site, wit6b, (true, true), (true, false), (false, true), (), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨{
      toBool := fun b => b
      ofBool := fun b => b
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      obj_false := rfl
      obj_true := rfl }⟩
  · rw [part3]
    intro u c
    match u, c with
    | (false, _), c => exact Empty.elim c
    | (true, false), c => exact Empty.elim c
    | (true, true), () =>
      refine ⟨{
        strictFam := fun X =>
          { fam := X.obj
            compat := fun i j => by cases i <;> cases j <;> rfl }
        splitIso := fun X i => idIso (wit6b.cat _) (X.obj i)
        splitCompat := fun X i j => by cases i <;> cases j <;> rfl }⟩
  · intro hgaunt
    have ⟨h, _⟩ := hgaunt ({ hom := (), inv := (), hom_inv := rfl, inv_hom := rfl } :
      CatIso walkingIsoCat false true)
    exact Bool.false_ne_true h
  · rintro ⟨hf⟩
    exact Bool.false_ne_true (hf.liftObj_eq () true
      { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl })
  · rintro ⟨hf⟩
    exact Bool.false_ne_true (hf.liftObj_eq () true
      { hom := (), inv := (), hom_inv := rfl, inv_hom := rfl })

end OMA.S_mo_173220

theorem OMA.solution : type_of% @OMA.S_mo_173220.main :=
  ⟨OMA.S_mo_173220.part1,
   OMA.S_mo_173220.part2,
   OMA.S_mo_173220.part3,
   OMA.S_mo_173220.part4,
   OMA.S_mo_173220.part5,
   ⟨OMA.S_mo_173220.part6a, OMA.S_mo_173220.part6b⟩⟩
