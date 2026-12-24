import OMAStatements.S_mo_194071

namespace OMA.S_mo_194071

/-! ### General Helpers -/

private lemma actHom_ext {C : MonCat} {G : MonoidObj C} {X Y : ActObj G}
    {f g : ActHom X Y} (h : f.toHom = g.toHom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private lemma leftQuillen_preserves_cofibrant {C : Cat.{u}} {D : Cat.{u'}}
    {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) (MC : ModelClass C) (MD : ModelClass D)
    (hQ : IsQuillenAdjunction adj MC MD)
    (X : C.Obj) (hX : IsCofibrant MC X) : IsCofibrant MD (L.obj X) := by
  intro a b p hp f
  rcases hX (R.map p) (hQ.2 p hp) (adj.toRight f) with ⟨g, hg⟩
  refine ⟨adj.toLeft g, ?_⟩
  have h1 : adj.toRight (D.comp p (adj.toLeft g)) = adj.toRight f := by
    rw [adj.nat_right, adj.right_inv, hg]
  have h2 := congrArg adj.toLeft h1
  rw [adj.left_inv, adj.left_inv] at h2
  exact h2

/-! ### Part 1: Lifted Adjunction `LG ⊣ RG`, Projective Quillen Adjunction, and Free `G`-Cell -/

private def liftActObj {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (X : ActObj G) : ActObj (liftMonoid M G) where
  carrier := M.L.obj X.carrier
  act := S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)
  act_assoc := by
    dsimp only [liftMonoid]
    have hspL : S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                            (S.cat.id (M.L.obj X.carrier)) =
                S.cat.comp (S.tensorHom (M.L.map G.mul) (S.cat.id (M.L.obj X.carrier)))
                           (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj X.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hspR : S.tensorHom (S.cat.id (M.L.obj G.carrier))
                            (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
                S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map X.act))
                           (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier X.carrier)) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    have hL :
        S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
          (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier))
                       (S.cat.id (M.L.obj X.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp X.act (T.tensorHom G.mul (T.cat.id X.carrier))))
          (S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) X.carrier)
            (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj X.carrier)))) := by
      rw [S.cat.assoc, hspL, ← S.cat.assoc (M.μHom G.carrier X.carrier),
          ← M.L.map_id X.carrier, ← M.μ_nat G.mul (T.cat.id X.carrier),
          M.L.map_id X.carrier, ← S.cat.assoc (M.L.map X.act),
          ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, S.cat.assoc]
    have hR :
        S.cat.comp (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier))
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier))
                                   (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)))
                      (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier))) =
        S.cat.comp (M.L.map (T.cat.comp X.act (T.tensorHom (T.cat.id G.carrier) X.act)))
          (S.cat.comp (M.μHom G.carrier (T.tensorObj G.carrier X.carrier))
            (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier X.carrier))
              (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) (M.L.obj X.carrier)))) := by
      rw [S.cat.assoc, ← S.cat.assoc (M.μHom G.carrier X.carrier), hspR,
          ← S.cat.assoc (M.μHom G.carrier X.carrier),
          ← M.L.map_id G.carrier, ← M.μ_nat (T.cat.id G.carrier) X.act,
          M.L.map_id G.carrier, ← S.cat.assoc (M.L.map X.act),
          ← S.cat.assoc (M.L.map X.act), ← S.cat.assoc (M.L.map X.act),
          ← M.L.map_comp, S.cat.assoc, S.cat.assoc]
    rw [hL, hR, X.act_assoc, M.L.map_comp, M.L.map_comp, S.cat.assoc, S.cat.assoc,
        M.μ_assoc G.carrier G.carrier X.carrier, ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp]
  act_one := by
    dsimp only [liftMonoid]
    have hsp : S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id (M.L.obj X.carrier)) =
               S.cat.comp (S.tensorHom (M.L.map G.one) (S.cat.id (M.L.obj X.carrier)))
                          (S.tensorHom M.εHom (S.cat.id (M.L.obj X.carrier))) := by
      rw [← S.tensor_comp, S.cat.id_comp]
    rw [S.cat.assoc, hsp, ← S.cat.assoc (M.μHom G.carrier X.carrier),
        ← M.L.map_id X.carrier, ← M.μ_nat G.one (T.cat.id X.carrier),
        M.L.map_id X.carrier, ← S.cat.assoc (M.L.map X.act),
        ← S.cat.assoc (M.L.map X.act), ← M.L.map_comp, X.act_one, S.cat.assoc]
    exact M.μ_leftUnit X.carrier

private def liftL {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    CatFunctor (actCat G) (actCat (liftMonoid M G)) where
  obj := liftActObj M G
  map := fun {X Y} f =>
    { toHom := M.L.map f.toHom
      equivar := by
        dsimp only [liftActObj, liftMonoid]
        rw [← S.cat.assoc, ← M.L.map_comp, f.equivar, M.L.map_comp, S.cat.assoc,
            M.μ_nat (T.cat.id G.carrier) f.toHom, M.L.map_id, ← S.cat.assoc] }
  map_id := fun X => actHom_ext (M.L.map_id X.carrier)
  map_comp := fun g f => actHom_ext (M.L.map_comp g.toHom f.toHom)

private def adjCounit {T S : MonCat} (M : MonoidalAdjunction T S) (y : S.cat.Obj) :
    S.cat.Hom (M.L.obj (M.R.obj y)) y :=
  M.adj.toLeft (T.cat.id (M.R.obj y))

private lemma adj_toLeft_eq_counit {T S : MonCat} (M : MonoidalAdjunction T S)
    {x : T.cat.Obj} {y : S.cat.Obj} (g : T.cat.Hom x (M.R.obj y)) :
    M.adj.toLeft g = S.cat.comp (adjCounit M y) (M.L.map g) := by
  have h : M.adj.toRight (M.adj.toLeft g) = M.adj.toRight (S.cat.comp (adjCounit M y) (M.L.map g)) := by
    rw [M.adj.right_inv, M.adj.nat_left, adjCounit, M.adj.right_inv, T.cat.id_comp]
  have h2 := congrArg M.adj.toLeft h
  rw [M.adj.left_inv, M.adj.left_inv] at h2
  exact h2

private lemma adjCounit_nat {T S : MonCat} (M : MonoidalAdjunction T S)
    {y₁ y₂ : S.cat.Obj} (v : S.cat.Hom y₁ y₂) :
    S.cat.comp v (adjCounit M y₁) = S.cat.comp (adjCounit M y₂) (M.L.map (M.R.map v)) := by
  have h : M.adj.toRight (S.cat.comp v (adjCounit M y₁)) =
      M.adj.toRight (S.cat.comp (adjCounit M y₂) (M.L.map (M.R.map v))) := by
    rw [M.adj.nat_right, M.adj.nat_left, adjCounit, adjCounit, M.adj.right_inv, M.adj.right_inv,
        T.cat.comp_id, T.cat.id_comp]
  have h2 := congrArg M.adj.toLeft h
  rw [M.adj.left_inv, M.adj.left_inv] at h2
  exact h2

private lemma adj_toRight_inj {T S : MonCat} (M : MonoidalAdjunction T S)
    {x : T.cat.Obj} {y : S.cat.Obj} {f₁ f₂ : S.cat.Hom (M.L.obj x) y}
    (h : M.adj.toRight f₁ = M.adj.toRight f₂) : f₁ = f₂ := by
  have h2 := congrArg M.adj.toLeft h
  rw [M.adj.left_inv, M.adj.left_inv] at h2
  exact h2

private lemma adj_toLeft_inj {T S : MonCat} (M : MonoidalAdjunction T S)
    {x : T.cat.Obj} {y : S.cat.Obj} {g₁ g₂ : T.cat.Hom x (M.R.obj y)}
    (h : M.adj.toLeft g₁ = M.adj.toLeft g₂) : g₁ = g₂ := by
  have h2 := congrArg M.adj.toRight h
  rw [M.adj.right_inv, M.adj.right_inv] at h2
  exact h2

private def rightActMor {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (Y : ActObj (liftMonoid M G)) :
    T.cat.Hom (T.tensorObj G.carrier (M.R.obj Y.carrier)) (M.R.obj Y.carrier) :=
  M.adj.toRight (S.cat.comp Y.act
    (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier))
      (M.μInv G.carrier (M.R.obj Y.carrier))))

private def liftRActObj {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (Y : ActObj (liftMonoid M G)) : ActObj G where
  carrier := M.R.obj Y.carrier
  act := rightActMor M G Y
  act_assoc := by
    apply adj_toLeft_inj M
    -- Precompose both sides with μ(G⊗G, R Y) ∘ (μ(G, G) ⊗ id)
    let iso : S.cat.Hom (S.tensorObj (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier)) (M.L.obj (M.R.obj Y.carrier)))
        (M.L.obj (T.tensorObj (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))) :=
      S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))
        (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
    let isoInv : S.cat.Hom (M.L.obj (T.tensorObj (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)))
        (S.tensorObj (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier)) (M.L.obj (M.R.obj Y.carrier))) :=
      S.cat.comp (S.tensorHom (M.μInv G.carrier G.carrier) (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
        (M.μInv (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier))
    have hiso : S.cat.comp iso isoInv = S.cat.id _ := by
      dsimp only [iso, isoInv]
      rw [S.cat.assoc, ← S.cat.assoc (S.tensorHom (M.μHom G.carrier G.carrier) _),
          ← S.tensor_comp, M.μ_right_inv, S.cat.id_comp, S.tensor_id, S.cat.id_comp, M.μ_right_inv]
    suffices h : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y) (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier))))) iso =
        S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y)
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) (rightActMor M G Y))
            (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))))) iso by
      have h2 := congrArg (fun k => S.cat.comp k isoInv) h
      rw [S.cat.assoc _ iso isoInv, S.cat.assoc _ iso isoInv, hiso, S.cat.comp_id, S.cat.comp_id] at h2
      exact h2
    let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
    -- Simplify LHS
    have hL : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y) (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier))))) iso =
        S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)) (S.cat.id Y.carrier))
            (S.tensorHom (S.cat.id (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier))) (adjCounit M Y.carrier))) := by
      rw [adj_toLeft_eq_counit, M.L.map_comp, ← S.cat.assoc (adjCounit M Y.carrier), ← adj_toLeft_eq_counit]
      dsimp only [rightActMor, iso]
      change S.cat.comp (S.cat.comp (M.adj.toLeft (M.adj.toRight (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier))))))
            (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))))
          (S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)) (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj (M.R.obj Y.carrier))))) = _
      rw [M.adj.left_inv, S.cat.assoc, S.cat.assoc yAct, S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)),
          ← S.cat.assoc (M.L.map (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier)))),
          M.μ_nat G.mul (T.cat.id (M.R.obj Y.carrier)), M.L.map_id,
          ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
          ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
          M.μ_left_inv, S.cat.id_comp, ← S.cat.assoc,
          ← S.tensor_comp, S.cat.id_comp,
          S.cat.assoc yAct, ← S.tensor_comp, S.cat.id_comp, S.cat.comp_id,
          ← S.tensor_comp, S.cat.comp_id, S.cat.id_comp]
    -- Simplify RHS
    have hR : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y)
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) (rightActMor M G Y))
            (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))))) iso =
        S.cat.comp yAct
          (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
            (S.cat.comp (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)
              (S.tensorHom (S.cat.id (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier))) (adjCounit M Y.carrier)))) := by
      rw [adj_toLeft_eq_counit, M.L.map_comp, ← S.cat.assoc (adjCounit M Y.carrier), ← adj_toLeft_eq_counit]
      dsimp only [rightActMor, iso]
      change S.cat.comp (S.cat.comp (M.adj.toLeft (M.adj.toRight (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier))))))
            (M.L.map (T.cat.comp (T.tensorHom (T.cat.id G.carrier) (rightActMor M G Y)) (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier)))))
          (S.cat.comp (M.μHom (T.tensorObj G.carrier G.carrier) (M.R.obj Y.carrier)) (S.tensorHom (M.μHom G.carrier G.carrier) (S.cat.id (M.L.obj (M.R.obj Y.carrier))))) = _
      rw [M.adj.left_inv, M.L.map_comp, S.cat.assoc, S.cat.assoc, S.cat.assoc, S.cat.assoc,
          M.μ_assoc G.carrier G.carrier (M.R.obj Y.carrier),
          ← S.cat.assoc (M.L.map (T.tensorHom (T.cat.id G.carrier) (rightActMor M G Y))),
          M.μ_nat (T.cat.id G.carrier) (rightActMor M G Y), M.L.map_id,
          ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
          ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
          M.μ_left_inv, S.cat.id_comp,
          ← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)),
          ← S.tensor_comp, S.cat.id_comp, ← adj_toLeft_eq_counit]
      have hact : M.adj.toLeft (rightActMor M G Y) =
          S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier))) :=
        M.adj.left_inv _
      rw [hact]
      have hmid : S.cat.comp
          (S.tensorHom (S.cat.id (M.L.obj G.carrier))
            (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier)))))
          (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.μHom G.carrier (M.R.obj Y.carrier))) =
          S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct)
            (S.tensorHom (S.cat.id (M.L.obj G.carrier))
              (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier))) := by
        rw [← S.tensor_comp, S.cat.id_comp, S.cat.assoc, S.cat.assoc, M.μ_left_inv, S.cat.comp_id,
            ← S.tensor_comp, S.cat.id_comp]
      rw [← S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) _), hmid, S.cat.assoc,
          ← S.assoc_nat (S.cat.id (M.L.obj G.carrier)) (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier),
          S.tensor_id]
    have hYassoc : S.cat.comp yAct (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)) (S.cat.id Y.carrier)) =
        S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct) (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)) :=
      Y.act_assoc
    have hL' : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y) (T.tensorHom G.mul (T.cat.id (M.R.obj Y.carrier))))) iso =
        S.cat.comp (S.cat.comp yAct (S.tensorHom (S.cat.comp (M.L.map G.mul) (M.μHom G.carrier G.carrier)) (S.cat.id Y.carrier)))
          (S.tensorHom (S.cat.id (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier))) (adjCounit M Y.carrier)) := by
      rw [S.cat.assoc]; exact hL
    have hR' : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y)
          (T.cat.comp (T.tensorHom (T.cat.id G.carrier) (rightActMor M G Y))
            (T.assocHom G.carrier G.carrier (M.R.obj Y.carrier))))) iso =
        S.cat.comp (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) yAct) (S.assocHom (M.L.obj G.carrier) (M.L.obj G.carrier) Y.carrier)))
          (S.tensorHom (S.cat.id (S.tensorObj (M.L.obj G.carrier) (M.L.obj G.carrier))) (adjCounit M Y.carrier)) := by
      rw [S.cat.assoc, S.cat.assoc]; exact hR
    rw [hL', hR', hYassoc]
  act_one := by
    apply adj_toLeft_inj M
    let iso : S.cat.Hom (S.tensorObj S.unit (M.L.obj (M.R.obj Y.carrier)))
        (M.L.obj (T.tensorObj T.unit (M.R.obj Y.carrier))) :=
      S.cat.comp (M.μHom T.unit (M.R.obj Y.carrier))
        (S.tensorHom M.εHom (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
    let isoInv : S.cat.Hom (M.L.obj (T.tensorObj T.unit (M.R.obj Y.carrier)))
        (S.tensorObj S.unit (M.L.obj (M.R.obj Y.carrier))) :=
      S.cat.comp (S.tensorHom M.εInv (S.cat.id (M.L.obj (M.R.obj Y.carrier))))
        (M.μInv T.unit (M.R.obj Y.carrier))
    have hiso : S.cat.comp iso isoInv = S.cat.id _ := by
      dsimp only [iso, isoInv]
      rw [S.cat.assoc, ← S.cat.assoc (S.tensorHom M.εHom _),
          ← S.tensor_comp, M.ε_right_inv, S.cat.id_comp, S.tensor_id, S.cat.id_comp, M.μ_right_inv]
    suffices h : S.cat.comp (M.adj.toLeft (T.cat.comp (rightActMor M G Y) (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier))))) iso =
        S.cat.comp (M.adj.toLeft (T.leftUnitor (M.R.obj Y.carrier))) iso by
      have h2 := congrArg (fun k => S.cat.comp k isoInv) h
      rw [S.cat.assoc _ iso isoInv, S.cat.assoc _ iso isoInv, hiso, S.cat.comp_id, S.cat.comp_id] at h2
      exact h2
    rw [adj_toLeft_eq_counit, M.L.map_comp, ← S.cat.assoc (adjCounit M Y.carrier), ← adj_toLeft_eq_counit]
    rw [adj_toLeft_eq_counit (M := M) (T.leftUnitor (M.R.obj Y.carrier))]
    dsimp only [rightActMor, iso]
    let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
    have hYone : S.cat.comp yAct (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier)) =
        S.leftUnitor Y.carrier := Y.act_one
    change S.cat.comp (S.cat.comp (M.adj.toLeft (M.adj.toRight (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier))))))
          (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier)))))
        (S.cat.comp (M.μHom T.unit (M.R.obj Y.carrier)) (S.tensorHom M.εHom (S.cat.id (M.L.obj (M.R.obj Y.carrier))))) =
      S.cat.comp (S.cat.comp (adjCounit M Y.carrier) (M.L.map (T.leftUnitor (M.R.obj Y.carrier))))
        (S.cat.comp (M.μHom T.unit (M.R.obj Y.carrier)) (S.tensorHom M.εHom (S.cat.id (M.L.obj (M.R.obj Y.carrier)))))
    rw [S.cat.assoc (adjCounit M Y.carrier), M.μ_leftUnit (M.R.obj Y.carrier),
        M.adj.left_inv, S.cat.assoc, S.cat.assoc yAct, S.cat.assoc (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)),
        ← S.cat.assoc (M.L.map (T.tensorHom G.one (T.cat.id (M.R.obj Y.carrier)))),
        M.μ_nat G.one (T.cat.id (M.R.obj Y.carrier)), M.L.map_id,
        ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
        ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
        M.μ_left_inv, S.cat.id_comp, ← S.cat.assoc,
        ← S.tensor_comp, S.cat.id_comp,
        S.cat.assoc yAct, ← S.tensor_comp, S.cat.id_comp, S.cat.comp_id]
    have h1 : S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (adjCounit M Y.carrier) =
        S.cat.comp (S.tensorHom (S.cat.comp (M.L.map G.one) M.εHom) (S.cat.id Y.carrier))
          (S.tensorHom (S.cat.id S.unit) (adjCounit M Y.carrier)) := by
      rw [← S.tensor_comp, S.cat.comp_id, S.cat.id_comp]
    rw [h1, ← S.cat.assoc, hYone, S.leftUnitor_nat]

private def liftR {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    CatFunctor (actCat (liftMonoid M G)) (actCat G) where
  obj := liftRActObj M G
  map := fun {Y₁ Y₂} f =>
    { toHom := M.R.map f.toHom
      equivar := by
        change ActObj (liftMonoid M G) at Y₁ Y₂
        change ActHom Y₁ Y₂ at f
        let f0 : S.cat.Hom Y₁.carrier Y₂.carrier := f.toHom
        let y1Act : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y₁.carrier) Y₁.carrier := Y₁.act
        let y2Act : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y₂.carrier) Y₂.carrier := Y₂.act
        have hfEq : S.cat.comp f0 y1Act = S.cat.comp y2Act (S.tensorHom (S.cat.id (M.L.obj G.carrier)) f0) := f.equivar
        change T.cat.comp (M.R.map f0)
            (M.adj.toRight (S.cat.comp y1Act (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y₁.carrier)) (M.μInv G.carrier (M.R.obj Y₁.carrier))))) =
          T.cat.comp
            (M.adj.toRight (S.cat.comp y2Act (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y₂.carrier)) (M.μInv G.carrier (M.R.obj Y₂.carrier)))))
            (T.tensorHom (T.cat.id G.carrier) (M.R.map f0))
        rw [← M.adj.nat_right, ← M.adj.nat_left]
        apply congrArg M.adj.toRight
        rw [← S.cat.assoc, ← S.cat.assoc, hfEq, S.cat.assoc, S.cat.assoc, S.cat.assoc]
        apply congrArg (S.cat.comp y2Act)
        have hμ : S.cat.comp (M.μInv G.carrier (M.R.obj Y₂.carrier))
            (M.L.map (T.tensorHom (T.cat.id G.carrier) (M.R.map f0))) =
            S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map (M.R.map f0)))
              (M.μInv G.carrier (M.R.obj Y₁.carrier)) := by
          have h1 := M.μ_nat (T.cat.id G.carrier) (M.R.map f0)
          rw [M.L.map_id] at h1
          have h2 := congrArg (fun k => S.cat.comp (M.μInv G.carrier (M.R.obj Y₂.carrier))
            (S.cat.comp k (M.μInv G.carrier (M.R.obj Y₁.carrier)))) h1
          rw [S.cat.assoc, S.cat.assoc, M.μ_right_inv, S.cat.comp_id,
              ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y₂.carrier)),
              M.μ_left_inv, S.cat.id_comp] at h2
          exact h2
        rw [S.cat.assoc, hμ, ← S.cat.assoc, ← S.cat.assoc, ← S.tensor_comp, ← S.tensor_comp,
            S.cat.id_comp, adjCounit_nat M f0] }
  map_id := fun Y => actHom_ext (M.R.map_id Y.carrier)
  map_comp := fun g f => actHom_ext (M.R.map_comp g.toHom f.toHom)

private def liftAdj {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T) :
    Adjunction (liftL M G) (liftR M G) where
  toRight := fun {X Y} f =>
    { toHom := M.adj.toRight f.toHom
      equivar := by
        change ActObj G at X
        change ActObj (liftMonoid M G) at Y
        change ActHom (liftActObj M G X) Y at f
        let f0 : S.cat.Hom (M.L.obj X.carrier) Y.carrier := f.toHom
        let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
        have hfEq : S.cat.comp f0 (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
            S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) f0) := f.equivar
        change T.cat.comp (M.adj.toRight f0) X.act =
          T.cat.comp (M.adj.toRight (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier)))))
            (T.tensorHom (T.cat.id G.carrier) (M.adj.toRight f0))
        rw [← M.adj.nat_left, ← M.adj.nat_left]
        apply congrArg M.adj.toRight
        have hμ : S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
            (M.L.map (T.tensorHom (T.cat.id G.carrier) (M.adj.toRight f0))) =
            S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map (M.adj.toRight f0)))
              (M.μInv G.carrier X.carrier) := by
          have h1 := M.μ_nat (T.cat.id G.carrier) (M.adj.toRight f0)
          rw [M.L.map_id] at h1
          have h2 := congrArg (fun k => S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
            (S.cat.comp k (M.μInv G.carrier X.carrier))) h1
          rw [S.cat.assoc, S.cat.assoc, M.μ_right_inv, S.cat.comp_id,
              ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
              M.μ_left_inv, S.cat.id_comp] at h2
          exact h2
        rw [S.cat.assoc, S.cat.assoc, hμ, ← S.cat.assoc (S.tensorHom _ (adjCounit M Y.carrier)),
            ← S.tensor_comp, S.cat.id_comp, ← adj_toLeft_eq_counit, M.adj.left_inv,
            ← S.cat.assoc yAct, ← hfEq, S.cat.assoc, S.cat.assoc, M.μ_right_inv, S.cat.comp_id] }
  toLeft := fun {X Y} g =>
    { toHom := M.adj.toLeft g.toHom
      equivar := by
        change ActObj G at X
        change ActObj (liftMonoid M G) at Y
        change ActHom X (liftRActObj M G Y) at g
        let g0 : T.cat.Hom X.carrier (M.R.obj Y.carrier) := g.toHom
        let yAct : S.cat.Hom (S.tensorObj (M.L.obj G.carrier) Y.carrier) Y.carrier := Y.act
        change S.cat.comp (M.adj.toLeft g0) (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)) =
          S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.adj.toLeft g0))
        suffices h : S.cat.comp (S.cat.comp (M.adj.toLeft g0) (S.cat.comp (M.L.map X.act) (M.μHom G.carrier X.carrier)))
              (M.μInv G.carrier X.carrier) =
            S.cat.comp (S.cat.comp yAct (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.adj.toLeft g0)))
              (M.μInv G.carrier X.carrier) by
          have h2 := congrArg (fun k => S.cat.comp k (M.μHom G.carrier X.carrier)) h
          rw [S.cat.assoc, S.cat.assoc (S.cat.comp yAct _), M.μ_left_inv, S.cat.comp_id, S.cat.comp_id] at h2
          exact h2
        apply adj_toRight_inj M
        rw [S.cat.assoc (M.adj.toLeft g0), S.cat.assoc (M.L.map X.act), M.μ_right_inv,
            S.cat.comp_id, M.adj.nat_left, M.adj.right_inv]
        have hgEq : T.cat.comp g0 X.act =
            T.cat.comp (M.adj.toRight (S.cat.comp yAct (S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (adjCounit M Y.carrier)) (M.μInv G.carrier (M.R.obj Y.carrier)))))
              (T.tensorHom (T.cat.id G.carrier) g0) := g.equivar
        rw [hgEq, ← M.adj.nat_left]
        apply congrArg M.adj.toRight
        rw [S.cat.assoc, S.cat.assoc, S.cat.assoc]
        apply congrArg (S.cat.comp yAct)
        have hμ : S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
            (M.L.map (T.tensorHom (T.cat.id G.carrier) g0)) =
            S.cat.comp (S.tensorHom (S.cat.id (M.L.obj G.carrier)) (M.L.map g0))
              (M.μInv G.carrier X.carrier) := by
          have h2 := M.μ_nat (T.cat.id G.carrier) g0
          rw [M.L.map_id] at h2
          have h3 := congrArg (fun k => S.cat.comp (M.μInv G.carrier (M.R.obj Y.carrier))
            (S.cat.comp k (M.μInv G.carrier X.carrier))) h2
          rw [S.cat.assoc, S.cat.assoc, M.μ_right_inv, S.cat.comp_id,
              ← S.cat.assoc (M.μInv G.carrier (M.R.obj Y.carrier)),
              M.μ_left_inv, S.cat.id_comp] at h3
          exact h3
        rw [hμ, ← S.cat.assoc, ← S.tensor_comp, S.cat.id_comp, ← adj_toLeft_eq_counit] }
  left_inv := fun f => actHom_ext (M.adj.left_inv f.toHom)
  right_inv := fun g => actHom_ext (M.adj.right_inv g.toHom)
  nat_left := fun u f => actHom_ext (M.adj.nat_left u.toHom f.toHom)
  nat_right := fun f v => actHom_ext (M.adj.nat_right f.toHom v.toHom)

private lemma freeMonoidAct_cofibrant {T : MonCat} (G : MonoidObj T) (MT : ModelClass T.cat)
    (hUnit : IsCofibrant MT T.unit) :
    IsCofibrant (projModelClass MT G) (freeMonoidAct G) := by
  intro A B p hp f
  change ActObj G at A B
  change ActHom A B at p
  change ActHom (freeMonoidAct G) B at f
  rcases hUnit p.toHom hp (T.cat.comp f.toHom G.one) with ⟨g0, hg0⟩
  let gHom : T.cat.Hom G.carrier A.carrier :=
    T.cat.comp A.act (T.cat.comp (T.tensorHom (T.cat.id G.carrier) g0) (T.rightUnitorInv G.carrier))
  have hgEq : T.cat.comp gHom G.mul =
      T.cat.comp A.act (T.tensorHom (T.cat.id G.carrier) gHom) := by
    dsimp only [gHom]
    have hru : T.cat.comp (T.rightUnitorInv G.carrier) G.mul =
        T.cat.comp (T.tensorHom G.mul (T.cat.id T.unit)) (T.rightUnitorInv (T.tensorObj G.carrier G.carrier)) := by
      have h1 := T.rightUnitor_nat G.mul
      have h2 := congrArg (fun k => T.cat.comp (T.rightUnitorInv G.carrier)
        (T.cat.comp k (T.rightUnitorInv (T.tensorObj G.carrier G.carrier)))) h1
      rw [T.cat.assoc G.mul, T.rightUnitor_right_inv, T.cat.comp_id,
          ← T.cat.assoc (T.rightUnitorInv G.carrier), ← T.cat.assoc (T.rightUnitorInv G.carrier),
          T.rightUnitor_left_inv, T.cat.id_comp] at h2
      exact h2.symm
    have hru2 : T.cat.comp (T.tensorHom (T.cat.id G.carrier) (T.rightUnitorInv G.carrier)) (T.cat.id _) =
        T.cat.comp (T.assocHom G.carrier G.carrier T.unit) (T.rightUnitorInv (T.tensorObj G.carrier G.carrier)) := by
      rw [T.cat.comp_id]
      have h1 := T.rightUnitor_tensor G.carrier G.carrier
      have h2 := congrArg (fun k => T.cat.comp (T.tensorHom (T.cat.id G.carrier) (T.rightUnitorInv G.carrier))
        (T.cat.comp k (T.rightUnitorInv (T.tensorObj G.carrier G.carrier)))) h1
      rw [T.rightUnitor_right_inv, T.cat.comp_id,
          ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) (T.rightUnitorInv G.carrier)),
          ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) (T.rightUnitorInv G.carrier)),
          ← T.tensor_comp, T.cat.id_comp, T.rightUnitor_left_inv, T.tensor_id, T.cat.id_comp] at h2
      exact h2.symm
    rw [T.cat.assoc, T.cat.assoc, hru, ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) g0),
        ← T.tensor_comp, T.cat.id_comp, T.cat.comp_id]
    have hspL : T.tensorHom G.mul g0 =
        T.cat.comp (T.tensorHom G.mul (T.cat.id A.carrier))
          (T.tensorHom (T.cat.id (T.tensorObj G.carrier G.carrier)) g0) := by
      rw [← T.tensor_comp, T.cat.comp_id, T.cat.id_comp]
    rw [hspL, T.cat.assoc (T.tensorHom G.mul (T.cat.id A.carrier)),
        ← T.cat.assoc A.act (T.tensorHom G.mul (T.cat.id A.carrier)), A.act_assoc,
        T.cat.assoc, T.cat.assoc,
        ← T.cat.assoc (T.assocHom G.carrier G.carrier A.carrier),
        ← T.tensor_id G.carrier G.carrier,
        T.assoc_nat (T.cat.id G.carrier) (T.cat.id G.carrier) g0,
        T.cat.assoc]
    rw [← hru2, T.cat.comp_id, ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) A.act),
        ← T.tensor_comp, T.cat.id_comp, ← T.tensor_comp, T.cat.id_comp, T.cat.assoc A.act]
  refine ⟨⟨gHom, hgEq⟩, actHom_ext ?_⟩
  let f0 : T.cat.Hom G.carrier B.carrier := f.toHom
  have hfEq : T.cat.comp f0 G.mul = T.cat.comp B.act (T.tensorHom (T.cat.id G.carrier) f0) := f.equivar
  have hg0' : T.cat.comp p.toHom g0 = T.cat.comp f0 G.one := hg0
  change T.cat.comp p.toHom gHom = f0
  dsimp only [gHom]
  rw [← T.cat.assoc p.toHom A.act, p.equivar, T.cat.assoc, ← T.cat.assoc (T.tensorHom (T.cat.id G.carrier) p.toHom),
      ← T.tensor_comp, T.cat.id_comp, hg0']
  have hsp : T.tensorHom (T.cat.id G.carrier) (T.cat.comp f0 G.one) =
      T.cat.comp (T.tensorHom (T.cat.id G.carrier) f0) (T.tensorHom (T.cat.id G.carrier) G.one) := by
    rw [← T.tensor_comp, T.cat.id_comp]
  rw [hsp, T.cat.assoc (T.tensorHom (T.cat.id G.carrier) f0),
      ← T.cat.assoc B.act (T.tensorHom (T.cat.id G.carrier) f0), ← hfEq,
      T.cat.assoc f0, ← T.cat.assoc G.mul, G.mul_one, T.rightUnitor_right_inv, T.cat.comp_id]

private lemma part1 {T S : MonCat} (M : MonoidalAdjunction T S) (G : MonoidObj T)
    (MT : ModelClass T.cat) (MS : ModelClass S.cat)
    (hQ : IsQuillenAdjunction M.adj MT MS) :
    ∃ (LG : CatFunctor (actCat G) (actCat (liftMonoid M G)))
      (RG : CatFunctor (actCat (liftMonoid M G)) (actCat G))
      (adjG : Adjunction LG RG),
      CatFunctor.comp (forgetAct G) RG = CatFunctor.comp M.R (forgetAct (liftMonoid M G)) ∧
      IsQuillenAdjunction adjG (projModelClass MT G) (projModelClass MS (liftMonoid M G)) ∧
      (∀ X : (actCat G).Obj,
        IsCofibrant (projModelClass MT G) X →
        IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj X)) ∧
      (IsCofibrant MT T.unit →
        IsCofibrant (projModelClass MT G) (freeMonoidAct G) ∧
        IsCofibrant (projModelClass MS (liftMonoid M G)) (LG.obj (freeMonoidAct G))) := by
  have hQG : IsQuillenAdjunction (liftAdj M G) (projModelClass MT G) (projModelClass MS (liftMonoid M G)) :=
    ⟨fun p hp => hQ.1 p.toHom hp, fun p hp => hQ.2 p.toHom hp⟩
  refine ⟨liftL M G, liftR M G, liftAdj M G, rfl, hQG,
    fun X hX => leftQuillen_preserves_cofibrant (liftAdj M G) _ _ hQG X hX,
    fun hU => ?_⟩
  have hF : IsCofibrant (projModelClass MT G) (freeMonoidAct G) := freeMonoidAct_cofibrant G MT hU
  exact ⟨hF, leftQuillen_preserves_cofibrant (liftAdj M G) _ _ hQG (freeMonoidAct G) hF⟩

/-! ### Part 2: Exact `ℤ[G]`-Augmentation Obstruction for Finite Groups of Order `≥ 2` -/

private def sumFin : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => Int.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin n (fun i => f i.succ))

private lemma sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => Int.add (f i) (g i)) = Int.add (sumFin n f) (sumFin n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    dsimp only [sumFin]
    rw [sumFin_add n]
    change (f ⟨0, Nat.zero_lt_succ n⟩ + g ⟨0, Nat.zero_lt_succ n⟩) +
        (sumFin n (fun i => f i.succ) + sumFin n (fun i => g i.succ)) =
      (f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f i.succ)) +
        (g ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => g i.succ))
    omega

private lemma sumFin_const : ∀ (n : Nat) (c : Int),
    sumFin n (fun _ => c) = Int.mul (Int.ofNat n) c
  | 0, c => by dsimp only [sumFin]; exact (Int.zero_mul c).symm
  | n + 1, c => by
    dsimp only [sumFin]
    rw [sumFin_const n c]
    have h1 : Int.ofNat (n + 1) = Int.add (Int.ofNat n) 1 := rfl
    rw [h1]
    change c + (↑n : Int) * c = ((↑n : Int) + 1) * c
    rw [Int.add_mul, Int.one_mul, Int.add_comm]

private lemma sumFin_single : ∀ (n : Nat) (k : Fin n) (z : Int),
    sumFin n (fun i => if i = k then z else 0) = z
  | 0, k, _ => Fin.elim0 k
  | n + 1, k, z => by
    dsimp only [sumFin]
    refine Fin.cases ?_ (fun m => ?_) k
    · have h00 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      rw [h00]; simp only [↓reduceIte]
      have h0 : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then z else 0) = fun _ => 0 := by
        funext i
        have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
        simp only [hne, ↓reduceIte]
      rw [h0, sumFin_const]
      change z + (↑n : Int) * 0 = z
      rw [Int.mul_zero, Int.add_zero]
    · have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
      simp only [hne, ↓reduceIte]
      have h1 : (fun i : Fin n => if i.succ = m.succ then z else 0) =
          fun i : Fin n => if i = m then z else 0 := by
        funext i
        by_cases h : i = m
        · subst h; simp only [↓reduceIte]
        · have h' : i.succ ≠ m.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp only [h, h', ↓reduceIte]
      rw [h1, sumFin_single n m z]
      exact Int.zero_add z

/-- Swapping `0` and `k` in `sumFin` preserves the sum. -/
private lemma sumFin_swap0 : ∀ (n : Nat) (k : Fin (n + 1)) (f : Fin (n + 1) → Int),
    sumFin (n + 1) (fun i => f (if i = 0 then k else if i = k then 0 else i)) = sumFin (n + 1) f := by
  intro n k f
  refine Fin.cases ?_ (fun m => ?_) k
  · have h1 : (fun i : Fin (n + 1) => f (if i = 0 then 0 else if i = 0 then 0 else i)) = f := by
      funext i; by_cases h : i = 0 <;> simp only [h, ↓reduceIte]
    rw [h1]
  · -- Compare the two sums by separating out index 0 and index m.succ
    have hsplit : ∀ (g : Fin (n + 1) → Int),
        sumFin (n + 1) g = Int.add (g 0) (Int.add (g m.succ)
          (sumFin n (fun i => if i = m then 0 else g i.succ))) := by
      intro g
      dsimp only [sumFin]
      have hdecomp : (fun i : Fin n => g i.succ) =
          fun i : Fin n => Int.add (if i = m then g m.succ else 0) (if i = m then 0 else g i.succ) := by
        funext i
        by_cases h : i = m
        · subst h; simp only [↓reduceIte]; exact (Int.add_zero _).symm
        · simp only [h, ↓reduceIte]; exact (Int.zero_add _).symm
      rw [hdecomp, sumFin_add, sumFin_single]; rfl
    rw [hsplit, hsplit f]
    have hne' : m.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero m
    simp only [↓reduceIte, hne']
    have hrest : (fun i : Fin n => if i = m then 0 else
        f (if i.succ = 0 then m.succ else if i.succ = m.succ then 0 else i.succ)) =
        (fun i : Fin n => if i = m then 0 else f i.succ) := by
      funext i
      by_cases h : i = m
      · simp only [h, ↓reduceIte]
      · have h1 : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
        have h2 : i.succ ≠ m.succ := fun heq => h (Fin.succ_inj.mp heq)
        simp only [h, h1, h2, ↓reduceIte]
    rw [hrest]
    change f m.succ + (f 0 + sumFin n (fun i => if i = m then 0 else f i.succ)) =
      f 0 + (f m.succ + sumFin n (fun i => if i = m then 0 else f i.succ))
    rw [← Int.add_assoc, Int.add_comm (f m.succ) (f 0), Int.add_assoc]

/-- Any bijection on `Fin n` preserves `sumFin`. -/
private lemma sumFin_bijection : ∀ (n : Nat) (π πInv : Fin n → Fin n),
    (∀ i, πInv (π i) = i) → (∀ i, π (πInv i) = i) → ∀ (f : Fin n → Int),
    sumFin n (fun i => f (π i)) = sumFin n f
  | 0, _, _, _, _, _ => rfl
  | n + 1, π, πInv, hL, hR, f => by
    let k := π 0
    let sw : Fin (n + 1) → Fin (n + 1) := fun i => if i = 0 then k else if i = k then 0 else i
    have hsw_inv : ∀ i, sw (sw i) = i := by
      intro i; dsimp only [sw]
      by_cases h0 : i = 0
      · subst h0; by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
      · by_cases hk : i = k
        · subst hk; simp only [h0, ↓reduceIte]
        · simp only [h0, hk, ↓reduceIte]
    have hsw0 : sw k = 0 := by
      dsimp only [sw]; by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
    -- τ := sw ∘ π fixes 0, so restricts to a bijection on Fin n
    let τ : Fin (n + 1) → Fin (n + 1) := fun i => sw (π i)
    let τInv : Fin (n + 1) → Fin (n + 1) := fun i => πInv (sw i)
    have hτ0 : τ 0 = 0 := hsw0
    have hτL : ∀ i, τInv (τ i) = i := fun i => by dsimp only [τ, τInv]; rw [hsw_inv, hL]
    have hτR : ∀ i, τ (τInv i) = i := fun i => by dsimp only [τ, τInv]; rw [hR, hsw_inv]
    have hτ_succ_ne : ∀ i : Fin n, τ i.succ ≠ 0 := by
      intro i h
      have h1 := congrArg τInv h
      rw [hτL] at h1
      have h2 : τInv 0 = 0 := by
        have h3 := congrArg τInv hτ0
        rw [hτL] at h3; exact h3.symm
      rw [h2] at h1
      exact Fin.succ_ne_zero i h1
    have hτInv_succ_ne : ∀ i : Fin n, τInv i.succ ≠ 0 := by
      intro i h
      have h1 := congrArg τ h
      rw [hτR, hτ0] at h1
      exact Fin.succ_ne_zero i h1
    let σ : Fin n → Fin n := fun i => ⟨(τ i.succ).val - 1, by
      have hlt := (τ i.succ).isLt
      have hne := hτ_succ_ne i
      have hpos : 0 < (τ i.succ).val := by
        cases hv : (τ i.succ).val with
        | zero => exact absurd (Fin.ext hv) hne
        | succ m => exact Nat.zero_lt_succ m
      omega⟩
    let σInv : Fin n → Fin n := fun i => ⟨(τInv i.succ).val - 1, by
      have hlt := (τInv i.succ).isLt
      have hne := hτInv_succ_ne i
      have hpos : 0 < (τInv i.succ).val := by
        cases hv : (τInv i.succ).val with
        | zero => exact absurd (Fin.ext hv) hne
        | succ m => exact Nat.zero_lt_succ m
      omega⟩
    have hσ_eq : ∀ i : Fin n, (σ i).succ = τ i.succ := by
      intro i; apply Fin.ext; dsimp only [σ, Fin.succ]
      have hne := hτ_succ_ne i
      have hpos : 0 < (τ i.succ).val := by
        cases hv : (τ i.succ).val with
        | zero => exact absurd (Fin.ext hv) hne
        | succ m => exact Nat.zero_lt_succ m
      exact Nat.sub_add_cancel hpos
    have hσInv_eq : ∀ i : Fin n, (σInv i).succ = τInv i.succ := by
      intro i; apply Fin.ext; dsimp only [σInv, Fin.succ]
      have hne := hτInv_succ_ne i
      have hpos : 0 < (τInv i.succ).val := by
        cases hv : (τInv i.succ).val with
        | zero => exact absurd (Fin.ext hv) hne
        | succ m => exact Nat.zero_lt_succ m
      exact Nat.sub_add_cancel hpos
    have hσL : ∀ i, σInv (σ i) = i := fun i => Fin.succ_inj.mp (by rw [hσInv_eq, hσ_eq, hτL])
    have hσR : ∀ i, σ (σInv i) = i := fun i => Fin.succ_inj.mp (by rw [hσ_eq, hσInv_eq, hτR])
    rw [← sumFin_swap0 n k f]
    have hfsw : (fun i => f (π i)) = fun i => f (sw (τ i)) := by
      funext i; dsimp only [τ]; rw [hsw_inv]
    rw [hfsw]
    dsimp only [sumFin]
    have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, hτ0]
    have htail : (fun i : Fin n => f (sw (τ i.succ))) = fun i : Fin n => f (sw (σ i).succ) := by
      funext i; rw [hσ_eq]
    rw [htail, sumFin_bijection n σ σInv hσL hσR (fun i => f (sw i.succ))]

private def zgRegMod (G : FinGroup) : ZGModule G where
  Carrier := Fin G.order → Int
  zero := fun _ => 0
  add := fun f g i => Int.add (f i) (g i)
  neg := fun f i => Int.neg (f i)
  smul := fun g f i => f (G.mul (G.inv g) i)
  add_assoc := fun f g h => funext fun i => Int.add_assoc (f i) (g i) (h i)
  zero_add := fun f => funext fun i => Int.zero_add (f i)
  add_neg := fun f => funext fun i => Int.add_right_neg (f i)
  add_comm := fun f g => funext fun i => Int.add_comm (f i) (g i)
  smul_one := fun f => funext fun i => by
    have hinv1 : G.inv G.one = G.one := by
      have h := G.mul_one (G.inv G.one)
      rw [G.inv_mul] at h; exact h.symm
    rw [hinv1, G.one_mul]
  smul_mul := fun g h f => funext fun i => by
    have hinv : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
      have h1 := G.mul_assoc (G.inv h) (G.inv g) (G.mul g h)
      rw [← G.mul_assoc (G.inv g) g h, G.inv_mul, G.one_mul, G.inv_mul] at h1
      have h2 := congrArg (fun u => G.mul u (G.inv (G.mul g h))) h1
      rw [G.mul_assoc, G.mul_inv, G.mul_one, G.one_mul] at h2
      exact h2.symm
    rw [hinv, G.mul_assoc]
  smul_add := fun _ _ _ => rfl

private def zgAugHom (G : FinGroup) : ZGModHom (zgRegMod G) (zTrivMod G) where
  toFun := sumFin G.order
  map_add := sumFin_add G.order
  map_smul := fun g f =>
    sumFin_bijection G.order (fun i => G.mul (G.inv g) i) (fun i => G.mul g i)
      (fun i => by rw [← G.mul_assoc, G.mul_inv, G.one_mul])
      (fun i => by rw [← G.mul_assoc, G.inv_mul, G.one_mul]) f

private lemma zgAugHom_surj (G : FinGroup) (z : Int) :
    ∃ f : (zgRegMod G).Carrier, (zgAugHom G).toFun f = z :=
  ⟨fun i => if i = G.one then z else 0, sumFin_single G.order G.one z⟩

private lemma zTrivMod_not_proj (G : FinGroup) (hOrd : 2 ≤ G.order) :
    ¬ IsProjectiveZGMod G (zTrivMod G) := by
  intro hProj
  rcases hProj (zgAugHom G) (zgAugHom_surj G)
    { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl } with ⟨s, hs⟩
  let f : Fin G.order → Int := s.toFun (1 : Int)
  have hconst : ∀ i : Fin G.order, f i = f G.one := by
    intro i
    have hsm := congrFun (s.map_smul i (1 : Int)) i
    dsimp only [zgRegMod, zTrivMod] at hsm
    rw [G.inv_mul] at hsm
    exact hsm
  have hsum : sumFin G.order f = Int.mul (Int.ofNat G.order) (f G.one) := by
    have hf : f = fun _ => f G.one := funext hconst
    rw [hf, sumFin_const]
  have h1 : Int.mul (Int.ofNat G.order) (f G.one) = 1 := by
    rw [← hsum]; exact hs (1 : Int)
  have hlt : (2 : Int) ≤ Int.ofNat G.order := Int.ofNat_le.mpr hOrd
  cases hc : f G.one with
  | ofNat n =>
    rw [hc] at h1
    cases n with
    | zero =>
      change (Int.ofNat G.order) * 0 = 1 at h1
      rw [Int.mul_zero] at h1
      exact absurd h1 (by decide)
    | succ m =>
      have hpos : (1 : Int) ≤ Int.ofNat (m + 1) := Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le m))
      have hmul := Int.mul_le_mul_of_nonneg_left hpos (Int.natCast_nonneg G.order)
      rw [Int.mul_one] at hmul
      have hge := Int.le_trans hlt hmul
      change (↑G.order : Int) * (Int.ofNat (m + 1)) = 1 at h1
      rw [h1] at hge
      exact absurd hge (by decide)
  | negSucc n =>
    rw [hc] at h1
    have hneg : Int.negSucc n ≤ 0 := Int.le_of_lt (Int.negSucc_lt_zero n)
    have hmul := Int.mul_le_mul_of_nonneg_left hneg (Int.natCast_nonneg G.order)
    rw [Int.mul_zero] at hmul
    change (↑G.order : Int) * (Int.negSucc n) = 1 at h1
    rw [h1] at hmul
    exact absurd hmul (by decide)

private lemma zTrivMod_not_cof (G : FinGroup) (hOrd : 2 ≤ G.order) :
    ¬ IsCofibrant (zgModProjClass G) (zTrivMod G) := by
  intro hCof
  apply zTrivMod_not_proj G hOrd
  intro A B p hp f
  rcases hCof p ⟨hp, hp⟩ f with ⟨s, hs⟩
  exact ⟨s, fun x => congrArg (fun k : ZGModHom (zTrivMod G) B => k.toFun x) hs⟩

private lemma part2_obstruction (G : FinGroup) (hOrd : 2 ≤ G.order)
    {C D : Cat.{0}} (MC : ModelClass C) (MD : ModelClass D)
    (LG : CatFunctor C D) (RG : CatFunctor D C) (adjG : Adjunction LG RG)
    (H : CatFunctor D (zgModCat G)) (pt : C.Obj)
    (hQ : IsQuillenAdjunction adjG MC MD)
    (hH : ∀ X : D.Obj, IsCofibrant MD X → IsCofibrant (zgModProjClass G) (H.obj X))
    (hpt : H.obj (LG.obj pt) = zTrivMod G) :
    ¬ IsCofibrant MC pt := by
  intro hCof
  have hL : IsCofibrant MD (LG.obj pt) := leftQuillen_preserves_cofibrant adjG MC MD hQ pt hCof
  have hHL : IsCofibrant (zgModProjClass G) (H.obj (LG.obj pt)) := hH (LG.obj pt) hL
  rw [hpt] at hHL
  exact zTrivMod_not_cof G hOrd hHL

/-! ### Part 3: Sharp Boundary (`|G| = 1` and Injective/Underlying Target) -/

private def natScale {G : FinGroup} (A : ZGModule G) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, a => A.add (natScale A n a) a

private lemma natScale_add {G : FinGroup} (A : ZGModule G) (a : A.Carrier) (m n : Nat) :
    natScale A (m + n) a = A.add (natScale A m a) (natScale A n a) := by
  induction n with
  | zero => rw [Nat.add_zero]; dsimp only [natScale]; rw [A.add_comm, A.zero_add]
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [natScale]
    rw [ih, A.add_assoc]

private lemma zmod_add_zero {G : FinGroup} (A : ZGModule G) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma zmod_neg_add {G : FinGroup} (A : ZGModule G) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

private lemma zmod_add_left_cancel {G : FinGroup} (A : ZGModule G) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, zmod_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private lemma zmod_eq_neg {G : FinGroup} (A : ZGModule G) {x y : A.Carrier}
    (h : A.add x y = A.zero) : y = A.neg x := by
  apply zmod_add_left_cancel A (x := x); rw [h, A.add_neg]

private lemma zmod_neg_add_distrib {G : FinGroup} (A : ZGModule G) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply (zmod_eq_neg A ?_).symm
  rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc, A.add_neg,
      zmod_add_zero, A.add_neg]

private def intScale {G : FinGroup} (A : ZGModule G) (z : Int) (a : A.Carrier) : A.Carrier :=
  match z with
  | Int.ofNat n => natScale A n a
  | Int.negSucc n => A.neg (natScale A (n + 1) a)

private lemma intScale_add {G : FinGroup} (A : ZGModule G) (a : A.Carrier) (x y : Int) :
    intScale A (Int.add x y) a = A.add (intScale A x a) (intScale A y a) := by
  have hsub : ∀ (m n : Nat), intScale A (Int.sub (Int.ofNat m) (Int.ofNat n)) a =
      A.add (natScale A m a) (A.neg (natScale A n a)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have hEq : Int.sub (Int.ofNat (n + k)) (Int.ofNat n) = Int.ofNat k := by
        change (↑(n + k) : Int) - ↑n = ↑k; omega
      rw [hEq]; dsimp only [intScale]
      rw [natScale_add, A.add_comm (natScale A n a), A.add_assoc, A.add_neg, zmod_add_zero]
    · have hlt : m < n := Nat.lt_of_not_le h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have hEq : Int.sub (Int.ofNat m) (Int.ofNat (m + 1 + k)) = Int.negSucc k := by
        change (↑m : Int) - ↑(m + 1 + k) = Int.negSucc k; omega
      rw [hEq]; dsimp only [intScale]
      have h1 : m + 1 + k = m + (k + 1) := by omega
      rw [h1, natScale_add A a m (k + 1), zmod_neg_add_distrib, ← A.add_assoc, A.add_neg, A.zero_add]
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      exact natScale_add A a m n
    | negSucc n =>
      have h1 : Int.add (Int.ofNat m) (Int.negSucc n) = Int.sub (Int.ofNat m) (Int.ofNat (n + 1)) := by
        change (↑m : Int) + Int.negSucc n = ↑m - ↑(n + 1); omega
      rw [h1]; exact hsub m (n + 1)
  | negSucc m =>
    cases y with
    | ofNat n =>
      have h1 : Int.add (Int.negSucc m) (Int.ofNat n) = Int.sub (Int.ofNat n) (Int.ofNat (m + 1)) := by
        change Int.negSucc m + (↑n : Int) = ↑n - ↑(m + 1); omega
      rw [h1, A.add_comm]; exact hsub n (m + 1)
    | negSucc n =>
      have h1 : Int.add (Int.negSucc m) (Int.negSucc n) = Int.negSucc (m + n + 1) := by
        change Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1); omega
      rw [h1]; dsimp only [intScale]
      have h2 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h2, natScale_add, zmod_neg_add_distrib]

private lemma zgModHom_map_zero {G : FinGroup} {A B : ZGModule G} (p : ZGModHom A B) :
    p.toFun A.zero = B.zero := by
  apply zmod_add_left_cancel B (x := p.toFun A.zero)
  rw [← p.map_add, A.zero_add, zmod_add_zero]

private lemma zgModHom_map_neg {G : FinGroup} {A B : ZGModule G} (p : ZGModHom A B) (x : A.Carrier) :
    p.toFun (A.neg x) = B.neg (p.toFun x) := by
  apply zmod_eq_neg B
  rw [← p.map_add, A.add_neg, zgModHom_map_zero]

private lemma zgModHom_map_intScale {G : FinGroup} {A B : ZGModule G} (p : ZGModHom A B)
    (z : Int) (a : A.Carrier) :
    p.toFun (intScale A z a) = intScale B z (p.toFun a) := by
  have hnat : ∀ n, p.toFun (natScale A n a) = natScale B n (p.toFun a) := by
    intro n; induction n with
    | zero => exact zgModHom_map_zero p
    | succ k ih => dsimp only [natScale]; rw [p.map_add, ih]
  cases z with
  | ofNat n => exact hnat n
  | negSucc n => dsimp only [intScale]; rw [zgModHom_map_neg, hnat]

private lemma trivialGroup_proj :
    IsProjectiveZGMod trivialGroup (zTrivMod trivialGroup) := by
  intro A B p hp f
  rcases hp (f.toFun (1 : Int)) with ⟨a, ha⟩
  let s : ZGModHom (zTrivMod trivialGroup) A :=
    { toFun := fun z => intScale A z a
      map_add := fun x y => intScale_add A a x y
      map_smul := fun g z => by
        have hg : g = trivialGroup.one :=
          Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp g.isLt))
        rw [hg, A.smul_one]; rfl }
  refine ⟨s, fun z => ?_⟩
  dsimp only [s]
  rw [zgModHom_map_intScale p z a, ha]
  have hf := zgModHom_map_intScale f z (1 : Int)
  have h1 : intScale (zTrivMod trivialGroup) z (1 : Int) = z := by
    have hnat : ∀ n, natScale (zTrivMod trivialGroup) n (1 : Int) = Int.ofNat n := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => dsimp only [natScale]; rw [ih]; change (↑k : Int) + 1 = ↑(k + 1); omega
    cases z with
    | ofNat n => exact hnat n
    | negSucc n => dsimp only [intScale]; rw [hnat]; change -(↑(n + 1) : Int) = Int.negSucc n; omega
  rw [h1] at hf
  exact hf.symm

private lemma trivialGroup_cof :
    IsCofibrant (zgModProjClass trivialGroup) (zTrivMod trivialGroup) := by
  intro A B p hp f
  rcases trivialGroup_proj p hp.1 f with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  cases f; cases s; cases p
  dsimp only [zgModCat] at hs ⊢
  congr; funext x; exact hs x

end OMA.S_mo_194071

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_194071.main :=
  ⟨fun M G MT MS hQ => OMA.S_mo_194071.part1 M G MT MS hQ,
   ⟨fun G hOrd => ⟨OMA.S_mo_194071.zTrivMod_not_proj G hOrd, OMA.S_mo_194071.zTrivMod_not_cof G hOrd⟩,
    OMA.S_mo_194071.zTrivMod_not_proj OMA.S_mo_194071.z2Group (Nat.le_refl 2),
    fun G hOrd _ _ MC MD LG RG adjG H pt hQ hH hpt =>
      OMA.S_mo_194071.part2_obstruction G hOrd MC MD LG RG adjG H pt hQ hH hpt⟩,
   ⟨⟨OMA.S_mo_194071.trivialGroup_proj, OMA.S_mo_194071.trivialGroup_cof⟩,
    fun M _ MT MS _ _ _ hQ hU =>
      OMA.S_mo_194071.leftQuillen_preserves_cofibrant M.adj MT MS hQ _ hU⟩⟩
