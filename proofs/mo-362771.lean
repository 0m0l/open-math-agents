import OMAStatements.S_mo_362771

namespace OMA.S_mo_362771_Proof

open OMA.S_mo_362771

/-! ### `homCast` and basic category / CCC lemmas -/

private theorem homCast_rfl {C : Cat} {X Y : C.Obj} (f : C.Hom X Y) :
    homCast rfl rfl f = f := rfl

private theorem homCast_eq_of_iso {C : Cat} {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') {f : C.Hom X Y} {g : C.Hom X' Y'}
    (h : f = homCast hX.symm hY.symm g) :
    homCast hX hY f = g := by
  subst hX; subst hY; exact h

private theorem homCast_comp_left {C : Cat} {X Y Z Z' : C.Obj}
    (hZ : Z = Z') (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (homCast rfl hZ g) f = homCast rfl hZ (C.comp g f) := by
  subst hZ; rfl

private theorem homCast_prodMap_right {C : CCC} {X Y Z Z' : C.toCat.Obj}
    (hZ : Z = Z') (g : C.toCat.Hom Y Z) :
    C.prodMap (C.toCat.id X) (homCast (C := C.toCat) rfl hZ g) =
      homCast (C := C.toCat) rfl (congrArg (C.prod X) hZ) (C.prodMap (C.toCat.id X) g) := by
  subst hZ; rfl

private theorem homCast_prodMap {C : CCC} {X Y X' Y' X'' Y'' : C.toCat.Obj}
    (hX : X' = X'') (hY : Y' = Y'') (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') :
    C.prodMap (homCast (C := C.toCat) rfl hX f) (homCast (C := C.toCat) rfl hY g) =
      homCast (C := C.toCat) rfl (by rw [hX, hY]) (C.prodMap f g) := by
  subst hX; subst hY; rfl

private theorem homCast_expMap_right {C : CCC} {X Y Z Z' : C.toCat.Obj}
    (hZ : Z = Z') (g : C.toCat.Hom Y Z) :
    C.expMap (C.toCat.id X) (homCast (C := C.toCat) rfl hZ g) =
      homCast (C := C.toCat) rfl (congrArg (C.exp X) hZ) (C.expMap (C.toCat.id X) g) := by
  subst hZ; rfl

private def isoRefl (C : Cat) (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private def isoSymm {C : Cat} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : Cat} {X Y Z : C.Obj}
    (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp e₂.hom e₁.hom
  inv := C.comp e₁.inv e₂.inv
  hom_inv := by
    rw [C.assoc, ← C.assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv]
  inv_hom := by
    rw [C.assoc, ← C.assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]

private theorem iso_hom_cancel_left {C : Cat} {X Y Z : C.Obj}
    (e : CatIso C Y Z) {f g : C.Hom X Y}
    (h : C.comp e.hom f = C.comp e.hom g) : f = g := by
  have h1 := congrArg (C.comp e.inv) h
  rw [← C.assoc, ← C.assoc, e.inv_hom, C.id_comp, C.id_comp] at h1
  exact h1

private theorem iso_hom_cancel_right {C : Cat} {X Y Z : C.Obj}
    (e : CatIso C X Y) {f g : C.Hom Y Z}
    (h : C.comp f e.hom = C.comp g e.hom) : f = g := by
  have h1 := congrArg (fun k => C.comp k e.inv) h
  rw [C.assoc, C.assoc, e.hom_inv, C.comp_id, C.comp_id] at h1
  exact h1

section CCCLemmas

variable (C : CCC)

private theorem pair_ext {W X Y : C.toCat.Obj} {h₁ h₂ : C.toCat.Hom W (C.prod X Y)}
    (h1 : C.toCat.comp C.fst h₁ = C.toCat.comp C.fst h₂)
    (h2 : C.toCat.comp C.snd h₁ = C.toCat.comp C.snd h₂) : h₁ = h₂ := by
  rw [← C.pair_uniq h₁, ← C.pair_uniq h₂, h1, h2]

private theorem comp_pair {V W X Y : C.toCat.Obj}
    (f : C.toCat.Hom W X) (g : C.toCat.Hom W Y) (k : C.toCat.Hom V W) :
    C.toCat.comp (C.pair f g) k = C.pair (C.toCat.comp f k) (C.toCat.comp g k) := by
  apply pair_ext
  · rw [← C.toCat.assoc, C.fst_pair, C.fst_pair]
  · rw [← C.toCat.assoc, C.snd_pair, C.snd_pair]

private theorem fst_prodMap {X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') :
    C.toCat.comp C.fst (C.prodMap f g) = C.toCat.comp f C.fst :=
  C.fst_pair _ _

private theorem snd_prodMap {X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') :
    C.toCat.comp C.snd (C.prodMap f g) = C.toCat.comp g C.snd :=
  C.snd_pair _ _

private theorem fst_pair_comp {W V X Y : C.toCat.Obj}
    (f : C.toCat.Hom W X) (g : C.toCat.Hom W Y) (h : C.toCat.Hom V W) :
    C.toCat.comp C.fst (C.toCat.comp (C.pair f g) h) = C.toCat.comp f h := by
  rw [← C.toCat.assoc, C.fst_pair]

private theorem snd_pair_comp {W V X Y : C.toCat.Obj}
    (f : C.toCat.Hom W X) (g : C.toCat.Hom W Y) (h : C.toCat.Hom V W) :
    C.toCat.comp C.snd (C.toCat.comp (C.pair f g) h) = C.toCat.comp g h := by
  rw [← C.toCat.assoc, C.snd_pair]

private theorem fst_prodMap_comp {V X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') (h : C.toCat.Hom V (C.prod X Y)) :
    C.toCat.comp C.fst (C.toCat.comp (C.prodMap f g) h) = C.toCat.comp f (C.toCat.comp C.fst h) := by
  rw [← C.toCat.assoc, fst_prodMap, C.toCat.assoc]

private theorem snd_prodMap_comp {V X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') (h : C.toCat.Hom V (C.prod X Y)) :
    C.toCat.comp C.snd (C.toCat.comp (C.prodMap f g) h) = C.toCat.comp g (C.toCat.comp C.snd h) := by
  rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc]

private theorem prodMap_pair {W X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y')
    (u : C.toCat.Hom W X) (v : C.toCat.Hom W Y) :
    C.toCat.comp (C.prodMap f g) (C.pair u v) = C.pair (C.toCat.comp f u) (C.toCat.comp g v) := by
  apply pair_ext
  · rw [← C.toCat.assoc, fst_prodMap, C.toCat.assoc, C.fst_pair, C.fst_pair]
  · rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc, C.snd_pair, C.snd_pair]

private theorem prodMap_id (X Y : C.toCat.Obj) :
    C.prodMap (C.toCat.id X) (C.toCat.id Y) = C.toCat.id (C.prod X Y) := by
  apply pair_ext
  · rw [fst_prodMap, C.toCat.id_comp, C.toCat.comp_id]
  · rw [snd_prodMap, C.toCat.id_comp, C.toCat.comp_id]

private theorem prodMap_comp {X X' X'' Y Y' Y'' : C.toCat.Obj}
    (f₂ : C.toCat.Hom X' X'') (g₂ : C.toCat.Hom Y' Y'')
    (f₁ : C.toCat.Hom X X') (g₁ : C.toCat.Hom Y Y') :
    C.toCat.comp (C.prodMap f₂ g₂) (C.prodMap f₁ g₁) =
      C.prodMap (C.toCat.comp f₂ f₁) (C.toCat.comp g₂ g₁) := by
  apply pair_ext
  · rw [← C.toCat.assoc, fst_prodMap, C.toCat.assoc, fst_prodMap, fst_prodMap, C.toCat.assoc]
  · rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc, snd_prodMap, snd_prodMap, C.toCat.assoc]

private def isoProd {X X' Y Y' : C.toCat.Obj}
    (e₁ : CatIso C.toCat X X') (e₂ : CatIso C.toCat Y Y') :
    CatIso C.toCat (C.prod X Y) (C.prod X' Y') where
  hom := C.prodMap e₁.hom e₂.hom
  inv := C.prodMap e₁.inv e₂.inv
  hom_inv := by rw [prodMap_comp, e₁.hom_inv, e₂.hom_inv, prodMap_id]
  inv_hom := by rw [prodMap_comp, e₁.inv_hom, e₂.inv_hom, prodMap_id]

private theorem curry_ext {W X Y : C.toCat.Obj} {g₁ g₂ : C.toCat.Hom W (C.exp X Y)}
    (h : C.toCat.comp C.eval (C.prodMap g₁ (C.toCat.id X)) =
      C.toCat.comp C.eval (C.prodMap g₂ (C.toCat.id X))) : g₁ = g₂ := by
  have h1 : C.prodMap g₁ (C.toCat.id X) = C.pair (C.toCat.comp g₁ C.fst) C.snd := by
    apply pair_ext
    · rw [fst_prodMap, C.fst_pair]
    · rw [snd_prodMap, C.toCat.id_comp, C.snd_pair]
  have h2 : C.prodMap g₂ (C.toCat.id X) = C.pair (C.toCat.comp g₂ C.fst) C.snd := by
    apply pair_ext
    · rw [fst_prodMap, C.fst_pair]
    · rw [snd_prodMap, C.toCat.id_comp, C.snd_pair]
  rw [h1, h2] at h
  rw [← C.curry_uniq g₁, ← C.curry_uniq g₂, h]

private theorem eval_prodMap_curry {W X Y : C.toCat.Obj} (f : C.toCat.Hom (C.prod W X) Y) :
    C.toCat.comp C.eval (C.prodMap (C.curry f) (C.toCat.id X)) = f := by
  have h1 : C.prodMap (C.curry f) (C.toCat.id X) = C.pair (C.toCat.comp (C.curry f) C.fst) C.snd := by
    apply pair_ext
    · rw [fst_prodMap, C.fst_pair]
    · rw [snd_prodMap, C.toCat.id_comp, C.snd_pair]
  rw [h1]
  exact C.eval_curry f

private theorem curry_nat {V W X Y : C.toCat.Obj}
    (f : C.toCat.Hom (C.prod W X) Y) (k : C.toCat.Hom V W) :
    C.toCat.comp (C.curry f) k = C.curry (C.toCat.comp f (C.prodMap k (C.toCat.id X))) := by
  apply curry_ext
  rw [eval_prodMap_curry]
  have h1 : C.prodMap (C.toCat.comp (C.curry f) k) (C.toCat.id X) =
      C.toCat.comp (C.prodMap (C.curry f) (C.toCat.id X)) (C.prodMap k (C.toCat.id X)) := by
    rw [prodMap_comp, C.toCat.id_comp]
  rw [h1, ← C.toCat.assoc, eval_prodMap_curry]

private theorem eval_prodMap_expMap {X X' Y Y' : C.toCat.Obj}
    (f : C.toCat.Hom X' X) (g : C.toCat.Hom Y Y') :
    C.toCat.comp C.eval (C.prodMap (C.expMap f g) (C.toCat.id X')) =
      C.toCat.comp g (C.toCat.comp C.eval (C.prodMap (C.toCat.id (C.exp X Y)) f)) :=
  eval_prodMap_curry C _

private theorem expMap_id (X Y : C.toCat.Obj) :
    C.expMap (C.toCat.id X) (C.toCat.id Y) = C.toCat.id (C.exp X Y) := by
  apply curry_ext
  rw [eval_prodMap_expMap, prodMap_id, C.toCat.id_comp, C.toCat.comp_id]

private theorem expMap_comp {X X' X'' Y Y' Y'' : C.toCat.Obj}
    (f₁ : C.toCat.Hom X' X) (f₂ : C.toCat.Hom X'' X')
    (g₁ : C.toCat.Hom Y Y') (g₂ : C.toCat.Hom Y' Y'') :
    C.toCat.comp (C.expMap f₂ g₂) (C.expMap f₁ g₁) =
      C.expMap (C.toCat.comp f₁ f₂) (C.toCat.comp g₂ g₁) := by
  apply curry_ext
  rw [eval_prodMap_expMap]
  have h1 : C.prodMap (C.toCat.comp (C.expMap f₂ g₂) (C.expMap f₁ g₁)) (C.toCat.id X'') =
      C.toCat.comp (C.prodMap (C.expMap f₂ g₂) (C.toCat.id X''))
        (C.prodMap (C.expMap f₁ g₁) (C.toCat.id X'')) := by
    rw [prodMap_comp, C.toCat.id_comp]
  rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, C.toCat.assoc, C.toCat.assoc, prodMap_comp,
    C.toCat.id_comp, C.toCat.comp_id]
  have h2 : C.prodMap (C.expMap f₁ g₁) f₂ =
      C.toCat.comp (C.prodMap (C.expMap f₁ g₁) (C.toCat.id X')) (C.prodMap (C.toCat.id (C.exp X Y)) f₂) := by
    rw [prodMap_comp, C.toCat.comp_id, C.toCat.id_comp]
  rw [h2, C.toCat.assoc g₂, ← C.toCat.assoc C.eval, eval_prodMap_expMap, C.toCat.assoc,
    C.toCat.assoc C.eval, prodMap_comp, C.toCat.id_comp, ← C.toCat.assoc, ← C.toCat.assoc]

private def isoExp {X X' Y Y' : C.toCat.Obj}
    (e₁ : CatIso C.toCat X X') (e₂ : CatIso C.toCat Y Y') :
    CatIso C.toCat (C.exp X Y) (C.exp X' Y') where
  hom := C.expMap e₁.inv e₂.hom
  inv := C.expMap e₁.hom e₂.inv
  hom_inv := by rw [expMap_comp, e₁.hom_inv, e₂.hom_inv, expMap_id]
  inv_hom := by rw [expMap_comp, e₁.inv_hom, e₂.inv_hom, expMap_id]

/-! ### Canonical monoidal & exponential isomorphisms in `C` -/

private def isoUnitLeft (X : C.toCat.Obj) : CatIso C.toCat (C.prod C.terminal X) X where
  hom := C.snd
  inv := C.pair (C.termMap X) (C.toCat.id X)
  hom_inv := C.snd_pair _ _
  inv_hom := by
    apply pair_ext
    · exact C.term_uniq _ _
    · rw [← C.toCat.assoc, C.snd_pair, C.toCat.id_comp, C.toCat.comp_id]

private def isoUnitRight (X : C.toCat.Obj) : CatIso C.toCat (C.prod X C.terminal) X where
  hom := C.fst
  inv := C.pair (C.toCat.id X) (C.termMap X)
  hom_inv := C.fst_pair _ _
  inv_hom := by
    apply pair_ext
    · rw [← C.toCat.assoc, C.fst_pair, C.toCat.id_comp, C.toCat.comp_id]
    · exact C.term_uniq _ _

private def isoAssoc (X Y Z : C.toCat.Obj) :
    CatIso C.toCat (C.prod (C.prod X Y) Z) (C.prod X (C.prod Y Z)) where
  hom := C.pair (C.toCat.comp C.fst C.fst) (C.pair (C.toCat.comp C.snd C.fst) C.snd)
  inv := C.pair (C.pair C.fst (C.toCat.comp C.fst C.snd)) (C.toCat.comp C.snd C.snd)
  hom_inv := by
    apply pair_ext
    · rw [← C.toCat.assoc, C.fst_pair, C.toCat.assoc, C.fst_pair, C.fst_pair, C.toCat.comp_id]
    · apply pair_ext
      · rw [← C.toCat.assoc, ← C.toCat.assoc, C.toCat.assoc C.fst C.snd, C.snd_pair, C.fst_pair,
          C.toCat.assoc, C.fst_pair, C.snd_pair, C.toCat.comp_id]
      · rw [← C.toCat.assoc, ← C.toCat.assoc, C.toCat.assoc C.snd C.snd, C.snd_pair, C.snd_pair,
          C.snd_pair, C.toCat.comp_id]
  inv_hom := by
    apply pair_ext
    · apply pair_ext
      · rw [← C.toCat.assoc, ← C.toCat.assoc, C.toCat.assoc C.fst C.fst, C.fst_pair, C.fst_pair,
          C.fst_pair, C.toCat.comp_id]
      · rw [← C.toCat.assoc, ← C.toCat.assoc, C.toCat.assoc C.snd C.fst, C.fst_pair, C.snd_pair,
          C.toCat.assoc, C.snd_pair, C.fst_pair, C.toCat.comp_id]
    · rw [← C.toCat.assoc, C.snd_pair, C.toCat.assoc, C.snd_pair, C.snd_pair, C.toCat.comp_id]

private def isoExpUnitLeft (X : C.toCat.Obj) : CatIso C.toCat (C.exp C.terminal X) X where
  hom := C.toCat.comp C.eval (C.pair (C.toCat.id (C.exp C.terminal X)) (C.termMap _))
  inv := C.curry C.fst
  hom_inv := by
    rw [C.toCat.assoc, comp_pair, C.toCat.id_comp]
    have h1 : C.pair (C.curry (C.fst (X := X) (Y := C.terminal)))
        (C.toCat.comp (C.termMap (C.exp C.terminal X)) (C.curry (C.fst (X := X) (Y := C.terminal)))) =
        C.toCat.comp (C.prodMap (C.curry (C.fst (X := X) (Y := C.terminal))) (C.toCat.id C.terminal))
          (C.pair (C.toCat.id X) (C.termMap X)) := by
      rw [prodMap_pair, C.toCat.comp_id, C.toCat.id_comp]
      congr 1
      exact C.term_uniq _ _
    rw [h1, ← C.toCat.assoc, eval_prodMap_curry, C.fst_pair]
  inv_hom := by
    apply curry_ext
    rw [curry_nat, eval_prodMap_curry]
    have h1 : C.toCat.comp C.fst (C.prodMap (C.toCat.comp C.eval
        (C.pair (C.toCat.id (C.exp C.terminal X)) (C.termMap _))) (C.toCat.id C.terminal)) =
        C.toCat.comp C.eval (C.toCat.comp (C.pair (C.toCat.id (C.exp C.terminal X)) (C.termMap _)) C.fst) := by
      rw [fst_prodMap, C.toCat.assoc]
    rw [h1, comp_pair, C.toCat.id_comp]
    have h2 : C.pair C.fst (C.toCat.comp (C.termMap _) C.fst) =
        C.prodMap (C.toCat.id (C.exp C.terminal X)) (C.toCat.id C.terminal) := by
      apply pair_ext
      · rw [C.fst_pair, fst_prodMap, C.toCat.id_comp]
      · exact C.term_uniq _ _
    rw [h2]

private def isoExpProdLeft (X Y Z : C.toCat.Obj) :
    CatIso C.toCat (C.exp (C.prod X Y) Z) (C.exp X (C.exp Y Z)) where
  hom := C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C _ X Y).hom))
  inv := C.curry (C.toCat.comp C.eval
    (C.pair (C.toCat.comp C.eval (C.pair C.fst (C.toCat.comp C.fst C.snd)))
      (C.toCat.comp C.snd C.snd)))
  hom_inv := by
    apply curry_ext
    apply curry_ext
    let k : C.toCat.Hom (C.exp X (C.exp Y Z)) (C.exp (C.prod X Y) Z) :=
      C.curry (C.toCat.comp C.eval
        (C.pair (C.toCat.comp C.eval (C.pair C.fst (C.toCat.comp C.fst C.snd)))
          (C.toCat.comp C.snd C.snd)))
    change C.toCat.comp C.eval (C.prodMap (C.toCat.comp C.eval
      (C.prodMap (C.toCat.comp (C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C _ X Y).hom))) k)
        (C.toCat.id X))) (C.toCat.id Y)) = _
    rw [curry_nat, eval_prodMap_curry, curry_nat, eval_prodMap_curry]
    have h1 : C.toCat.comp (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)
        (C.prodMap (C.prodMap k (C.toCat.id X)) (C.toCat.id Y)) =
        C.toCat.comp C.eval (C.toCat.comp (C.prodMap k (C.toCat.id (C.prod X Y)))
          (isoAssoc C (C.exp X (C.exp Y Z)) X Y).hom) := by
      rw [C.toCat.assoc]
      congr 1
      dsimp [isoAssoc]
      apply pair_ext
      · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      · apply pair_ext
        · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
        · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    rw [h1, ← C.toCat.assoc, eval_prodMap_curry]
    rw [C.toCat.assoc]
    congr 1
    apply pair_ext
    · rw [← C.toCat.assoc, C.fst_pair, C.toCat.assoc]
      have h2 : C.toCat.comp (C.pair C.fst (C.toCat.comp C.fst C.snd))
          (isoAssoc C (C.exp X (C.exp Y Z)) X Y).hom =
          C.toCat.comp (C.prodMap (C.toCat.id (C.exp X (C.exp Y Z))) (C.toCat.id X)) C.fst := by
        dsimp [isoAssoc]
        apply pair_ext
        · rw [← C.toCat.assoc, C.fst_pair, C.fst_pair, ← C.toCat.assoc, fst_prodMap, C.toCat.id_comp]
        · rw [← C.toCat.assoc, C.snd_pair, C.toCat.assoc, C.snd_pair, C.fst_pair,
            ← C.toCat.assoc, snd_prodMap, C.toCat.id_comp]
      rw [h2, ← C.toCat.assoc, prodMap_id, C.toCat.comp_id, fst_prodMap]
    · dsimp [isoAssoc]
      rw [← C.toCat.assoc, C.snd_pair, C.toCat.assoc, C.snd_pair, C.snd_pair,
        snd_prodMap, C.toCat.id_comp]
  inv_hom := by
    apply curry_ext
    rw [curry_nat, eval_prodMap_curry, prodMap_id, C.toCat.comp_id]
    have h1 : C.toCat.comp (C.pair (C.toCat.comp C.eval (C.pair C.fst (C.toCat.comp C.fst C.snd)))
        (C.toCat.comp C.snd C.snd))
        (C.prodMap (C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)))
          (C.toCat.id (C.prod X Y))) =
        C.toCat.comp (C.prodMap (C.curry (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom))
          (C.toCat.id Y))
          (C.pair (C.pair C.fst (C.toCat.comp C.fst C.snd)) (C.toCat.comp C.snd C.snd)) := by
      apply pair_ext
      · rw [← C.toCat.assoc, C.fst_pair, C.toCat.assoc, comp_pair]
        have h2 : C.pair (C.toCat.comp C.fst
            (C.prodMap (C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)))
              (C.toCat.id (C.prod X Y))))
            (C.toCat.comp (C.toCat.comp C.fst C.snd)
            (C.prodMap (C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)))
              (C.toCat.id (C.prod X Y)))) =
            C.toCat.comp (C.prodMap (C.curry (C.curry (C.toCat.comp C.eval (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)))
              (C.toCat.id X))
              (C.pair C.fst (C.toCat.comp C.fst C.snd)) := by
          apply pair_ext
          · rw [C.fst_pair, fst_prodMap, ← C.toCat.assoc C.fst, fst_prodMap, C.toCat.assoc, C.fst_pair]
          · rw [C.snd_pair, ← C.toCat.assoc, snd_prodMap, C.toCat.id_comp, C.snd_pair,
              C.toCat.assoc, snd_prodMap, C.toCat.id_comp]
        rw [h2, ← C.toCat.assoc, eval_prodMap_curry, ← C.toCat.assoc, fst_prodMap,
          C.toCat.assoc, C.fst_pair]
      · rw [← C.toCat.assoc, C.snd_pair, C.toCat.assoc, snd_prodMap, C.toCat.id_comp,
          ← C.toCat.assoc, snd_prodMap, C.toCat.id_comp, C.snd_pair]
    rw [C.toCat.assoc, h1, ← C.toCat.assoc, eval_prodMap_curry, C.toCat.assoc]
    have h3 : C.toCat.comp (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom
        (C.pair (C.pair C.fst (C.toCat.comp C.fst C.snd)) (C.toCat.comp C.snd C.snd)) =
        C.toCat.id (C.prod (C.exp (C.prod X Y) Z) (C.prod X Y)) :=
      (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom_inv
    rw [h3, C.toCat.comp_id]

private def isoExpUnitRight (X : C.toCat.Obj) : CatIso C.toCat (C.exp X C.terminal) C.terminal where
  hom := C.termMap _
  inv := C.curry (C.termMap _)
  hom_inv := C.term_uniq _ _
  inv_hom := by
    apply curry_ext
    exact C.term_uniq _ _

private def isoExpProdRight (X Y Z : C.toCat.Obj) :
    CatIso C.toCat (C.exp X (C.prod Y Z)) (C.prod (C.exp X Y) (C.exp X Z)) where
  hom := C.pair (C.expMap (C.toCat.id X) C.fst) (C.expMap (C.toCat.id X) C.snd)
  inv := C.curry (C.pair
    (C.toCat.comp C.eval (C.prodMap C.fst (C.toCat.id X)))
    (C.toCat.comp C.eval (C.prodMap C.snd (C.toCat.id X))))
  hom_inv := by
    let k : C.toCat.Hom (C.prod (C.exp X Y) (C.exp X Z)) (C.exp X (C.prod Y Z)) :=
      C.curry (C.pair
        (C.toCat.comp C.eval (C.prodMap C.fst (C.toCat.id X)))
        (C.toCat.comp C.eval (C.prodMap C.snd (C.toCat.id X))))
    apply pair_ext
    · rw [← C.toCat.assoc, C.fst_pair, C.toCat.comp_id]
      apply curry_ext
      have h1 : C.prodMap (C.toCat.comp (C.expMap (C.toCat.id X) C.fst) k) (C.toCat.id X) =
          C.toCat.comp (C.prodMap (C.expMap (C.toCat.id X) C.fst) (C.toCat.id X))
            (C.prodMap k (C.toCat.id X)) := by
        rw [prodMap_comp, C.toCat.id_comp]
      rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, prodMap_id, C.toCat.comp_id,
        C.toCat.assoc, eval_prodMap_curry, C.fst_pair]
    · rw [← C.toCat.assoc, C.snd_pair, C.toCat.comp_id]
      apply curry_ext
      have h1 : C.prodMap (C.toCat.comp (C.expMap (C.toCat.id X) C.snd) k) (C.toCat.id X) =
          C.toCat.comp (C.prodMap (C.expMap (C.toCat.id X) C.snd) (C.toCat.id X))
            (C.prodMap k (C.toCat.id X)) := by
        rw [prodMap_comp, C.toCat.id_comp]
      rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, prodMap_id, C.toCat.comp_id,
        C.toCat.assoc, eval_prodMap_curry, C.snd_pair]
  inv_hom := by
    apply curry_ext
    rw [curry_nat, eval_prodMap_curry, comp_pair, prodMap_id, C.toCat.comp_id]
    apply pair_ext
    · rw [C.fst_pair, C.toCat.assoc, prodMap_comp, C.fst_pair, C.toCat.id_comp,
        eval_prodMap_expMap, prodMap_id, C.toCat.comp_id]
    · rw [C.snd_pair, C.toCat.assoc, prodMap_comp, C.snd_pair, C.toCat.id_comp,
        eval_prodMap_expMap, prodMap_id, C.toCat.comp_id]

/-! ### Naturality of the canonical isomorphisms -/

private theorem nat_unitLeft {X X' : C.toCat.Obj} (f : C.toCat.Hom X X') :
    C.toCat.comp (isoUnitLeft C X').hom (C.prodMap (C.toCat.id C.terminal) f) =
      C.toCat.comp f (isoUnitLeft C X).hom :=
  snd_prodMap C _ _

private theorem nat_unitRight {X X' : C.toCat.Obj} (f : C.toCat.Hom X X') :
    C.toCat.comp (isoUnitRight C X').hom (C.prodMap f (C.toCat.id C.terminal)) =
      C.toCat.comp f (isoUnitRight C X).hom :=
  fst_prodMap C _ _

private theorem nat_assoc {X X' Y Y' Z Z' : C.toCat.Obj}
    (f : C.toCat.Hom X X') (g : C.toCat.Hom Y Y') (h : C.toCat.Hom Z Z') :
    C.toCat.comp (isoAssoc C X' Y' Z').hom (C.prodMap (C.prodMap f g) h) =
      C.toCat.comp (C.prodMap f (C.prodMap g h)) (isoAssoc C X Y Z).hom := by
  dsimp [isoAssoc]
  apply pair_ext
  · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
  · apply pair_ext
    · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]

private theorem nat_expUnitLeft {X X' : C.toCat.Obj} (f : C.toCat.Hom X X') :
    C.toCat.comp (isoExpUnitLeft C X').hom (C.expMap (C.toCat.id C.terminal) f) =
      C.toCat.comp f (isoExpUnitLeft C X).hom := by
  change C.toCat.comp (C.toCat.comp C.eval (C.pair (C.toCat.id _) (C.termMap _)))
      (C.expMap (C.toCat.id C.terminal) f) =
    C.toCat.comp f (C.toCat.comp C.eval (C.pair (C.toCat.id _) (C.termMap _)))
  rw [C.toCat.assoc, comp_pair, C.toCat.id_comp]
  have h1 : C.pair (C.expMap (C.toCat.id C.terminal) f)
      (C.toCat.comp (C.termMap _) (C.expMap (C.toCat.id C.terminal) f)) =
      C.toCat.comp (C.prodMap (C.expMap (C.toCat.id C.terminal) f) (C.toCat.id C.terminal))
        (C.pair (C.toCat.id _) (C.termMap _)) := by
    rw [prodMap_pair, C.toCat.comp_id, C.toCat.id_comp]
    congr 1
    exact C.term_uniq _ _
  rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, prodMap_id, C.toCat.comp_id, C.toCat.assoc]

private theorem nat_expProdLeft {X X' Y Y' Z Z' : C.toCat.Obj}
    (f : C.toCat.Hom X' X) (g : C.toCat.Hom Y' Y) (h : C.toCat.Hom Z Z') :
    C.toCat.comp (isoExpProdLeft C X' Y' Z').hom (C.expMap (C.prodMap f g) h) =
      C.toCat.comp (C.expMap f (C.expMap g h)) (isoExpProdLeft C X Y Z).hom := by
  apply curry_ext
  apply curry_ext
  have hL : C.toCat.comp C.eval
      (C.prodMap (C.toCat.comp C.eval
        (C.prodMap (C.toCat.comp (isoExpProdLeft C X' Y' Z').hom (C.expMap (C.prodMap f g) h))
          (C.toCat.id X'))) (C.toCat.id Y')) =
      C.toCat.comp h (C.toCat.comp C.eval
        (C.toCat.comp (C.prodMap (C.toCat.id (C.exp (C.prod X Y) Z)) (C.prodMap f g))
          (isoAssoc C (C.exp (C.prod X Y) Z) X' Y').hom)) := by
    dsimp [isoExpProdLeft]
    rw [curry_nat, eval_prodMap_curry, curry_nat, eval_prodMap_curry, C.toCat.assoc]
    have hstep := nat_assoc C (C.expMap (C.prodMap f g) h) (C.toCat.id X') (C.toCat.id Y')
    rw [prodMap_id] at hstep
    rw [hstep, ← C.toCat.assoc, eval_prodMap_expMap, C.toCat.assoc, C.toCat.assoc]
  have hR : C.toCat.comp C.eval
      (C.prodMap (C.toCat.comp C.eval
        (C.prodMap (C.toCat.comp (C.expMap f (C.expMap g h)) (isoExpProdLeft C X Y Z).hom)
          (C.toCat.id X'))) (C.toCat.id Y')) =
      C.toCat.comp h (C.toCat.comp C.eval
        (C.toCat.comp (C.prodMap (C.toCat.id (C.exp (C.prod X Y) Z)) (C.prodMap f g))
          (isoAssoc C (C.exp (C.prod X Y) Z) X' Y').hom)) := by
    have h1 : C.prodMap (C.toCat.comp (C.expMap f (C.expMap g h)) (isoExpProdLeft C X Y Z).hom)
        (C.toCat.id X') =
        C.toCat.comp (C.prodMap (C.expMap f (C.expMap g h)) (C.toCat.id X'))
          (C.prodMap (isoExpProdLeft C X Y Z).hom (C.toCat.id X')) := by
      rw [prodMap_comp, C.toCat.id_comp]
    rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, C.toCat.assoc, C.toCat.assoc, prodMap_comp,
      C.toCat.id_comp, C.toCat.comp_id]
    have h2 : C.prodMap (C.toCat.comp (C.expMap g h)
        (C.toCat.comp C.eval (C.prodMap (isoExpProdLeft C X Y Z).hom f))) (C.toCat.id Y') =
        C.toCat.comp (C.prodMap (C.expMap g h) (C.toCat.id Y'))
          (C.prodMap (C.toCat.comp C.eval (C.prodMap (isoExpProdLeft C X Y Z).hom f))
            (C.toCat.id Y')) := by
      rw [prodMap_comp, C.toCat.id_comp]
    rw [h2, ← C.toCat.assoc, eval_prodMap_expMap, C.toCat.assoc, C.toCat.assoc, prodMap_comp,
      C.toCat.id_comp, C.toCat.comp_id]
    have h3 : C.prodMap (isoExpProdLeft C X Y Z).hom f =
        C.toCat.comp (C.prodMap (isoExpProdLeft C X Y Z).hom (C.toCat.id X))
          (C.prodMap (C.toCat.id (C.exp (C.prod X Y) Z)) f) := by
      rw [prodMap_comp, C.toCat.comp_id, C.toCat.id_comp]
    dsimp [isoExpProdLeft] at h3 ⊢
    rw [h3, ← C.toCat.assoc C.eval, eval_prodMap_curry, curry_nat]
    let m4 := C.curry (C.toCat.comp (C.toCat.comp C.eval
          (isoAssoc C (C.exp (C.prod X Y) Z) X Y).hom)
        (C.prodMap (C.prodMap (C.toCat.id (C.exp (C.prod X Y) Z)) f) (C.toCat.id Y)))
    have h4 : C.prodMap m4 g =
        C.toCat.comp (C.prodMap m4 (C.toCat.id Y))
          (C.prodMap (C.toCat.id (C.prod (C.exp (C.prod X Y) Z) X')) g) := by
      rw [prodMap_comp, C.toCat.comp_id, C.toCat.id_comp]
    rw [h4, ← C.toCat.assoc C.eval]
    dsimp only [m4]
    rw [eval_prodMap_curry, C.toCat.assoc, C.toCat.assoc, prodMap_comp,
      C.toCat.id_comp, C.toCat.comp_id]
    have h5 := nat_assoc C (C.toCat.id (C.exp (C.prod X Y) Z)) f g
    rw [← C.toCat.assoc, h5, C.toCat.assoc]
  exact hL.trans hR.symm

private theorem nat_expProdRight {X X' Y Y' Z Z' : C.toCat.Obj}
    (f : C.toCat.Hom X' X) (g : C.toCat.Hom Y Y') (h : C.toCat.Hom Z Z') :
    C.toCat.comp (isoExpProdRight C X' Y' Z').hom (C.expMap f (C.prodMap g h)) =
      C.toCat.comp (C.prodMap (C.expMap f g) (C.expMap f h)) (isoExpProdRight C X Y Z).hom := by
  dsimp [isoExpProdRight]
  apply pair_ext
  · rw [← C.toCat.assoc, C.fst_pair, expMap_comp, C.toCat.comp_id, fst_prodMap,
      ← C.toCat.assoc C.fst, fst_prodMap, C.toCat.assoc, C.fst_pair, expMap_comp, C.toCat.id_comp]
  · rw [← C.toCat.assoc, C.snd_pair, expMap_comp, C.toCat.comp_id, snd_prodMap,
      ← C.toCat.assoc C.snd, snd_prodMap, C.toCat.assoc, C.snd_pair, expMap_comp, C.toCat.id_comp]

end CCCLemmas

/-! ### Free `CCCAlg` normal forms `NF α` -/

private inductive Tree (α : Type) : Type
  | atom : α → Tree α
  | arr : Tree α → Tree α → Tree α

private abbrev NF (α : Type) : Type := List (Tree α)

private def expTree {α : Type} : NF α → Tree α → Tree α
  | [], t => t
  | a :: as, t => Tree.arr a (expTree as t)

private abbrev expNF {α : Type} (N₁ N₂ : NF α) : NF α :=
  N₂.map (expTree N₁)

private theorem expTree_append {α : Type} (N₁ N₂ : NF α) (t : Tree α) :
    expTree (N₁ ++ N₂) t = expTree N₁ (expTree N₂ t) := by
  induction N₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, expTree, ih]

private theorem expNF_nil_left {α : Type} (N : NF α) : expNF [] N = N := by
  induction N with
  | nil => rfl
  | cons t ts ih => simp only [expNF, List.map_cons, expTree] at ih ⊢; exact congrArg (List.cons t) ih

private theorem expNF_append_left {α : Type} (N₁ N₂ N₃ : NF α) :
    expNF (N₁ ++ N₂) N₃ = expNF N₁ (expNF N₂ N₃) := by
  induction N₃ with
  | nil => rfl
  | cons t ts ih =>
    simp only [expNF, List.map_cons, expTree_append] at ih ⊢
    exact congrArg (List.cons _) ih

private theorem expNF_nil_right {α : Type} (N : NF α) : expNF N [] = [] := rfl

private theorem expNF_append_right {α : Type} (N₁ N₂ N₃ : NF α) :
    expNF N₁ (N₂ ++ N₃) = expNF N₁ N₂ ++ expNF N₁ N₃ :=
  List.map_append

private theorem cccAlgHom_ext {A B : CCCAlg} {φ ψ : CCCAlgHom A B}
    (h : ∀ x : A.carrier, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ; cases ψ
  simp only [CCCAlgHom.mk.injEq]
  funext x
  exact h x

private def evalTree {α : Type} (B : CCCAlg) (f : α → B.carrier) : Tree α → B.carrier
  | Tree.atom a => f a
  | Tree.arr s t => B.exp (evalTree B f s) (evalTree B f t)

private def evalNF {α : Type} (B : CCCAlg) (f : α → B.carrier) : NF α → B.carrier
  | [] => B.one
  | t :: ts => B.mul (evalTree B f t) (evalNF B f ts)

private theorem evalNF_append {α : Type} (B : CCCAlg) (f : α → B.carrier) (N₁ N₂ : NF α) :
    evalNF B f (N₁ ++ N₂) = B.mul (evalNF B f N₁) (evalNF B f N₂) := by
  induction N₁ with
  | nil => simp [evalNF, B.one_mul]
  | cons t ts ih => simp [evalNF, ih, B.mul_assoc]

private theorem evalTree_expTree {α : Type} (B : CCCAlg) (f : α → B.carrier)
    (N : NF α) (t : Tree α) :
    evalTree B f (expTree N t) = B.exp (evalNF B f N) (evalTree B f t) := by
  induction N with
  | nil => simp [expTree, evalNF, B.exp_one_left]
  | cons a as ih => simp [expTree, evalTree, evalNF, ih, B.exp_mul_left]

private theorem evalNF_expNF {α : Type} (B : CCCAlg) (f : α → B.carrier) (N₁ N₂ : NF α) :
    evalNF B f (expNF N₁ N₂) = B.exp (evalNF B f N₁) (evalNF B f N₂) := by
  induction N₂ with
  | nil => simp [expNF, evalNF, B.exp_one_right]
  | cons t ts ih =>
    simp only [expNF, List.map_cons, evalNF, evalTree_expTree, B.exp_mul_right] at ih ⊢
    rw [ih]

private theorem isFree_NF_alg (α : Type) (A : CCCAlg)
    (hcar : A.carrier = NF α)
    (hone : A.one = hcar ▸ ([] : NF α))
    (hmul : ∀ x y : NF α, hcar ▸ (A.mul (hcar.symm ▸ x) (hcar.symm ▸ y)) = x ++ y)
    (hexp : ∀ x y : NF α, hcar ▸ (A.exp (hcar.symm ▸ x) (hcar.symm ▸ y)) = expNF x y) :
    IsFreeCCCAlg α A := by
  cases A with
  | mk carrier one mul exp one_mul mul_one mul_assoc exp_one_left exp_mul_left exp_one_right exp_mul_right =>
    dsimp only at hcar hone hmul hexp
    subst hcar
    dsimp only at hone hmul hexp
    refine ⟨fun a => [Tree.atom a], fun B f => ?_⟩
    let φ : CCCAlgHom
        ⟨NF α, one, mul, exp, one_mul, mul_one, mul_assoc, exp_one_left, exp_mul_left,
          exp_one_right, exp_mul_right⟩ B :=
      { toFun := evalNF B f
        map_one := by dsimp only; rw [hone]; rfl
        map_mul := fun x y => by dsimp only; rw [hmul x y, evalNF_append]
        map_exp := fun x y => by dsimp only; rw [hexp x y, evalNF_expNF] }
    refine ⟨φ, fun a => by simp [φ, evalNF, evalTree, B.mul_one], fun ψ hψ => ?_⟩
    apply cccAlgHom_ext
    have htree : ∀ t : Tree α, ψ.toFun [t] = evalTree B f t := by
      intro t
      induction t with
      | atom a => exact hψ a
      | arr s t ihs iht =>
        have hsing : [Tree.arr s t] = exp [s] [t] := by
          rw [hexp [s] [t]]; rfl
        rw [hsing, ψ.map_exp, ihs, iht]; rfl
    intro N
    induction N with
    | nil =>
      change ψ.toFun [] = B.one
      rw [← hone]
      exact ψ.map_one
    | cons t ts ih =>
      have hcons : t :: ts = mul [t] ts := by rw [hmul [t] ts]; rfl
      rw [hcons, ψ.map_mul, htree t, ih]
      dsimp only [φ]
      rw [hmul [t] ts]
      rfl

/-! ### Interpretation `I`, canonical isomorphisms `μ` and `ε`, and coherence -/

section Strictification

variable (C : CCC)

private def interpTree : Tree C.toCat.Obj → C.toCat.Obj
  | Tree.atom a => a
  | Tree.arr s t => C.exp (interpTree s) (interpTree t)

private def interp : NF C.toCat.Obj → C.toCat.Obj
  | [] => C.terminal
  | t :: ts => C.prod (interpTree C t) (interp ts)

private def mu : ∀ (N₁ N₂ : NF C.toCat.Obj),
    CatIso C.toCat (C.prod (interp C N₁) (interp C N₂)) (interp C (N₁ ++ N₂))
  | [], N₂ => isoUnitLeft C (interp C N₂)
  | t :: ts, N₂ =>
    isoTrans (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂))
      (isoProd C (isoRefl C.toCat (interpTree C t)) (mu ts N₂))

private theorem mu_nil_left (N : NF C.toCat.Obj) :
    (mu C [] N).hom = (isoUnitLeft C (interp C N)).hom := rfl

private theorem mu_nil_right (N : NF C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_nil N)) (mu C N []).hom =
      (isoUnitRight C (interp C N)).hom := by
  induction N with
  | nil => exact C.term_uniq _ _
  | cons t ts ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_nil (t :: ts)))
        (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts []).hom)
          (isoAssoc C (interpTree C t) (interp C ts) C.terminal).hom) =
        C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t))
            (homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_nil ts)) (mu C ts []).hom))
          (isoAssoc C (interpTree C t) (interp C ts) C.terminal).hom := by
      rw [homCast_prodMap_right]
      dsimp only [interp, List.cons_append]
      rw [homCast_comp_left]
    change homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_nil (t :: ts)))
      (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts []).hom)
        (isoAssoc C (interpTree C t) (interp C ts) C.terminal).hom) = C.fst
    rw [hstep, ih]
    dsimp only [isoUnitRight, isoAssoc, interp]
    apply pair_ext
    · rw [← C.toCat.assoc, fst_prodMap, C.toCat.id_comp, C.fst_pair]
    · rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc, C.snd_pair, C.fst_pair]

private theorem mu_assoc (N₁ N₂ N₃ : NF C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_assoc N₁ N₂ N₃))
      (C.toCat.comp (mu C (N₁ ++ N₂) N₃).hom (C.prodMap (mu C N₁ N₂).hom (C.toCat.id (interp C N₃)))) =
      C.toCat.comp (mu C N₁ (N₂ ++ N₃)).hom
        (C.toCat.comp (C.prodMap (C.toCat.id (interp C N₁)) (mu C N₂ N₃).hom)
          (isoAssoc C (interp C N₁) (interp C N₂) (interp C N₃)).hom) := by
  induction N₁ with
  | nil =>
    dsimp only [List.nil_append, expTree]
    rw [homCast_rfl]
    change C.toCat.comp (mu C N₂ N₃).hom (C.prodMap C.snd (C.toCat.id (interp C N₃))) =
      C.toCat.comp C.snd (C.toCat.comp (C.prodMap (C.toCat.id C.terminal) (mu C N₂ N₃).hom)
        (isoAssoc C C.terminal (interp C N₂) (interp C N₃)).hom)
    dsimp [isoAssoc]
    rw [← C.toCat.assoc C.snd, snd_prodMap, C.toCat.assoc, C.snd_pair]
    congr 1
    apply pair_ext
    · rw [fst_prodMap, C.fst_pair]
    · rw [snd_prodMap, C.toCat.id_comp, C.snd_pair]
  | cons t ts ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_assoc (t :: ts) N₂ N₃))
        (C.toCat.comp
          (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C (ts ++ N₂) N₃).hom)
            (isoAssoc C (interpTree C t) (interp C (ts ++ N₂)) (interp C N₃)).hom)
          (C.prodMap (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₂).hom)
              (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂)).hom)
            (C.toCat.id (interp C N₃)))) =
        C.toCat.comp
          (C.prodMap (C.toCat.id (interpTree C t))
            (homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_assoc ts N₂ N₃))
              (C.toCat.comp (mu C (ts ++ N₂) N₃).hom (C.prodMap (mu C ts N₂).hom (C.toCat.id (interp C N₃))))))
          (C.toCat.comp (isoAssoc C (interpTree C t) (C.prod (interp C ts) (interp C N₂)) (interp C N₃)).hom
            (C.prodMap (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂)).hom (C.toCat.id (interp C N₃)))) := by
      rw [homCast_prodMap_right, homCast_comp_left]
      congr 1
      have hsplit : C.prodMap
          (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₂).hom)
            (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂)).hom)
          (C.toCat.id (interp C N₃)) =
          C.toCat.comp (C.prodMap (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₂).hom) (C.toCat.id (interp C N₃)))
            (C.prodMap (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂)).hom (C.toCat.id (interp C N₃))) := by
        rw [prodMap_comp, C.toCat.id_comp]
      dsimp only [interp, List.cons_append]
      rw [hsplit, C.toCat.assoc, ← C.toCat.assoc (isoAssoc C _ _ _).hom,
        nat_assoc C (C.toCat.id _) (mu C ts N₂).hom (C.toCat.id _),
        ← C.toCat.assoc, ← C.toCat.assoc, prodMap_comp, C.toCat.id_comp, C.toCat.assoc]
    change homCast (C := C.toCat) rfl (congrArg (interp C) (List.append_assoc (t :: ts) N₂ N₃))
      (C.toCat.comp
        (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C (ts ++ N₂) N₃).hom)
          (isoAssoc C (interpTree C t) (interp C (ts ++ N₂)) (interp C N₃)).hom)
        (C.prodMap (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₂).hom)
            (isoAssoc C (interpTree C t) (interp C ts) (interp C N₂)).hom)
          (C.toCat.id (interp C N₃)))) =
      C.toCat.comp
        (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts (N₂ ++ N₃)).hom)
          (isoAssoc C (interpTree C t) (interp C ts) (interp C (N₂ ++ N₃))).hom)
        (C.toCat.comp (C.prodMap (C.toCat.id (C.prod (interpTree C t) (interp C ts))) (mu C N₂ N₃).hom)
          (isoAssoc C (C.prod (interpTree C t) (interp C ts)) (interp C N₂) (interp C N₃)).hom)
    rw [hstep, ih]
    dsimp only [interp, List.cons_append, isoAssoc]
    apply pair_ext
    · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      congr 1
      apply pair_ext
      · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
        congr 1
        apply pair_ext
        · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
        · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]

private def epsTree : ∀ (N : NF C.toCat.Obj) (t : Tree C.toCat.Obj),
    CatIso C.toCat (C.exp (interp C N) (interpTree C t)) (interpTree C (expTree N t))
  | [], t => isoExpUnitLeft C (interpTree C t)
  | a :: as, t =>
    isoTrans (isoExpProdLeft C (interpTree C a) (interp C as) (interpTree C t))
      (isoExp C (isoRefl C.toCat (interpTree C a)) (epsTree as t))

private def eps : ∀ (N₁ N₂ : NF C.toCat.Obj),
    CatIso C.toCat (C.exp (interp C N₁) (interp C N₂)) (interp C (expNF N₁ N₂))
  | N₁, [] => isoExpUnitRight C (interp C N₁)
  | N₁, t :: ts =>
    isoTrans (isoExpProdRight C (interp C N₁) (interpTree C t) (interp C ts))
      (isoProd C (epsTree C N₁ t) (eps N₁ ts))

private theorem eps_nil_left (N : NF C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_nil_left N)) (eps C [] N).hom =
      (isoExpUnitLeft C (interp C N)).hom := by
  induction N with
  | nil => exact C.term_uniq _ _
  | cons t ts ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_nil_left (t :: ts)))
        (C.toCat.comp (C.prodMap (isoExpUnitLeft C (interpTree C t)).hom (eps C [] ts).hom)
          (isoExpProdRight C C.terminal (interpTree C t) (interp C ts)).hom) =
        C.toCat.comp
          (C.prodMap (isoExpUnitLeft C (interpTree C t)).hom
            (homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_nil_left ts)) (eps C [] ts).hom))
          (isoExpProdRight C C.terminal (interpTree C t) (interp C ts)).hom := by
      have h1 : C.prodMap (isoExpUnitLeft C (interpTree C t)).hom
            (homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_nil_left ts)) (eps C [] ts).hom) =
          homCast (C := C.toCat) rfl (congrArg (C.prod (interpTree C t)) (congrArg (interp C) (expNF_nil_left ts)))
            (C.prodMap (isoExpUnitLeft C (interpTree C t)).hom (eps C [] ts).hom) := by
        simpa [homCast_rfl] using
          (homCast_prodMap (C := C) rfl (congrArg (interp C) (expNF_nil_left ts))
            (isoExpUnitLeft C (interpTree C t)).hom (eps C [] ts).hom)
      rw [h1]
      exact (homCast_comp_left (C := C.toCat) (congrArg (interp C) (expNF_nil_left (t :: ts))) _ _).symm
    change homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_nil_left (t :: ts)))
      (C.toCat.comp (C.prodMap (isoExpUnitLeft C (interpTree C t)).hom (eps C [] ts).hom)
        (isoExpProdRight C C.terminal (interpTree C t) (interp C ts)).hom) =
      (isoExpUnitLeft C (C.prod (interpTree C t) (interp C ts))).hom
    rw [hstep, ih]
    dsimp only [isoExpProdRight, interp]
    apply pair_ext
    · rw [← C.toCat.assoc, fst_prodMap, C.toCat.assoc, C.fst_pair, nat_expUnitLeft]
    · rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc, C.snd_pair, nat_expUnitLeft]

private theorem eps_append_right (N₁ N₂ N₃ : NF C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_right N₁ N₂ N₃))
      (C.toCat.comp (eps C N₁ (N₂ ++ N₃)).hom
        (C.expMap (C.toCat.id (interp C N₁)) (mu C N₂ N₃).hom)) =
    C.toCat.comp (mu C (expNF N₁ N₂) (expNF N₁ N₃)).hom
      (C.toCat.comp (C.prodMap (eps C N₁ N₂).hom (eps C N₁ N₃).hom)
        (isoExpProdRight C (interp C N₁) (interp C N₂) (interp C N₃)).hom) := by
  induction N₂ with
  | nil =>
    rw [homCast_rfl]
    change C.toCat.comp (eps C N₁ N₃).hom (C.expMap (C.toCat.id (interp C N₁)) C.snd) =
      C.toCat.comp C.snd (C.toCat.comp (C.prodMap (C.termMap _) (eps C N₁ N₃).hom)
        (isoExpProdRight C (interp C N₁) C.terminal (interp C N₃)).hom)
    dsimp [isoExpProdRight]
    rw [← C.toCat.assoc, snd_prodMap, C.toCat.assoc, C.snd_pair]
  | cons t ts ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_right N₁ (t :: ts) N₃))
        (C.toCat.comp
          (C.toCat.comp (C.prodMap (epsTree C N₁ t).hom (eps C N₁ (ts ++ N₃)).hom)
            (isoExpProdRight C (interp C N₁) (interpTree C t) (interp C (ts ++ N₃))).hom)
          (C.expMap (C.toCat.id (interp C N₁))
            (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₃).hom)
              (isoAssoc C (interpTree C t) (interp C ts) (interp C N₃)).hom))) =
        C.toCat.comp
          (C.prodMap (epsTree C N₁ t).hom
            (homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_right N₁ ts N₃))
              (C.toCat.comp (eps C N₁ (ts ++ N₃)).hom (C.expMap (C.toCat.id (interp C N₁)) (mu C ts N₃).hom))))
          (C.toCat.comp (isoExpProdRight C (interp C N₁) (interpTree C t) (C.prod (interp C ts) (interp C N₃))).hom
            (C.expMap (C.toCat.id (interp C N₁)) (isoAssoc C (interpTree C t) (interp C ts) (interp C N₃)).hom)) := by
      have h1 : C.prodMap (epsTree C N₁ t).hom
            (homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_right N₁ ts N₃))
              (C.toCat.comp (eps C N₁ (ts ++ N₃)).hom (C.expMap (C.toCat.id (interp C N₁)) (mu C ts N₃).hom))) =
          homCast (C := C.toCat) rfl (congrArg (C.prod (interpTree C (expTree N₁ t))) (congrArg (interp C) (expNF_append_right N₁ ts N₃)))
            (C.prodMap (epsTree C N₁ t).hom
              (C.toCat.comp (eps C N₁ (ts ++ N₃)).hom (C.expMap (C.toCat.id (interp C N₁)) (mu C ts N₃).hom))) := by
        simpa [homCast_rfl] using
          (homCast_prodMap (C := C) rfl (congrArg (interp C) (expNF_append_right N₁ ts N₃))
            (epsTree C N₁ t).hom
            (C.toCat.comp (eps C N₁ (ts ++ N₃)).hom (C.expMap (C.toCat.id (interp C N₁)) (mu C ts N₃).hom)))
      rw [h1, homCast_comp_left]
      congr 1
      have hexp : C.expMap (C.toCat.id (interp C N₁))
          (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₃).hom)
            (isoAssoc C (interpTree C t) (interp C ts) (interp C N₃)).hom) =
          C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₃).hom))
            (C.expMap (C.toCat.id (interp C N₁)) (isoAssoc C (interpTree C t) (interp C ts) (interp C N₃)).hom) := by
        rw [expMap_comp, C.toCat.id_comp]
      dsimp only [interp, expNF, List.map, List.cons_append]
      rw [hexp, ← C.toCat.assoc, C.toCat.assoc (C.prodMap _ _), nat_expProdRight,
        ← C.toCat.assoc, prodMap_comp, expMap_id, C.toCat.comp_id, C.toCat.assoc]
    change homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_right N₁ (t :: ts) N₃))
      (C.toCat.comp
        (C.toCat.comp (C.prodMap (epsTree C N₁ t).hom (eps C N₁ (ts ++ N₃)).hom)
          (isoExpProdRight C (interp C N₁) (interpTree C t) (interp C (ts ++ N₃))).hom)
        (C.expMap (C.toCat.id (interp C N₁))
          (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C t)) (mu C ts N₃).hom)
            (isoAssoc C (interpTree C t) (interp C ts) (interp C N₃)).hom))) =
      C.toCat.comp
        (C.toCat.comp (C.prodMap (C.toCat.id (interpTree C (expTree N₁ t))) (mu C (expNF N₁ ts) (expNF N₁ N₃)).hom)
          (isoAssoc C (interpTree C (expTree N₁ t)) (interp C (expNF N₁ ts)) (interp C (expNF N₁ N₃))).hom)
        (C.toCat.comp
          (C.prodMap (C.toCat.comp (C.prodMap (epsTree C N₁ t).hom (eps C N₁ ts).hom)
              (isoExpProdRight C (interp C N₁) (interpTree C t) (interp C ts)).hom) (eps C N₁ N₃).hom)
          (isoExpProdRight C (interp C N₁) (C.prod (interpTree C t) (interp C ts)) (interp C N₃)).hom)
    rw [hstep, ih]
    dsimp only [interp, expNF, List.map, List.cons_append]
    symm
    have hsplit : C.prodMap
        (C.toCat.comp (C.prodMap (epsTree C N₁ t).hom (eps C N₁ ts).hom)
          (isoExpProdRight C _ _ _).hom) (eps C N₁ N₃).hom =
        C.toCat.comp (C.prodMap (C.prodMap (epsTree C N₁ t).hom (eps C N₁ ts).hom) (eps C N₁ N₃).hom)
          (C.prodMap (isoExpProdRight C _ _ _).hom (C.toCat.id _)) := by
      rw [prodMap_comp, C.toCat.comp_id]
    rw [hsplit]
    simp only [C.toCat.assoc]
    rw [← C.toCat.assoc (isoAssoc C _ _ _).hom, nat_assoc]
    simp only [C.toCat.assoc]
    rw [← C.toCat.assoc (C.prodMap (C.toCat.id _) (mu C _ _).hom), prodMap_comp, C.toCat.id_comp]
    apply pair_ext
    · simp only [isoExpProdRight, isoAssoc, C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    · simp only [C.toCat.assoc, snd_prodMap, snd_prodMap_comp]
      congr 1
      congr 1
      apply pair_ext
      · simp only [isoExpProdRight, isoAssoc, C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      · simp only [isoExpProdRight, isoAssoc, C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id]

private theorem epsTree_append_left (N₁ N₂ : NF C.toCat.Obj) (t : Tree C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interpTree C) (expTree_append N₁ N₂ t))
      (C.toCat.comp (epsTree C (N₁ ++ N₂) t).hom
        (C.expMap (mu C N₁ N₂).inv (C.toCat.id (interpTree C t)))) =
    C.toCat.comp (epsTree C N₁ (expTree N₂ t)).hom
      (C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (epsTree C N₂ t).hom)
        (isoExpProdLeft C (interp C N₁) (interp C N₂) (interpTree C t)).hom) := by
  induction N₁ with
  | nil =>
    simp only [homCast]
    symm
    change C.toCat.comp (isoExpUnitLeft C (interpTree C (expTree N₂ t))).hom
        (C.toCat.comp (C.expMap (C.toCat.id C.terminal) (epsTree C N₂ t).hom)
          (isoExpProdLeft C C.terminal (interp C N₂) (interpTree C t)).hom) =
      C.toCat.comp (epsTree C N₂ t).hom
        (C.expMap (isoUnitLeft C (interp C N₂)).inv (C.toCat.id (interpTree C t)))
    rw [← C.toCat.assoc, nat_expUnitLeft, C.toCat.assoc]
    congr 1
    apply curry_ext
    rw [eval_prodMap_expMap, C.toCat.id_comp]
    have h1 : C.prodMap
        (C.toCat.comp (isoExpUnitLeft C (C.exp (interp C N₂) (interpTree C t))).hom
          (isoExpProdLeft C C.terminal (interp C N₂) (interpTree C t)).hom)
        (C.toCat.id (interp C N₂)) =
        C.toCat.comp (C.prodMap (isoExpUnitLeft C (C.exp (interp C N₂) (interpTree C t))).hom (C.toCat.id (interp C N₂)))
          (C.prodMap (isoExpProdLeft C C.terminal (interp C N₂) (interpTree C t)).hom (C.toCat.id (interp C N₂))) := by
      rw [prodMap_comp, C.toCat.id_comp]
    rw [h1]
    change C.toCat.comp C.eval
        (C.toCat.comp (C.prodMap (C.toCat.comp C.eval (C.pair (C.toCat.id _) (C.termMap _)))
            (C.toCat.id _))
          (C.prodMap (isoExpProdLeft C _ _ _).hom (C.toCat.id _))) = _
    rw [prodMap_comp, C.toCat.id_comp, C.toCat.assoc, comp_pair, C.toCat.id_comp]
    have h2 : C.pair (isoExpProdLeft C C.terminal (interp C N₂) (interpTree C t)).hom
        (C.toCat.comp (C.termMap _) (isoExpProdLeft C _ _ _).hom) =
        C.toCat.comp (C.prodMap (isoExpProdLeft C _ _ _).hom (C.toCat.id C.terminal))
          (C.pair (C.toCat.id _) (C.termMap _)) := by
      rw [prodMap_pair, C.toCat.comp_id, C.toCat.id_comp]
      congr 1
      exact C.term_uniq _ _
    dsimp only [isoExpProdLeft] at h2 ⊢
    rw [h2, ← C.toCat.assoc, eval_prodMap_curry, curry_nat]
    rw [eval_prodMap_curry, C.toCat.assoc]
    congr 1
    dsimp only [isoAssoc, isoUnitLeft]
    apply pair_ext
    · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    · apply pair_ext
      · exact C.term_uniq _ _
      · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
  | cons a as ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interpTree C) (expTree_append (a :: as) N₂ t))
        (C.toCat.comp
          (C.toCat.comp (C.expMap (C.toCat.id (interpTree C a)) (epsTree C (as ++ N₂) t).hom)
            (isoExpProdLeft C (interpTree C a) (interp C (as ++ N₂)) (interpTree C t)).hom)
          (C.expMap (C.toCat.comp (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv
              (C.prodMap (C.toCat.id (interpTree C a)) (mu C as N₂).inv))
            (C.toCat.id (interpTree C t)))) =
        C.toCat.comp
          (C.expMap (C.toCat.id (interpTree C a))
            (homCast (C := C.toCat) rfl (congrArg (interpTree C) (expTree_append as N₂ t))
              (C.toCat.comp (epsTree C (as ++ N₂) t).hom
                (C.expMap (mu C as N₂).inv (C.toCat.id (interpTree C t))))))
          (C.toCat.comp (isoExpProdLeft C (interpTree C a) (C.prod (interp C as) (interp C N₂)) (interpTree C t)).hom
            (C.expMap (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv (C.toCat.id (interpTree C t)))) := by
      rw [homCast_expMap_right, homCast_comp_left]
      congr 1
      have hexp1 : C.expMap (C.toCat.comp (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv
            (C.prodMap (C.toCat.id (interpTree C a)) (mu C as N₂).inv)) (C.toCat.id (interpTree C t)) =
          C.toCat.comp (C.expMap (C.prodMap (C.toCat.id (interpTree C a)) (mu C as N₂).inv) (C.toCat.id (interpTree C t)))
            (C.expMap (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv (C.toCat.id (interpTree C t))) := by
        rw [expMap_comp, C.toCat.id_comp]
      dsimp only [interpTree, expTree, List.cons_append]
      rw [hexp1, ← C.toCat.assoc, C.toCat.assoc (C.expMap _ _), nat_expProdLeft,
        ← C.toCat.assoc, expMap_comp, C.toCat.id_comp, C.toCat.assoc]
    change homCast (C := C.toCat) rfl (congrArg (interpTree C) (expTree_append (a :: as) N₂ t))
      (C.toCat.comp
        (C.toCat.comp (C.expMap (C.toCat.id (interpTree C a)) (epsTree C (as ++ N₂) t).hom)
          (isoExpProdLeft C (interpTree C a) (interp C (as ++ N₂)) (interpTree C t)).hom)
        (C.expMap (C.toCat.comp (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv
            (C.prodMap (C.toCat.id (interpTree C a)) (mu C as N₂).inv))
          (C.toCat.id (interpTree C t)))) =
      C.toCat.comp
        (C.toCat.comp (C.expMap (C.toCat.id (interpTree C a)) (epsTree C as (expTree N₂ t)).hom)
          (isoExpProdLeft C (interpTree C a) (interp C as) (interpTree C (expTree N₂ t))).hom)
        (C.toCat.comp (C.expMap (C.toCat.id (C.prod (interpTree C a) (interp C as))) (epsTree C N₂ t).hom)
          (isoExpProdLeft C (C.prod (interpTree C a) (interp C as)) (interp C N₂) (interpTree C t)).hom)
    rw [hstep, ih]
    dsimp only [interpTree, expTree, List.cons_append]
    symm
    -- Now both sides have no homCast!
    have hnat : C.toCat.comp (isoExpProdLeft C (interpTree C a) (interp C as) (interpTree C (expTree N₂ t))).hom
        (C.expMap (C.toCat.id (C.prod (interpTree C a) (interp C as))) (epsTree C N₂ t).hom) =
      C.toCat.comp (C.expMap (C.toCat.id (interpTree C a)) (C.expMap (C.toCat.id (interp C as)) (epsTree C N₂ t).hom))
        (isoExpProdLeft C (interpTree C a) (interp C as) (C.exp (interp C N₂) (interpTree C t))).hom := by
      rw [← prodMap_id, nat_expProdLeft]
    rw [C.toCat.assoc, ← C.toCat.assoc (isoExpProdLeft C _ _ _).hom, hnat,
      ← C.toCat.assoc, ← C.toCat.assoc, expMap_comp, C.toCat.id_comp]
    -- Pentagon coherence for currying
    have hpent : C.toCat.comp (C.expMap (C.toCat.id (interpTree C a))
          (isoExpProdLeft C (interp C as) (interp C N₂) (interpTree C t)).hom)
        (isoExpProdLeft C (interpTree C a) (C.prod (interp C as) (interp C N₂)) (interpTree C t)).hom =
      C.toCat.comp (isoExpProdLeft C (interpTree C a) (interp C as) (C.exp (interp C N₂) (interpTree C t))).hom
        (C.toCat.comp (isoExpProdLeft C (C.prod (interpTree C a) (interp C as)) (interp C N₂) (interpTree C t)).hom
          (C.expMap (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).hom (C.toCat.id (interpTree C t)))) := by
      let A := interpTree C a
      let B := interp C as
      let D := interp C N₂
      let E := interpTree C t
      let W := C.exp (C.prod A (C.prod B D)) E
      apply curry_ext; apply curry_ext; apply curry_ext
      have hL : C.toCat.comp C.eval
          (C.prodMap (C.toCat.comp C.eval
            (C.prodMap (C.toCat.comp C.eval
              (C.prodMap (C.toCat.comp (C.expMap (C.toCat.id A) (isoExpProdLeft C B D E).hom)
                (isoExpProdLeft C A (C.prod B D) E).hom) (C.toCat.id A))) (C.toCat.id B))) (C.toCat.id D)) =
          C.toCat.comp C.eval
            (C.toCat.comp (isoAssoc C W A (C.prod B D)).hom (isoAssoc C (C.prod W A) B D).hom) := by
        have h1 : C.prodMap (C.toCat.comp (C.expMap (C.toCat.id A) (isoExpProdLeft C B D E).hom)
              (isoExpProdLeft C A (C.prod B D) E).hom) (C.toCat.id A) =
            C.toCat.comp (C.prodMap (C.expMap (C.toCat.id A) (isoExpProdLeft C B D E).hom) (C.toCat.id A))
              (C.prodMap (isoExpProdLeft C A (C.prod B D) E).hom (C.toCat.id A)) := by
          rw [prodMap_comp, C.toCat.id_comp]
        rw [h1, ← C.toCat.assoc, eval_prodMap_expMap, prodMap_id, C.toCat.comp_id]
        have h2 : C.toCat.comp C.eval (C.prodMap (isoExpProdLeft C A (C.prod B D) E).hom (C.toCat.id A)) =
            C.curry (C.toCat.comp C.eval (isoAssoc C W A (C.prod B D)).hom) := by
          dsimp only [isoExpProdLeft]
          exact eval_prodMap_curry C _
        rw [C.toCat.assoc (isoExpProdLeft C B D E).hom, h2]
        dsimp only [isoExpProdLeft]
        rw [curry_nat, eval_prodMap_curry, curry_nat, eval_prodMap_curry]
        have h3 := nat_assoc C (C.curry (C.toCat.comp C.eval (isoAssoc C W A (C.prod B D)).hom)) (C.toCat.id B) (C.toCat.id D)
        rw [prodMap_id] at h3
        rw [C.toCat.assoc, h3, ← C.toCat.assoc, eval_prodMap_curry, C.toCat.assoc]
      have hR : C.toCat.comp C.eval
          (C.prodMap (C.toCat.comp C.eval
            (C.prodMap (C.toCat.comp C.eval
              (C.prodMap (C.toCat.comp (isoExpProdLeft C A B (C.exp D E)).hom
                (C.toCat.comp (isoExpProdLeft C (C.prod A B) D E).hom
                  (C.expMap (isoAssoc C A B D).hom (C.toCat.id E)))) (C.toCat.id A))) (C.toCat.id B))) (C.toCat.id D)) =
          C.toCat.comp C.eval
            (C.toCat.comp (C.prodMap (C.toCat.id W) (isoAssoc C A B D).hom)
              (C.toCat.comp (isoAssoc C W (C.prod A B) D).hom
                (C.prodMap (isoAssoc C W A B).hom (C.toCat.id D)))) := by
        let k := C.toCat.comp (isoExpProdLeft C (C.prod A B) D E).hom (C.expMap (isoAssoc C A B D).hom (C.toCat.id E))
        have h1 : C.toCat.comp C.eval
            (C.prodMap (C.toCat.comp C.eval
              (C.prodMap (C.toCat.comp (isoExpProdLeft C A B (C.exp D E)).hom k) (C.toCat.id A))) (C.toCat.id B)) =
            C.toCat.comp (C.toCat.comp C.eval (C.prodMap k (C.toCat.id (C.prod A B)))) (isoAssoc C W A B).hom := by
          dsimp only [isoExpProdLeft]
          rw [curry_nat, eval_prodMap_curry, curry_nat, eval_prodMap_curry]
          have hna := nat_assoc C k (C.toCat.id A) (C.toCat.id B)
          rw [prodMap_id] at hna
          rw [C.toCat.assoc, hna, ← C.toCat.assoc]
        have h2 : C.toCat.comp C.eval (C.prodMap k (C.toCat.id (C.prod A B))) =
            C.curry (C.toCat.comp C.eval
              (C.toCat.comp (C.prodMap (C.toCat.id W) (isoAssoc C A B D).hom)
                (isoAssoc C W (C.prod A B) D).hom)) := by
          dsimp only [k, isoExpProdLeft]
          rw [curry_nat, eval_prodMap_curry, curry_nat]
          congr 1
          have hna := nat_assoc C (C.expMap (isoAssoc C A B D).hom (C.toCat.id E)) (C.toCat.id (C.prod A B)) (C.toCat.id D)
          rw [prodMap_id] at hna
          rw [C.toCat.assoc, hna, ← C.toCat.assoc, eval_prodMap_expMap, C.toCat.id_comp, C.toCat.assoc]
        change C.toCat.comp C.eval
          (C.prodMap (C.toCat.comp C.eval
            (C.prodMap (C.toCat.comp C.eval
              (C.prodMap (C.toCat.comp (isoExpProdLeft C A B (C.exp D E)).hom k) (C.toCat.id A))) (C.toCat.id B))) (C.toCat.id D)) = _
        rw [h1, h2, curry_nat, eval_prodMap_curry]
        simp only [C.toCat.assoc]
      rw [hL, hR]
      congr 1
      dsimp only [isoAssoc]
      apply pair_ext
      · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      · apply pair_ext
        · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
        · apply pair_ext
          · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
          · simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap, fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
    -- Combine hpent and hih
    have hpent' : C.toCat.comp (isoExpProdLeft C (interpTree C a) (interp C as) _).hom
        (isoExpProdLeft C (C.prod (interpTree C a) (interp C as)) (interp C N₂) (interpTree C t)).hom =
      C.toCat.comp (C.expMap (C.toCat.id _) (isoExpProdLeft C _ _ _).hom)
        (C.toCat.comp (isoExpProdLeft C (interpTree C a) (C.prod (interp C as) (interp C N₂)) _).hom
          (C.expMap (isoAssoc C _ _ _).inv (C.toCat.id _))) := by
      have h1 := congrArg (fun k => C.toCat.comp k (C.expMap (isoAssoc C (interpTree C a) (interp C as) (interp C N₂)).inv (C.toCat.id (interpTree C t)))) hpent
      simp only [C.toCat.assoc] at h1
      rw [expMap_comp, (isoAssoc C _ _ _).inv_hom,
        C.toCat.id_comp, expMap_id, C.toCat.comp_id] at h1
      exact h1.symm
    rw [C.toCat.assoc, hpent', ← C.toCat.assoc, expMap_comp, C.toCat.id_comp, C.toCat.assoc]

private theorem eps_append_left (N₁ N₂ N₃ : NF C.toCat.Obj) :
    homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_left N₁ N₂ N₃))
      (C.toCat.comp (eps C (N₁ ++ N₂) N₃).hom
        (C.expMap (mu C N₁ N₂).inv (C.toCat.id (interp C N₃)))) =
    C.toCat.comp (eps C N₁ (expNF N₂ N₃)).hom
      (C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (eps C N₂ N₃).hom)
        (isoExpProdLeft C (interp C N₁) (interp C N₂) (interp C N₃)).hom) := by
  induction N₃ with
  | nil => exact C.term_uniq _ _
  | cons t ts ih =>
    have hstep : homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_left N₁ N₂ (t :: ts)))
        (C.toCat.comp
          (C.toCat.comp (C.prodMap (epsTree C (N₁ ++ N₂) t).hom (eps C (N₁ ++ N₂) ts).hom)
            (isoExpProdRight C (interp C (N₁ ++ N₂)) (interpTree C t) (interp C ts)).hom)
          (C.expMap (mu C N₁ N₂).inv (C.toCat.id (C.prod (interpTree C t) (interp C ts))))) =
        C.toCat.comp
          (C.prodMap
            (homCast (C := C.toCat) rfl (congrArg (interpTree C) (expTree_append N₁ N₂ t))
              (C.toCat.comp (epsTree C (N₁ ++ N₂) t).hom (C.expMap (mu C N₁ N₂).inv (C.toCat.id (interpTree C t)))))
            (homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_left N₁ N₂ ts))
              (C.toCat.comp (eps C (N₁ ++ N₂) ts).hom (C.expMap (mu C N₁ N₂).inv (C.toCat.id (interp C ts))))))
          (isoExpProdRight C (C.prod (interp C N₁) (interp C N₂)) (interpTree C t) (interp C ts)).hom := by
      rw [homCast_prodMap]
      dsimp only [interp, expNF, List.map]
      rw [homCast_comp_left]
      congr 1
      rw [C.toCat.assoc, ← prodMap_id, nat_expProdRight, ← C.toCat.assoc, prodMap_comp]
    change homCast (C := C.toCat) rfl (congrArg (interp C) (expNF_append_left N₁ N₂ (t :: ts)))
      (C.toCat.comp
        (C.toCat.comp (C.prodMap (epsTree C (N₁ ++ N₂) t).hom (eps C (N₁ ++ N₂) ts).hom)
          (isoExpProdRight C (interp C (N₁ ++ N₂)) (interpTree C t) (interp C ts)).hom)
        (C.expMap (mu C N₁ N₂).inv (C.toCat.id (C.prod (interpTree C t) (interp C ts))))) =
      C.toCat.comp
        (C.toCat.comp (C.prodMap (epsTree C N₁ (expTree N₂ t)).hom (eps C N₁ (expNF N₂ ts)).hom)
          (isoExpProdRight C (interp C N₁) (interpTree C (expTree N₂ t)) (interp C (expNF N₂ ts))).hom)
        (C.toCat.comp
          (C.expMap (C.toCat.id (interp C N₁))
            (C.toCat.comp (C.prodMap (epsTree C N₂ t).hom (eps C N₂ ts).hom)
              (isoExpProdRight C (interp C N₂) (interpTree C t) (interp C ts)).hom))
          (isoExpProdLeft C (interp C N₁) (interp C N₂) (C.prod (interpTree C t) (interp C ts))).hom)
    rw [hstep, epsTree_append_left, ih]
    symm
    dsimp [isoExpProdRight]
    apply pair_ext
    · have h1 : C.toCat.comp (C.expMap (C.toCat.id (interp C N₁))
            (C.toCat.comp (epsTree C N₂ t).hom (C.expMap (C.toCat.id (interp C N₂)) (C.fst (X := interpTree C t) (Y := interp C ts)))))
          (isoExpProdLeft C (interp C N₁) (interp C N₂) (C.prod (interpTree C t) (interp C ts))).hom =
        C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (epsTree C N₂ t).hom)
          (C.toCat.comp (isoExpProdLeft C (interp C N₁) (interp C N₂) (interpTree C t)).hom
            (C.expMap (C.toCat.id (C.prod (interp C N₁) (interp C N₂))) (C.fst (X := interpTree C t) (Y := interp C ts)))) := by
        have hsp : C.expMap (C.toCat.id (interp C N₁))
              (C.toCat.comp (epsTree C N₂ t).hom (C.expMap (C.toCat.id (interp C N₂)) (C.fst (X := interpTree C t) (Y := interp C ts)))) =
            C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (epsTree C N₂ t).hom)
              (C.expMap (C.toCat.id (interp C N₁)) (C.expMap (C.toCat.id (interp C N₂)) (C.fst (X := interpTree C t) (Y := interp C ts)))) := by
          rw [expMap_comp, C.toCat.id_comp]
        rw [hsp, C.toCat.assoc, ← nat_expProdLeft, prodMap_id]
      simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap,
        fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [← C.toCat.assoc (C.expMap (C.toCat.id (interp C N₁)) C.fst), expMap_comp, C.toCat.id_comp]
      simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap,
        fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [← C.toCat.assoc (C.expMap (C.toCat.id (interp C N₁)) _), h1]
      simp only [C.toCat.assoc]
    · have h1 : C.toCat.comp (C.expMap (C.toCat.id (interp C N₁))
            (C.toCat.comp (eps C N₂ ts).hom (C.expMap (C.toCat.id (interp C N₂)) (C.snd (X := interpTree C t) (Y := interp C ts)))))
          (isoExpProdLeft C (interp C N₁) (interp C N₂) (C.prod (interpTree C t) (interp C ts))).hom =
        C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (eps C N₂ ts).hom)
          (C.toCat.comp (isoExpProdLeft C (interp C N₁) (interp C N₂) (interp C ts)).hom
            (C.expMap (C.toCat.id (C.prod (interp C N₁) (interp C N₂))) (C.snd (X := interpTree C t) (Y := interp C ts)))) := by
        have hsp : C.expMap (C.toCat.id (interp C N₁))
              (C.toCat.comp (eps C N₂ ts).hom (C.expMap (C.toCat.id (interp C N₂)) (C.snd (X := interpTree C t) (Y := interp C ts)))) =
            C.toCat.comp (C.expMap (C.toCat.id (interp C N₁)) (eps C N₂ ts).hom)
              (C.expMap (C.toCat.id (interp C N₁)) (C.expMap (C.toCat.id (interp C N₂)) (C.snd (X := interpTree C t) (Y := interp C ts)))) := by
          rw [expMap_comp, C.toCat.id_comp]
        rw [hsp, C.toCat.assoc, ← nat_expProdLeft, prodMap_id]
      simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap,
        fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [← C.toCat.assoc (C.expMap (C.toCat.id (interp C N₁)) C.snd), expMap_comp, C.toCat.id_comp]
      simp only [C.toCat.assoc, C.fst_pair, C.snd_pair, fst_prodMap, snd_prodMap,
        fst_pair_comp, snd_pair_comp, fst_prodMap_comp, snd_prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [← C.toCat.assoc (C.expMap (C.toCat.id (interp C N₁)) _), h1]
      simp only [C.toCat.assoc]

/-! ### The strictified CCC `strictCCC C` -/

private abbrev strictCat : Cat where
  Obj := NF C.toCat.Obj
  Hom N₁ N₂ := C.toCat.Hom (interp C N₁) (interp C N₂)
  id N := C.toCat.id (interp C N)
  comp g f := C.toCat.comp g f
  id_comp f := C.toCat.id_comp f
  comp_id f := C.toCat.comp_id f
  assoc h g f := C.toCat.assoc h g f

private abbrev strictCCC : CCC where
  toCat := strictCat C
  terminal := []
  termMap N := C.termMap (interp C N)
  term_uniq f g := C.term_uniq f g
  prod (N₁ N₂ : NF C.toCat.Obj) := N₁ ++ N₂
  fst := C.toCat.comp C.fst (mu C _ _).inv
  snd := C.toCat.comp C.snd (mu C _ _).inv
  pair f g := C.toCat.comp (mu C _ _).hom (C.pair f g)
  fst_pair f g := by
    change C.toCat.comp (C.toCat.comp C.fst (mu C _ _).inv) (C.toCat.comp (mu C _ _).hom (C.pair f g)) = f
    rw [C.toCat.assoc, ← C.toCat.assoc (mu C _ _).inv, (mu C _ _).inv_hom, C.toCat.id_comp, C.fst_pair]
  snd_pair f g := by
    change C.toCat.comp (C.toCat.comp C.snd (mu C _ _).inv) (C.toCat.comp (mu C _ _).hom (C.pair f g)) = g
    rw [C.toCat.assoc, ← C.toCat.assoc (mu C _ _).inv, (mu C _ _).inv_hom, C.toCat.id_comp, C.snd_pair]
  pair_uniq h := by
    change C.toCat.comp (mu C _ _).hom
      (C.pair (C.toCat.comp (C.toCat.comp C.fst (mu C _ _).inv) h)
        (C.toCat.comp (C.toCat.comp C.snd (mu C _ _).inv) h)) = h
    rw [C.toCat.assoc, C.toCat.assoc, C.pair_uniq, ← C.toCat.assoc, (mu C _ _).hom_inv, C.toCat.id_comp]
  exp N₁ N₂ := expNF N₁ N₂
  eval := C.toCat.comp C.eval
    (C.toCat.comp (C.prodMap (eps C _ _).inv (C.toCat.id _)) (mu C _ _).inv)
  curry f := C.toCat.comp (eps C _ _).hom (C.curry (C.toCat.comp f (mu C _ _).hom))
  eval_curry {W X Y} f := by
    change C.toCat.comp
      (C.toCat.comp C.eval (C.toCat.comp (C.prodMap (eps C X Y).inv (C.toCat.id (interp C X))) (mu C (expNF X Y) X).inv))
      (C.toCat.comp (mu C (expNF X Y) X).hom
        (C.pair (C.toCat.comp (C.toCat.comp (eps C X Y).hom (C.curry (C.toCat.comp f (mu C W X).hom)))
          (C.toCat.comp C.fst (mu C W X).inv)) (C.toCat.comp C.snd (mu C W X).inv))) = f
    rw [C.toCat.assoc, C.toCat.assoc, ← C.toCat.assoc (mu C (expNF X Y) X).inv, (mu C (expNF X Y) X).inv_hom,
      C.toCat.id_comp, prodMap_pair, C.toCat.id_comp]
    have h1 : C.toCat.comp (eps C X Y).inv
        (C.toCat.comp (C.toCat.comp (eps C X Y).hom (C.curry (C.toCat.comp f (mu C W X).hom)))
          (C.toCat.comp C.fst (mu C W X).inv)) =
        C.toCat.comp (C.curry (C.toCat.comp f (mu C W X).hom)) (C.toCat.comp C.fst (mu C W X).inv) := by
      rw [← C.toCat.assoc (eps C X Y).inv, ← C.toCat.assoc (eps C X Y).inv, (eps C X Y).inv_hom, C.toCat.id_comp]
    rw [h1, ← C.toCat.assoc (C.curry _), ← comp_pair, ← C.toCat.assoc, C.eval_curry,
      C.toCat.assoc, (mu C W X).hom_inv, C.toCat.comp_id]
  curry_uniq {W X Y} g := by
    change C.toCat.comp (eps C X Y).hom
      (C.curry (C.toCat.comp
        (C.toCat.comp (C.toCat.comp C.eval
            (C.toCat.comp (C.prodMap (eps C X Y).inv (C.toCat.id (interp C X))) (mu C (expNF X Y) X).inv))
          (C.toCat.comp (mu C (expNF X Y) X).hom
            (C.pair (C.toCat.comp g (C.toCat.comp C.fst (mu C W X).inv))
              (C.toCat.comp C.snd (mu C W X).inv))))
        (mu C W X).hom)) = g
    rw [C.toCat.assoc (C.toCat.comp C.eval _), C.toCat.assoc C.eval,
      C.toCat.assoc (C.prodMap (eps C X Y).inv _), ← C.toCat.assoc (mu C (expNF X Y) X).inv,
      ← C.toCat.assoc (mu C (expNF X Y) X).inv, (mu C (expNF X Y) X).inv_hom, C.toCat.id_comp,
      comp_pair,
      C.toCat.assoc g, C.toCat.assoc C.fst, C.toCat.assoc C.snd,
      (mu C W X).inv_hom, C.toCat.comp_id, C.toCat.comp_id,
      prodMap_pair, C.toCat.id_comp, ← C.toCat.assoc (eps C X Y).inv, C.curry_uniq,
      ← C.toCat.assoc, (eps C X Y).hom_inv, C.toCat.id_comp]

private theorem strictCCC_prodMap {X X' Y Y' : NF C.toCat.Obj}
    (f : (strictCat C).Hom X X') (g : (strictCat C).Hom Y Y') :
    (strictCCC C).prodMap f g =
      C.toCat.comp (mu C X' Y').hom (C.toCat.comp (C.prodMap f g) (mu C X Y).inv) := by
  change C.toCat.comp (mu C X' Y').hom
    (C.pair (C.toCat.comp f (C.toCat.comp C.fst (mu C X Y).inv))
      (C.toCat.comp g (C.toCat.comp C.snd (mu C X Y).inv))) = _
  rw [← C.toCat.assoc, ← C.toCat.assoc, ← comp_pair]
  rfl

private theorem strictCCC_expMap {X X' Y Y' : NF C.toCat.Obj}
    (f : (strictCat C).Hom X' X) (g : (strictCat C).Hom Y Y') :
    (strictCCC C).expMap f g =
      C.toCat.comp (eps C X' Y').hom (C.toCat.comp (C.expMap f g) (eps C X Y).inv) := by
  change C.toCat.comp (eps C X' Y').hom
    (C.curry (C.toCat.comp
      (C.toCat.comp g (C.toCat.comp
        (C.toCat.comp C.eval (C.toCat.comp (C.prodMap (eps C X Y).inv (C.toCat.id _)) (mu C _ _).inv))
        ((strictCCC C).prodMap (C.toCat.id _) f)))
      (mu C _ _).hom)) = _
  rw [strictCCC_prodMap]
  rw [C.toCat.assoc g, C.toCat.assoc (C.toCat.comp C.eval _), C.toCat.assoc C.eval,
    C.toCat.assoc (C.prodMap (eps C X Y).inv _), ← C.toCat.assoc (mu C (expNF X Y) X).inv,
    ← C.toCat.assoc (mu C (expNF X Y) X).inv, (mu C (expNF X Y) X).inv_hom, C.toCat.id_comp,
    C.toCat.assoc (C.prodMap (C.toCat.id _) f),
    (mu C (expNF X Y) X').inv_hom, C.toCat.comp_id,
    prodMap_comp, C.toCat.comp_id, C.toCat.id_comp]
  have h1 : C.prodMap (eps C X Y).inv f =
      C.toCat.comp (C.prodMap (C.toCat.id (C.exp (interp C X) (interp C Y))) f)
        (C.prodMap (eps C X Y).inv (C.toCat.id (interp C X'))) := by
    rw [prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
  rw [h1, ← C.toCat.assoc C.eval, ← C.toCat.assoc g, ← curry_nat]
  rfl

private theorem homCast_strictCat {X X' Y Y' : NF C.toCat.Obj}
    (hX : X = X') (hY : Y = Y') (f : (strictCat C).Hom X Y) :
    homCast (C := strictCat C) hX hY f =
      homCast (C := C.toCat) (congrArg (interp C) hX) (congrArg (interp C) hY) f := by
  subst hX; subst hY; rfl

private def strictifyCCC : StrictCCC where
  toCCC := strictCCC C
  unit_left_obj X := List.nil_append X
  unit_right_obj X := List.append_nil X
  assoc_obj X Y Z := List.append_assoc X Y Z
  exp_unit_left_obj X := expNF_nil_left X
  exp_prod_left_obj X Y Z := expNF_append_left X Y Z
  exp_unit_right_obj X := expNF_nil_right X
  exp_prod_right_obj X Y Z := expNF_append_right X Y Z
  unit_left_map {X X'} f := by
    rw [strictCCC_prodMap, homCast_rfl]
    change C.toCat.comp (isoUnitLeft C (interp C X')).hom
      (C.toCat.comp (C.prodMap (C.toCat.id C.terminal) f) (isoUnitLeft C (interp C X)).inv) = f
    rw [← C.toCat.assoc, nat_unitLeft, C.toCat.assoc, (isoUnitLeft C _).hom_inv, C.toCat.comp_id]
  unit_right_map {X X'} f := by
    rw [strictCCC_prodMap]
    apply homCast_eq_of_iso
    have hX := List.append_nil X
    have hX' := List.append_nil X'
    have hcomm : C.toCat.comp (mu C X' []).hom (C.prodMap f (C.toCat.id C.terminal)) =
        C.toCat.comp (homCast (C := strictCat C) hX.symm hX'.symm f) (mu C X []).hom := by
      have hgen : ∀ (M M' : NF C.toCat.Obj) (eM : M = X) (eM' : M' = X')
          (m : C.toCat.Hom (C.prod (interp C X) C.terminal) (interp C M))
          (m' : C.toCat.Hom (C.prod (interp C X') C.terminal) (interp C M')),
          homCast (C := C.toCat) rfl (congrArg (interp C) eM) m = (isoUnitRight C (interp C X)).hom →
          homCast (C := C.toCat) rfl (congrArg (interp C) eM') m' = (isoUnitRight C (interp C X')).hom →
          C.toCat.comp m' (C.prodMap f (C.toCat.id C.terminal)) =
            C.toCat.comp (homCast (C := strictCat C) eM.symm eM'.symm f) m := by
        intro M M' eM eM' m m' hm hm'
        subst eM; subst eM'
        rw [homCast_rfl] at hm hm'
        rw [hm, hm', homCast_rfl]
        exact nat_unitRight C f
      exact hgen (X ++ []) (X' ++ []) hX hX' (mu C X []).hom (mu C X' []).hom
        (mu_nil_right C X) (mu_nil_right C X')
    have hcomm' : C.toCat.comp (mu C X' []).hom (C.prodMap f (C.toCat.id (interp C []))) =
        C.toCat.comp (homCast (C := strictCat C) hX.symm hX'.symm f) (mu C X []).hom := hcomm
    change C.toCat.comp (mu C X' []).hom (C.toCat.comp (C.prodMap f (C.toCat.id (interp C []))) (mu C X []).inv) =
      homCast (C := strictCat C) hX.symm hX'.symm f
    rw [← C.toCat.assoc, hcomm', C.toCat.assoc, (mu C X []).hom_inv, C.toCat.comp_id]
  assoc_map {X X' Y Y' Z Z'} f g h := by
    rw [strictCCC_prodMap, strictCCC_prodMap, strictCCC_prodMap, strictCCC_prodMap]
    apply homCast_eq_of_iso
    have hL : ∀ (A A' B B' : NF C.toCat.Obj) (e : A = B) (e' : A' = B')
        (kA : C.toCat.Hom (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C A))
        (kA' : C.toCat.Hom (C.prod (C.prod (interp C X') (interp C Y')) (interp C Z')) (interp C A'))
        (kB : C.toCat.Hom (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C B))
        (kB' : C.toCat.Hom (C.prod (C.prod (interp C X') (interp C Y')) (interp C Z')) (interp C B'))
        (kA_inv : C.toCat.Hom (interp C A) (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)))
        (kB_inv : C.toCat.Hom (interp C B) (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z))),
        homCast (C := C.toCat) rfl (congrArg (interp C) e) kA = kB →
        homCast (C := C.toCat) rfl (congrArg (interp C) e') kA' = kB' →
        homCast (C := C.toCat) (congrArg (interp C) e) rfl kA_inv = kB_inv →
        C.toCat.comp kA' (C.toCat.comp (C.prodMap (C.prodMap f g) h) kA_inv) =
          homCast (C := strictCat C) e.symm e'.symm
            (C.toCat.comp kB' (C.toCat.comp (C.prodMap (C.prodMap f g) h) kB_inv)) := by
      intro A A' B B' e e' kA kA' kB kB' kA_inv kB_inv hk hk' hkinv
      subst e; subst e'
      rw [homCast_rfl] at hk hk' hkinv
      rw [hk', hkinv, homCast_rfl]
    -- Rewrite LHS into kA' ∘ ((f × g) × h) ∘ kA_inv
    have hlhs : C.toCat.comp (mu C (X' ++ Y') Z').hom
        (C.toCat.comp (C.prodMap (C.toCat.comp (mu C X' Y').hom
            (C.toCat.comp (C.prodMap f g) (mu C X Y).inv)) h) (mu C (X ++ Y) Z).inv) =
      C.toCat.comp (C.toCat.comp (mu C (X' ++ Y') Z').hom (C.prodMap (mu C X' Y').hom (C.toCat.id _)))
        (C.toCat.comp (C.prodMap (C.prodMap f g) h)
          (C.toCat.comp (C.prodMap (mu C X Y).inv (C.toCat.id _)) (mu C (X ++ Y) Z).inv)) := by
      have h1 : C.prodMap (C.toCat.comp (mu C X' Y').hom (C.toCat.comp (C.prodMap f g) (mu C X Y).inv)) h =
          C.toCat.comp (C.prodMap (mu C X' Y').hom (C.toCat.id _))
            (C.toCat.comp (C.prodMap (C.prodMap f g) h) (C.prodMap (mu C X Y).inv (C.toCat.id _))) := by
        rw [prodMap_comp, prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [h1, C.toCat.assoc, C.toCat.assoc, C.toCat.assoc]
    have hrhs : C.toCat.comp (mu C X' (Y' ++ Z')).hom
        (C.toCat.comp (C.prodMap f (C.toCat.comp (mu C Y' Z').hom
            (C.toCat.comp (C.prodMap g h) (mu C Y Z).inv))) (mu C X (Y ++ Z)).inv) =
      C.toCat.comp (C.toCat.comp (mu C X' (Y' ++ Z')).hom
          (C.toCat.comp (C.prodMap (C.toCat.id _) (mu C Y' Z').hom) (isoAssoc C _ _ _).hom))
        (C.toCat.comp (C.prodMap (C.prodMap f g) h)
          (C.toCat.comp (isoAssoc C _ _ _).inv
            (C.toCat.comp (C.prodMap (C.toCat.id _) (mu C Y Z).inv) (mu C X (Y ++ Z)).inv))) := by
      have h1 : C.prodMap f (C.toCat.comp (mu C Y' Z').hom (C.toCat.comp (C.prodMap g h) (mu C Y Z).inv)) =
          C.toCat.comp (C.prodMap (C.toCat.id _) (mu C Y' Z').hom)
            (C.toCat.comp (C.prodMap f (C.prodMap g h)) (C.prodMap (C.toCat.id _) (mu C Y Z).inv)) := by
        rw [prodMap_comp, prodMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [h1]
      simp only [C.toCat.assoc]
      congr 1; congr 1
      rw [← C.toCat.assoc (isoAssoc C _ _ _).hom, nat_assoc, C.toCat.assoc,
        ← C.toCat.assoc (isoAssoc C _ _ _).hom, (isoAssoc C _ _ _).hom_inv, C.toCat.id_comp]
    rw [hlhs, hrhs]
    have hmu1 := mu_assoc C X Y Z
    have hmu2 := mu_assoc C X' Y' Z'
    have hinv : C.toCat.comp (C.prodMap (mu C X Y).inv (C.toCat.id _)) (mu C (X ++ Y) Z).inv =
        homCast (C := C.toCat) (congrArg (interp C) (List.append_assoc X Y Z)).symm rfl
          (C.toCat.comp (isoAssoc C _ _ _).inv
            (C.toCat.comp (C.prodMap (C.toCat.id _) (mu C Y Z).inv) (mu C X (Y ++ Z)).inv)) := by
      have hcomp_eq : C.toCat.comp
          (C.toCat.comp (mu C (X ++ Y) Z).hom (C.prodMap (mu C X Y).hom (C.toCat.id _)))
          (C.toCat.comp (C.prodMap (mu C X Y).inv (C.toCat.id _)) (mu C (X ++ Y) Z).inv) =
          C.toCat.id _ := by
        rw [C.toCat.assoc, ← C.toCat.assoc (C.prodMap _ _), prodMap_comp, (mu C X Y).hom_inv,
          C.toCat.id_comp, prodMap_id, C.toCat.id_comp, (mu C (X ++ Y) Z).hom_inv]
      have hgen_inv : ∀ (A B : NF C.toCat.Obj) (e : A = B)
          (fA : C.toCat.Hom (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C A))
          (fB : C.toCat.Hom (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C B))
          (gA : C.toCat.Hom (interp C A) (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z)))
          (gB : C.toCat.Hom (interp C B) (C.prod (C.prod (interp C X) (interp C Y)) (interp C Z))),
          homCast (C := C.toCat) rfl (congrArg (interp C) e) fA = fB →
          C.toCat.comp gA fA = C.toCat.id _ →
          C.toCat.comp fB gB = C.toCat.id _ →
          gA = homCast (C := C.toCat) (congrArg (interp C) e).symm rfl gB := by
        intro A B e fA fB gA gB hf h1 h2
        subst e
        rw [homCast_rfl] at hf ⊢
        subst hf
        calc gA = C.toCat.comp gA (C.toCat.id _) := (C.toCat.comp_id gA).symm
          _ = C.toCat.comp gA (C.toCat.comp fA gB) := by rw [h2]
          _ = C.toCat.comp (C.toCat.comp gA fA) gB := (C.toCat.assoc _ _ _).symm
          _ = gB := by rw [h1, C.toCat.id_comp]
      apply hgen_inv (X ++ Y ++ Z) (X ++ (Y ++ Z)) (List.append_assoc X Y Z)
      · exact hmu1
      · rw [C.toCat.assoc, ← C.toCat.assoc (mu C (X ++ Y) Z).inv, (mu C (X ++ Y) Z).inv_hom,
          C.toCat.id_comp, prodMap_comp, (mu C X Y).inv_hom, C.toCat.id_comp, prodMap_id]
      · rw [C.toCat.assoc, C.toCat.assoc, ← C.toCat.assoc (isoAssoc C _ _ _).hom,
          (isoAssoc C _ _ _).hom_inv, C.toCat.id_comp, ← C.toCat.assoc (C.prodMap _ _),
          prodMap_comp, C.toCat.id_comp, (mu C Y Z).hom_inv, prodMap_id, C.toCat.id_comp,
          (mu C X (Y ++ Z)).hom_inv]
    exact hL (X ++ Y ++ Z) (X' ++ Y' ++ Z') (X ++ (Y ++ Z)) (X' ++ (Y' ++ Z'))
      (List.append_assoc X Y Z) (List.append_assoc X' Y' Z') _ _ _ _ _ _
      hmu1 hmu2 (by
        apply homCast_eq_of_iso; exact hinv)
  exp_unit_left_map {X X'} f := by
    rw [strictCCC_expMap]
    apply homCast_eq_of_iso
    have hgen : ∀ (M M' : NF C.toCat.Obj) (eM : M = X) (eM' : M' = X')
        (m : CatIso C.toCat (C.exp C.terminal (interp C X)) (interp C M))
        (m' : CatIso C.toCat (C.exp C.terminal (interp C X')) (interp C M')),
        homCast (C := C.toCat) rfl (congrArg (interp C) eM) m.hom = (isoExpUnitLeft C (interp C X)).hom →
        homCast (C := C.toCat) rfl (congrArg (interp C) eM') m'.hom = (isoExpUnitLeft C (interp C X')).hom →
        C.toCat.comp m'.hom (C.toCat.comp (C.expMap (C.toCat.id C.terminal) f) m.inv) =
          homCast (C := strictCat C) eM.symm eM'.symm f := by
      intro M M' eM eM' m m' hm hm'
      subst eM; subst eM'
      rw [homCast_rfl] at hm hm' ⊢
      have hminv : m.inv = (isoExpUnitLeft C (interp C M)).inv := by
        apply iso_hom_cancel_left (isoExpUnitLeft C (interp C M))
        rw [← hm, m.hom_inv, hm, (isoExpUnitLeft C (interp C M)).hom_inv]
      rw [hm', hminv, ← C.toCat.assoc, nat_expUnitLeft, C.toCat.assoc,
        (isoExpUnitLeft C _).hom_inv, C.toCat.comp_id]
    exact hgen (expNF [] X) (expNF [] X') (expNF_nil_left X) (expNF_nil_left X')
      (eps C [] X) (eps C [] X')
      (eps_nil_left C X)
      (eps_nil_left C X')
  exp_prod_left_map {X X' Y Y' Z Z'} f g h := by
    rw [strictCCC_prodMap, strictCCC_expMap, strictCCC_expMap, strictCCC_expMap]
    apply homCast_eq_of_iso
    have hlhs : C.toCat.comp (eps C (X' ++ Y') Z').hom
        (C.toCat.comp (C.expMap (C.toCat.comp (mu C X Y).hom (C.toCat.comp (C.prodMap f g) (mu C X' Y').inv)) h)
          (eps C (X ++ Y) Z).inv) =
      C.toCat.comp (C.toCat.comp (eps C (X' ++ Y') Z').hom (C.expMap (mu C X' Y').inv (C.toCat.id _)))
        (C.toCat.comp (C.expMap (C.prodMap f g) h)
          (C.toCat.comp (C.expMap (mu C X Y).hom (C.toCat.id _)) (eps C (X ++ Y) Z).inv)) := by
      have h1 : C.expMap (C.toCat.comp (mu C X Y).hom (C.toCat.comp (C.prodMap f g) (mu C X' Y').inv)) h =
          C.toCat.comp (C.expMap (mu C X' Y').inv (C.toCat.id _))
            (C.toCat.comp (C.expMap (C.prodMap f g) h) (C.expMap (mu C X Y).hom (C.toCat.id _))) := by
        rw [expMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id, C.toCat.assoc]
      rw [h1, C.toCat.assoc, C.toCat.assoc, C.toCat.assoc]
    have hrhs : C.toCat.comp (eps C X' (expNF Y' Z')).hom
        (C.toCat.comp (C.expMap f (C.toCat.comp (eps C Y' Z').hom
            (C.toCat.comp (C.expMap g h) (eps C Y Z).inv))) (eps C X (expNF Y Z)).inv) =
      C.toCat.comp (C.toCat.comp (eps C X' (expNF Y' Z')).hom
          (C.toCat.comp (C.expMap (C.toCat.id _) (eps C Y' Z').hom) (isoExpProdLeft C _ _ _).hom))
        (C.toCat.comp (C.expMap (C.prodMap f g) h)
          (C.toCat.comp (isoExpProdLeft C _ _ _).inv
            (C.toCat.comp (C.expMap (C.toCat.id _) (eps C Y Z).inv) (eps C X (expNF Y Z)).inv))) := by
      have h1 : C.expMap f (C.toCat.comp (eps C Y' Z').hom (C.toCat.comp (C.expMap g h) (eps C Y Z).inv)) =
          C.toCat.comp (C.expMap (C.toCat.id _) (eps C Y' Z').hom)
            (C.toCat.comp (C.expMap f (C.expMap g h)) (C.expMap (C.toCat.id _) (eps C Y Z).inv)) := by
        rw [expMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [h1]
      simp only [C.toCat.assoc]
      congr 1; congr 1
      rw [← C.toCat.assoc (isoExpProdLeft C _ _ _).hom, nat_expProdLeft, C.toCat.assoc,
        ← C.toCat.assoc (isoExpProdLeft C _ _ _).hom,
        (isoExpProdLeft C _ _ _).hom_inv, C.toCat.id_comp]
    rw [hlhs, hrhs]
    have hgen : ∀ (A A' B B' : NF C.toCat.Obj) (e : A = B) (e' : A' = B')
        (kA : C.toCat.Hom (C.exp (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C A))
        (kA' : C.toCat.Hom (C.exp (C.prod (interp C X') (interp C Y')) (interp C Z')) (interp C A'))
        (kB : C.toCat.Hom (C.exp (C.prod (interp C X) (interp C Y)) (interp C Z)) (interp C B))
        (kB' : C.toCat.Hom (C.exp (C.prod (interp C X') (interp C Y')) (interp C Z')) (interp C B'))
        (gA : C.toCat.Hom (interp C A) (C.exp (C.prod (interp C X) (interp C Y)) (interp C Z)))
        (gB : C.toCat.Hom (interp C B) (C.exp (C.prod (interp C X) (interp C Y)) (interp C Z))),
        homCast (C := C.toCat) rfl (congrArg (interp C) e) kA = kB →
        homCast (C := C.toCat) rfl (congrArg (interp C) e') kA' = kB' →
        C.toCat.comp gA kA = C.toCat.id _ →
        C.toCat.comp kB gB = C.toCat.id _ →
        C.toCat.comp kA' (C.toCat.comp (C.expMap (C.prodMap f g) h) gA) =
          homCast (C := strictCat C) e.symm e'.symm
            (C.toCat.comp kB' (C.toCat.comp (C.expMap (C.prodMap f g) h) gB)) := by
      intro A A' B B' e e' kA kA' kB kB' gA gB hk hk' h1 h2
      subst e; subst e'
      rw [homCast_rfl] at hk hk' ⊢
      subst hk; subst hk'
      have hg : gA = gB := by
        calc gA = C.toCat.comp gA (C.toCat.id _) := (C.toCat.comp_id gA).symm
          _ = C.toCat.comp gA (C.toCat.comp kA gB) := by rw [h2]
          _ = C.toCat.comp (C.toCat.comp gA kA) gB := (C.toCat.assoc _ _ _).symm
          _ = gB := by rw [h1, C.toCat.id_comp]
      rw [hg]
    exact hgen (expNF (X ++ Y) Z) (expNF (X' ++ Y') Z') (expNF X (expNF Y Z)) (expNF X' (expNF Y' Z'))
      (expNF_append_left X Y Z) (expNF_append_left X' Y' Z') _ _ _ _ _ _
      (eps_append_left C X Y Z) (eps_append_left C X' Y' Z')
      (by
        rw [C.toCat.assoc, ← C.toCat.assoc (eps C (X ++ Y) Z).inv, (eps C (X ++ Y) Z).inv_hom,
          C.toCat.id_comp, expMap_comp, (mu C X Y).inv_hom, C.toCat.id_comp, expMap_id])
      (by
        rw [C.toCat.assoc, C.toCat.assoc, ← C.toCat.assoc (isoExpProdLeft C _ _ _).hom,
          (isoExpProdLeft C _ _ _).hom_inv, C.toCat.id_comp, ← C.toCat.assoc (C.expMap _ _),
          expMap_comp, C.toCat.id_comp, (eps C Y Z).hom_inv, expMap_id, C.toCat.id_comp,
          (eps C X (expNF Y Z)).hom_inv])
  exp_unit_right_map f := C.term_uniq _ _
  exp_prod_right_map {X X' Y Y' Z Z'} f g h := by
    rw [strictCCC_prodMap, strictCCC_expMap, strictCCC_prodMap, strictCCC_expMap, strictCCC_expMap]
    apply homCast_eq_of_iso
    have hlhs : C.toCat.comp (eps C X' (Y' ++ Z')).hom
        (C.toCat.comp (C.expMap f (C.toCat.comp (mu C Y' Z').hom (C.toCat.comp (C.prodMap g h) (mu C Y Z).inv)))
          (eps C X (Y ++ Z)).inv) =
      C.toCat.comp (C.toCat.comp (eps C X' (Y' ++ Z')).hom (C.expMap (C.toCat.id _) (mu C Y' Z').hom))
        (C.toCat.comp (C.expMap f (C.prodMap g h))
          (C.toCat.comp (C.expMap (C.toCat.id _) (mu C Y Z).inv) (eps C X (Y ++ Z)).inv)) := by
      have h1 : C.expMap f (C.toCat.comp (mu C Y' Z').hom (C.toCat.comp (C.prodMap g h) (mu C Y Z).inv)) =
          C.toCat.comp (C.expMap (C.toCat.id _) (mu C Y' Z').hom)
            (C.toCat.comp (C.expMap f (C.prodMap g h)) (C.expMap (C.toCat.id _) (mu C Y Z).inv)) := by
        rw [expMap_comp, expMap_comp, C.toCat.id_comp, C.toCat.comp_id]
      rw [h1, C.toCat.assoc, C.toCat.assoc, C.toCat.assoc]
    have hrhs : C.toCat.comp (mu C (expNF X' Y') (expNF X' Z')).hom
        (C.toCat.comp (C.prodMap (C.toCat.comp (eps C X' Y').hom (C.toCat.comp (C.expMap f g) (eps C X Y).inv))
            (C.toCat.comp (eps C X' Z').hom (C.toCat.comp (C.expMap f h) (eps C X Z).inv)))
          (mu C (expNF X Y) (expNF X Z)).inv) =
      C.toCat.comp (C.toCat.comp (mu C (expNF X' Y') (expNF X' Z')).hom
          (C.toCat.comp (C.prodMap (eps C X' Y').hom (eps C X' Z').hom) (isoExpProdRight C _ _ _).hom))
        (C.toCat.comp (C.expMap f (C.prodMap g h))
          (C.toCat.comp (isoExpProdRight C _ _ _).inv
            (C.toCat.comp (C.prodMap (eps C X Y).inv (eps C X Z).inv)
              (mu C (expNF X Y) (expNF X Z)).inv))) := by
      have h1 : C.prodMap (C.toCat.comp (eps C X' Y').hom (C.toCat.comp (C.expMap f g) (eps C X Y).inv))
          (C.toCat.comp (eps C X' Z').hom (C.toCat.comp (C.expMap f h) (eps C X Z).inv)) =
          C.toCat.comp (C.prodMap (eps C X' Y').hom (eps C X' Z').hom)
            (C.toCat.comp (C.prodMap (C.expMap f g) (C.expMap f h))
              (C.prodMap (eps C X Y).inv (eps C X Z).inv)) := by
        rw [prodMap_comp, prodMap_comp]
      rw [h1]
      simp only [C.toCat.assoc]
      congr 1; congr 1
      rw [← C.toCat.assoc (isoExpProdRight C _ _ _).hom, nat_expProdRight, C.toCat.assoc,
        ← C.toCat.assoc (isoExpProdRight C _ _ _).hom,
        (isoExpProdRight C _ _ _).hom_inv, C.toCat.id_comp]
    rw [hlhs, hrhs]
    have hgen : ∀ (A A' B B' : NF C.toCat.Obj) (e : A = B) (e' : A' = B')
        (kA : C.toCat.Hom (C.exp (interp C X) (C.prod (interp C Y) (interp C Z))) (interp C A))
        (kA' : C.toCat.Hom (C.exp (interp C X') (C.prod (interp C Y') (interp C Z'))) (interp C A'))
        (kB : C.toCat.Hom (C.exp (interp C X) (C.prod (interp C Y) (interp C Z))) (interp C B))
        (kB' : C.toCat.Hom (C.exp (interp C X') (C.prod (interp C Y') (interp C Z'))) (interp C B'))
        (gA : C.toCat.Hom (interp C A) (C.exp (interp C X) (C.prod (interp C Y) (interp C Z))))
        (gB : C.toCat.Hom (interp C B) (C.exp (interp C X) (C.prod (interp C Y) (interp C Z)))),
        homCast (C := C.toCat) rfl (congrArg (interp C) e) kA = kB →
        homCast (C := C.toCat) rfl (congrArg (interp C) e') kA' = kB' →
        C.toCat.comp gA kA = C.toCat.id _ →
        C.toCat.comp kB gB = C.toCat.id _ →
        C.toCat.comp kA' (C.toCat.comp (C.expMap f (C.prodMap g h)) gA) =
          homCast (C := strictCat C) e.symm e'.symm
            (C.toCat.comp kB' (C.toCat.comp (C.expMap f (C.prodMap g h)) gB)) := by
      intro A A' B B' e e' kA kA' kB kB' gA gB hk hk' h1 h2
      subst e; subst e'
      rw [homCast_rfl] at hk hk' ⊢
      subst hk; subst hk'
      have hg : gA = gB := by
        calc gA = C.toCat.comp gA (C.toCat.id _) := (C.toCat.comp_id gA).symm
          _ = C.toCat.comp gA (C.toCat.comp kA gB) := by rw [h2]
          _ = C.toCat.comp (C.toCat.comp gA kA) gB := (C.toCat.assoc _ _ _).symm
          _ = gB := by rw [h1, C.toCat.id_comp]
      rw [hg]
    exact hgen (expNF X (Y ++ Z)) (expNF X' (Y' ++ Z'))
      (expNF X Y ++ expNF X Z) (expNF X' Y' ++ expNF X' Z')
      (expNF_append_right X Y Z) (expNF_append_right X' Y' Z') _ _ _ _ _ _
      (eps_append_right C X Y Z) (eps_append_right C X' Y' Z')
      (by
        rw [C.toCat.assoc, ← C.toCat.assoc (eps C X (Y ++ Z)).inv, (eps C X (Y ++ Z)).inv_hom,
          C.toCat.id_comp, expMap_comp, C.toCat.id_comp, (mu C Y Z).inv_hom, expMap_id])
      (by
        rw [C.toCat.assoc, C.toCat.assoc, ← C.toCat.assoc (isoExpProdRight C _ _ _).hom,
          (isoExpProdRight C _ _ _).hom_inv, C.toCat.id_comp, ← C.toCat.assoc (C.prodMap _ _),
          prodMap_comp, (eps C X Y).hom_inv, (eps C X Z).hom_inv, prodMap_id, C.toCat.id_comp,
          (mu C (expNF X Y) (expNF X Z)).hom_inv])

/-! ### Equivalence `strictCat C ≃ C.toCat` -/

private def strictEquiv : CatEquiv (strictCat C) C.toCat where
  toFun :=
    { obj := interp C
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  invFun :=
    { obj := fun X => [Tree.atom X]
      map := fun f => C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp f (isoUnitRight C _).hom)
      map_id := fun X => by
        change C.toCat.comp (isoUnitRight C X).inv (C.toCat.comp (C.toCat.id X) (isoUnitRight C X).hom) =
          C.toCat.id (C.prod X C.terminal)
        rw [C.toCat.id_comp, (isoUnitRight C X).inv_hom]
      map_comp := fun g f => by
        change C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp (C.toCat.comp g f) (isoUnitRight C _).hom) =
          C.toCat.comp (C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp g (isoUnitRight C _).hom))
            (C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp f (isoUnitRight C _).hom))
        rw [C.toCat.assoc, C.toCat.assoc, C.toCat.assoc g,
          ← C.toCat.assoc (isoUnitRight C _).hom, (isoUnitRight C _).hom_inv, C.toCat.id_comp] }
  unitIso :=
    { app := fun N =>
        { hom := (isoUnitRight C (interp C N)).inv
          inv := (isoUnitRight C (interp C N)).hom
          hom_inv := (isoUnitRight C (interp C N)).inv_hom
          inv_hom := (isoUnitRight C (interp C N)).hom_inv }
      naturality := fun f => by
        change C.toCat.comp (isoUnitRight C _).inv f =
          C.toCat.comp (C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp f (isoUnitRight C _).hom))
            (isoUnitRight C _).inv
        rw [C.toCat.assoc, C.toCat.assoc, (isoUnitRight C _).hom_inv, C.toCat.comp_id] }
  counitIso :=
    { app := fun X => isoUnitRight C X
      naturality := fun f => by
        change C.toCat.comp (isoUnitRight C _).hom
            (C.toCat.comp (isoUnitRight C _).inv (C.toCat.comp f (isoUnitRight C _).hom)) =
          C.toCat.comp f (isoUnitRight C _).hom
        rw [← C.toCat.assoc, (isoUnitRight C _).hom_inv, C.toCat.id_comp] }

private theorem strictifyCCC_free : IsFreeCCCAlg C.toCat.Obj (strictifyCCC C).toAlg :=
  isFree_NF_alg C.toCat.Obj (strictifyCCC C).toAlg rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

end Strictification

/-! ### Nondegenerate witness: the 2-element Boolean algebra as a CCC -/

private def BoolHom (a b : Bool) : Type :=
  PLift (a = false ∨ b = true)

private def boolCat : Cat where
  Obj := Bool
  Hom := BoolHom
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} g f := ⟨by
    have hf := f.down; have hg := g.down
    cases a <;> cases b <;> cases c <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def boolCCC : CCC where
  toCat := boolCat
  terminal := true
  termMap _ := ⟨Or.inr rfl⟩
  term_uniq f g := by cases f; cases g; rfl
  prod a b := a && b
  fst {a b} := ⟨by cases a <;> cases b <;> simp⟩
  snd {a b} := ⟨by cases a <;> cases b <;> simp⟩
  pair {w a b} f g := ⟨by
    have hf := f.down; have hg := g.down
    cases w <;> cases a <;> cases b <;> simp_all⟩
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_uniq _ := rfl
  exp a b := !a || b
  eval {a b} := ⟨by cases a <;> cases b <;> simp⟩
  curry {w a b} f := ⟨by
    have hf := f.down
    cases w <;> cases a <;> cases b <;> simp_all⟩
  eval_curry _ := rfl
  curry_uniq _ := rfl

private theorem boolCCC_noniso : CatIso boolCCC.toCat true false → False := by
  intro e
  have h := e.hom.down
  rcases h with h | h <;> cases h

end OMA.S_mo_362771_Proof

theorem OMA.solution : type_of% @OMA.S_mo_362771.main := by
  refine ⟨?_, ?_⟩
  · intro C
    exact ⟨OMA.S_mo_362771_Proof.strictifyCCC C,
      ⟨OMA.S_mo_362771_Proof.strictEquiv C⟩,
      OMA.S_mo_362771_Proof.strictifyCCC_free C⟩
  · exact ⟨OMA.S_mo_362771_Proof.boolCCC, true, false, OMA.S_mo_362771_Proof.boolCCC_noniso⟩
