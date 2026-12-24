import OMAStatements.S_mo_507760

open OMA.S_mo_507760

namespace PastingProof

universe u

variable {I : Cat.{0}} {G : Cat.{u}}

private theorem natExt {A B : Presheaf I} {f g : PShNat A B}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  funext a x
  exact h a x

private def ident (A : Presheaf I) : PShNat A A where
  app _ x := x
  natural _ _ := rfl

private theorem splitBij {A B C D F : Presheaf I}
    {f : PShNat A B} {g : PShNat C D}
    (a : PShNat A C) (b : PShNat C A) (c : PShNat B D) (d : PShNat D B)
    (ab : pshNatComp a b = ident A) (cd : pshNatComp c d = ident B)
    (ac : pshNatComp a g = pshNatComp f c) (bd : pshNatComp b f = pshNatComp g d)
    (hg : IsBijective (fun h : PShNat D F => pshNatComp g h)) :
    IsBijective (fun h : PShNat B F => pshNatComp f h) := by
  constructor
  · intro x y h
    change pshNatComp f x = pshNatComp f y at h
    have e : pshNatComp d x = pshNatComp d y := by
      apply hg.1
      change pshNatComp (pshNatComp g d) x = pshNatComp (pshNatComp g d) y
      rw [← bd]
      exact congrArg (pshNatComp b) h
    have t : pshNatComp (pshNatComp c d) x = pshNatComp (pshNatComp c d) y :=
      congrArg (pshNatComp c) e
    rw [cd] at t
    exact t
  · intro x
    obtain ⟨y, hy⟩ := hg.2 (pshNatComp b x)
    refine ⟨pshNatComp c y, ?_⟩
    change pshNatComp (pshNatComp f c) y = x
    rw [← ac]
    have t : pshNatComp (pshNatComp a g) y = pshNatComp (pshNatComp a b) x :=
      congrArg (pshNatComp a) hy
    rw [ab] at t
    exact t

section
variable {Z X Y X' Y' : G.Obj}
    {s : G.Hom Z X} {t : G.Hom Z Y} {s' : G.Hom Z X'} {t' : G.Hom Z Y'}
    (N : NerveFunctor G I) (P : PushoutIn G s t) (Q : PushoutIn G s' t')
    (l : G.Hom X X') (r : G.Hom Y Y')
    (hl : G.comp s l = s') (hr : G.comp t r = t')

include hl hr in
private theorem compat :
    G.comp s (G.comp l Q.inl) = G.comp t (G.comp r Q.inr) := by
  rw [← G.comp_assoc, ← G.comp_assoc, hl, hr, Q.comm]

private def topMap (hl : G.comp s l = s') (hr : G.comp t r = t') :
    PShNat (pshPushout (N.map s) (N.map t)) (pshPushout (N.map s') (N.map t')) :=
  pshPushoutDesc
    { app := fun a x => Quot.mk (PushoutRel (N.map s') (N.map t') a)
        (Sum.inl ((N.map l).app a x))
      natural := fun f x => congrArg (fun z => Quot.mk _ (Sum.inl z)) ((N.map l).natural f x) }
    { app := fun a y => Quot.mk (PushoutRel (N.map s') (N.map t') a)
        (Sum.inr ((N.map r).app a y))
      natural := fun f y => congrArg (fun z => Quot.mk _ (Sum.inr z)) ((N.map r).natural f y) }
    (fun a z => by
      change Quot.mk (PushoutRel (N.map s') (N.map t') a)
        (Sum.inl ((N.map l).app a ((N.map s).app a z))) =
        Quot.mk _ (Sum.inr ((N.map r).app a ((N.map t).app a z)))
      rw [← N.map_comp, ← N.map_comp, hl, hr]
      exact Quot.sound (PushoutRel.glue z))

include hl hr in
private theorem square :
    pshNatComp (topMap N l r hl hr) (pushoutComparison N Q) =
    pshNatComp (pushoutComparison N P)
      (N.map (P.desc _ _ (compat Q l r hl hr))) := by
  apply natExt
  intro a q
  induction q using Quot.ind with
  | _ w =>
    cases w with
    | inl x =>
      change (N.map Q.inl).app a ((N.map l).app a x) =
        (N.map (P.desc _ _ (compat Q l r hl hr))).app a ((N.map P.inl).app a x)
      rw [← N.map_comp, ← N.map_comp, P.desc_inl]
    | inr y =>
      change (N.map Q.inr).app a ((N.map r).app a y) =
        (N.map (P.desc _ _ (compat Q l r hl hr))).app a ((N.map P.inr).app a y)
      rw [← N.map_comp, ← N.map_comp, P.desc_inr]

include hl hr in
private theorem smaller (l' : G.Hom X' X) (r' : G.Hom Y' Y)
    (hl' : G.comp s' l' = s) (hr' : G.comp t' r' = t)
    (el : G.comp l l' = G.id X) (er : G.comp r r' = G.id Y)
    {F : Presheaf I}
    (h : IsBijective (fun g : PShNat (N.obj Q.apex) F => pshNatComp (pushoutComparison N Q) g)) :
    IsBijective (fun g : PShNat (N.obj P.apex) F => pshNatComp (pushoutComparison N P) g) := by
  refine splitBij _ _ _ _ ?_ ?_ (square N P Q l r hl hr) (square N Q P l' r' hl' hr') h
  · apply natExt
    intro a q
    induction q using Quot.ind with
    | _ w =>
      cases w with
      | inl x =>
        apply congrArg (fun z => Quot.mk (PushoutRel (N.map s) (N.map t) a) (Sum.inl z))
        rw [← N.map_comp, el, N.map_id]
      | inr y =>
        apply congrArg (fun z => Quot.mk (PushoutRel (N.map s) (N.map t) a) (Sum.inr z))
        rw [← N.map_comp, er, N.map_id]
  · let e := P.desc _ _ (compat Q l r hl hr)
    let d := Q.desc _ _ (compat P l' r' hl' hr')
    have ed : G.comp e d = G.id P.apex := by
      refine Eq.trans (P.desc_uniq P.inl P.inr P.comm _ ?_ ?_)
        (P.desc_uniq _ _ P.comm _ (G.comp_id P.inl) (G.comp_id P.inr)).symm
      · unfold e d
        rw [← G.comp_assoc, P.desc_inl, G.comp_assoc, Q.desc_inl,
          ← G.comp_assoc, el, G.id_comp]
      · unfold e d
        rw [← G.comp_assoc, P.desc_inr, G.comp_assoc, Q.desc_inr,
          ← G.comp_assoc, er, G.id_comp]
    apply natExt
    intro a x
    change (N.map d).app a ((N.map e).app a x) = x
    rw [← N.map_comp, ed, N.map_id]

end

private theorem pasting (n : Nat) (S : GlobularCellSystem n)
    (A : PShMor S.Upsilon → Prop) (hA : ∀ f, EqualDimPasting S f → A f)
    (i j k : Fin (n + 1)) (hij : i.val < j.val) (hik : i.val < k.val) :
    IsLocalEquiv A (pastingMap S i j k hij hik).hom := by
  intro F hF
  let m : Fin (n + 1) := ⟨max j.val k.val, by omega⟩
  have hj : j.val ≤ m.val := Nat.le_max_left _ _
  have hk : k.val ≤ m.val := Nat.le_max_right _ _
  have hi := Nat.lt_of_lt_of_le hij hj
  exact smaller S.nu (S.cellPushout i j k hij hik) (S.cellPushout i m m hi hi)
    (S.embed j m hj) (S.embed k m hk) (S.embed_tgt i j m hij hj) (S.embed_src i k m hik hk)
    (S.retract j m hj) (S.retract k m hk) (S.retract_tgt i j m hij hj)
    (S.retract_src i k m hik hk) (S.retract_embed j m hj) (S.retract_embed k m hk)
    (F := F) (hF _ (hA _ ⟨i, m, hi, rfl⟩))

private theorem sameLocal (n : Nat) (S : GlobularCellSystem n)
    (A : PShMor S.Upsilon → Prop) (F : Presheaf S.Upsilon) :
    IsLocal (fun f => A f ∨ EqualDimPasting S f) F ↔
    IsLocal (fun f => A f ∨ GeneralPasting S f) F := by
  constructor
  · intro h f hf
    rcases hf with ha | ⟨i, j, k, hij, hik, rfl⟩
    · exact h f (Or.inl ha)
    · exact pasting n S (fun g => A g ∨ EqualDimPasting S g)
        (fun _ e => Or.inr e) i j k hij hik F h
  · intro h f hf
    apply h
    rcases hf with ha | ⟨i, m, hi, rfl⟩
    · exact Or.inl ha
    · exact Or.inr ⟨i, m, m, hi, hi, rfl⟩

private def disc (T : Type) : PosetCat where
  Obj := T
  Hom x y := PLift (x = y)
  id1 _ := ⟨rfl⟩
  comp1 f g := ⟨f.down.trans g.down⟩
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm {x y f g} _ _ := by cases f; cases g; rfl
  comp1_mono _ _ := trivial

private def fromDisc {T : Type} {W : PosetCat} (f : T → W.Obj) :
    PosetFunctor (disc T) W where
  obj := f
  map1 {x y} e := by
    change PLift (x = y) at e
    obtain ⟨rfl⟩ := e
    exact W.id1 _
  map1_id _ := rfl
  map1_comp {x y z} e d := by
    obtain ⟨rfl⟩ := e
    obtain ⟨rfl⟩ := d
    exact (W.id1_comp1 _).symm
  map2 _ := W.le2_refl _

private theorem discExt {T : Type} {W : PosetCat} {p q : PosetFunctor (disc T) W}
    (h : ∀ x, p.obj x = q.obj x) : p = q := by
  have eq := funext h
  cases p with
  | mk f a ai ac am =>
    cases q with
    | mk g b bi bc bm =>
      change f = g at eq
      subst g
      have ab : @a = @b := by
        funext x y e
        obtain ⟨rfl⟩ := e
        exact (ai x).trans (bi x).symm
      subst ab
      rfl

private def point : PosetFunctor (disc Unit) (disc Bool) :=
  fromDisc (fun _ => false)

private def left : PosetFunctor (disc Bool) (disc (Option Bool)) :=
  fromDisc (fun b => if b then some false else none)

private def right : PosetFunctor (disc Bool) (disc (Option Bool)) :=
  fromDisc (fun b => if b then some true else none)

private def joinObj {W : PosetCat} (p q : PosetFunctor (disc Bool) W) :
    Option Bool → W.Obj
  | none => p.obj false
  | some false => p.obj true
  | some true => q.obj true

private def wedge : PushoutIn posetCatCat point point where
  apex := disc (Option Bool)
  inl := left
  inr := right
  comm := by apply discExt; intro; rfl
  desc p q _ := fromDisc (joinObj p q)
  desc_inl p q _ := by
    apply discExt
    intro x
    cases x <;> rfl
  desc_inr p q h := by
    apply discExt
    intro x
    cases x
    · exact congrArg (fun f : PosetFunctor (disc Unit) _ => f.obj ()) h
    · rfl
  desc_uniq p q _ k hl hr := by
    apply discExt
    intro x
    have l := fun b => congrArg (fun f : PosetFunctor (disc Bool) _ => f.obj b) hl
    have r := fun b => congrArg (fun f : PosetFunctor (disc Bool) _ => f.obj b) hr
    match x with
    | none => exact l false
    | some false => exact l true
    | some true => exact r true

private def trivialPush (X : G.Obj) : PushoutIn G (G.id X) (G.id X) where
  apex := X
  inl := G.id X
  inr := G.id X
  comm := rfl
  desc p _ _ := p
  desc_inl p _ _ := G.id_comp p
  desc_inr _ q h := h.trans (G.id_comp q)
  desc_uniq _ _ _ k h _ := (G.id_comp k).symm.trans h

-- Both positive dimensions use the same discrete two-object category.
private def cell : Nat → PosetCat
  | 0 => disc Unit
  | _ + 1 => disc Bool

private def inc : (i j : Nat) → PosetFunctor (cell i) (cell j)
  | 0, 0 => posetCatCat.id (disc Unit)
  | 0, _ + 1 => point
  | _ + 1, 0 => fromDisc (fun _ => ())
  | _ + 1, _ + 1 => posetCatCat.id (disc Bool)

private theorem splitInc (i j : Nat) (h : i ≤ j) :
    posetCatCat.comp (inc i j) (inc j i) = posetCatCat.id (cell i) := by
  cases i <;> cases j
  · rfl
  · apply discExt
    intro x
    rfl
  · omega
  · rfl

private theorem incComp (i j k : Nat) (hj : 0 < j) (hk : 0 < k) :
    posetCatCat.comp (inc i j) (inc j k) = inc i k := by
  cases j
  · omega
  cases k
  · omega
  cases i <;> rfl

private def cellsPush (i j k : Nat) (hj : i < j) (hk : i < k) :
    PushoutIn posetCatCat (inc i j) (inc i k) := by
  cases j
  · omega
  cases k
  · omega
  cases i
  · exact wedge
  · exact trivialPush (G := posetCatCat) (disc Bool)

private def indices : Cat.{0} where
  Obj := Fin 3
  Hom a b := PosetFunctor (cell a.val) (cell b.val)
  id a := posetCatCat.id (cell a.val)
  comp f g := posetCatCat.comp f g
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def nerve : NerveFunctor posetCatCat indices where
  obj X :=
    { obj := fun a => PosetFunctor (cell a.val) X
      map := fun f g => posetCatCat.comp f g
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  map F :=
    { app := fun _ g => posetCatCat.comp g F
      natural := fun _ _ => rfl }
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

private def model : GlobularCellSystem 2 where
  G := posetCatCat
  Upsilon := indices
  nu := nerve
  cell a := cell a.val
  srcIncl i j _ := inc i.val j.val
  tgtIncl i j _ := inc i.val j.val
  embed i j _ := inc i.val j.val
  retract i j _ := inc j.val i.val
  retract_embed i j h := splitInc i.val j.val h
  embed_src i j k h e := incComp i.val j.val k.val (by omega) (by omega)
  embed_tgt i j k h e := incComp i.val j.val k.val (by omega) (by omega)
  retract_src i j k h e := incComp i.val k.val j.val (by omega) (by omega)
  retract_tgt i j k h e := incComp i.val k.val j.val (by omega) (by omega)
  cellPushout i j k hj hk := cellsPush i.val j.val k.val hj hk

private theorem missing :
    ¬ IsSurjAt (pastingMap model 0 1 2 Nat.zero_lt_one Nat.zero_lt_two).hom
      (show Fin 3 from 1) := by
  let y : PosetFunctor (disc Bool) (disc (Option Bool)) := fromDisc some
  intro h
  obtain ⟨q, eq⟩ := h y
  induction q using Quot.ind with
  | _ s =>
    cases s with
    | inl f =>
      change PosetFunctor (disc Bool) (disc Bool) at f
      change posetCatCat.comp f left = y at eq
      have t : left.obj (f.obj true) = some true :=
        congrArg (fun g : PosetFunctor (disc Bool) (disc (Option Bool)) => g.obj true) eq
      cases e : f.obj true <;> rw [e] at t <;> cases t
    | inr f =>
      change PosetFunctor (disc Bool) (disc Bool) at f
      change posetCatCat.comp f right = y at eq
      have t : right.obj (f.obj false) = some false :=
        congrArg (fun g : PosetFunctor (disc Bool) (disc (Option Bool)) => g.obj false) eq
      cases e : f.obj false <;> rw [e] at t <;> cases t

end PastingProof

open PastingProof

theorem OMA.solution : type_of% @OMA.S_mo_507760.main := by
  refine ⟨pasting, sameLocal, model, (show Fin 3 from 1), rfl, missing, ?_⟩
  intro A h
  exact pasting 2 model A h 0 1 2 Nat.zero_lt_one Nat.zero_lt_two
