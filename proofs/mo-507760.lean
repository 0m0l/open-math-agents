import OMAStatements.S_mo_507760

namespace Sol

open OMA.S_mo_507760

universe u

-- Presheaf-level generalities

theorem pshNat_ext {I : Cat.{0}} {F G : Presheaf I} (α β : PShNat F G)
    (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  obtain ⟨app1, nat1⟩ := α
  obtain ⟨app2, nat2⟩ := β
  have e : app1 = app2 := funext fun a => funext fun x => h a x
  subst e
  rfl

theorem bij_of_retract {I : Cat.{0}} {A B A' B' F : Presheaf I}
    (φ : PShNat A B) (φ' : PShNat A' B')
    (sA : PShNat A A') (rA : PShNat A' A) (sB : PShNat B B') (rB : PShNat B' B)
    (hA : ∀ a x, rA.app a (sA.app a x) = x)
    (hB : ∀ a x, rB.app a (sB.app a x) = x)
    (h1 : ∀ a x, sB.app a (φ.app a x) = φ'.app a (sA.app a x))
    (h2 : ∀ a x, rB.app a (φ'.app a x) = φ.app a (rA.app a x))
    (hbij : IsBijective (fun g : PShNat B' F => pshNatComp φ' g)) :
    IsBijective (fun g : PShNat B F => pshNatComp φ g) := by
  obtain ⟨hinj, hsurj⟩ := hbij
  refine ⟨?_, ?_⟩
  · intro g h hgh
    have hgh' : ∀ a x, g.app a (φ.app a x) = h.app a (φ.app a x) := fun a x =>
      congrArg (fun t : PShNat A F => t.app a x) hgh
    have e : pshNatComp rB g = pshNatComp rB h := by
      apply hinj
      apply pshNat_ext
      intro a x
      show g.app a (rB.app a (φ'.app a x)) = h.app a (rB.app a (φ'.app a x))
      rw [h2]
      exact hgh' a (rA.app a x)
    apply pshNat_ext
    intro a x
    calc g.app a x = g.app a (rB.app a (sB.app a x)) := by rw [hB]
      _ = (pshNatComp rB g).app a (sB.app a x) := rfl
      _ = (pshNatComp rB h).app a (sB.app a x) := by rw [e]
      _ = h.app a (rB.app a (sB.app a x)) := rfl
      _ = h.app a x := by rw [hB]
  · intro hh
    obtain ⟨g', hg'⟩ := hsurj (pshNatComp rA hh)
    have hg'' : ∀ a y, g'.app a (φ'.app a y) = hh.app a (rA.app a y) := fun a y =>
      congrArg (fun t : PShNat A' F => t.app a y) hg'
    refine ⟨pshNatComp sB g', ?_⟩
    apply pshNat_ext
    intro a x
    show g'.app a (sB.app a (φ.app a x)) = hh.app a x
    rw [h1, hg'', hA]

def pinl {I : Cat.{0}} {Z X Y : Presheaf I} (u : PShNat Z X) (v : PShNat Z Y) :
    PShNat X (pshPushout u v) where
  app a x := Quot.mk (PushoutRel u v a) (Sum.inl x)
  natural _ _ := rfl

def pinr {I : Cat.{0}} {Z X Y : Presheaf I} (u : PShNat Z X) (v : PShNat Z Y) :
    PShNat Y (pshPushout u v) where
  app a y := Quot.mk (PushoutRel u v a) (Sum.inr y)
  natural _ _ := rfl

def pushoutMap {I : Cat.{0}} {Z X Y X' Y' : Presheaf I}
    {u : PShNat Z X} {v : PShNat Z Y} {u' : PShNat Z X'} {v' : PShNat Z Y'}
    (fx : PShNat X X') (fy : PShNat Y Y')
    (hx : ∀ a z, fx.app a (u.app a z) = u'.app a z)
    (hy : ∀ a z, fy.app a (v.app a z) = v'.app a z) :
    PShNat (pshPushout u v) (pshPushout u' v') :=
  pshPushoutDesc (u := u) (v := v) (pshNatComp fx (pinl u' v')) (pshNatComp fy (pinr u' v'))
    (fun a z => by
      show Quot.mk (PushoutRel u' v' a) (Sum.inl (fx.app a (u.app a z))) =
        Quot.mk (PushoutRel u' v' a) (Sum.inr (fy.app a (v.app a z)))
      rw [hx, hy]
      exact Quot.sound (PushoutRel.glue z))

theorem pushoutMap_retr {I : Cat.{0}} {Z X Y X' Y' : Presheaf I}
    {u : PShNat Z X} {v : PShNat Z Y} {u' : PShNat Z X'} {v' : PShNat Z Y'}
    (fx : PShNat X X') (fy : PShNat Y Y') (gx : PShNat X' X) (gy : PShNat Y' Y)
    (hx : ∀ a z, fx.app a (u.app a z) = u'.app a z)
    (hy : ∀ a z, fy.app a (v.app a z) = v'.app a z)
    (hx' : ∀ a z, gx.app a (u'.app a z) = u.app a z)
    (hy' : ∀ a z, gy.app a (v'.app a z) = v.app a z)
    (ex : ∀ a x, gx.app a (fx.app a x) = x) (ey : ∀ a y, gy.app a (fy.app a y) = y) :
    ∀ a w, (pushoutMap gx gy hx' hy').app a ((pushoutMap fx fy hx hy).app a w) = w := by
  intro a w
  induction w using Quot.ind with
  | _ s =>
    cases s with
    | inl x => exact congrArg (fun t => Quot.mk (PushoutRel u v a) (Sum.inl t)) (ex a x)
    | inr y => exact congrArg (fun t => Quot.mk (PushoutRel u v a) (Sum.inr t)) (ey a y)

theorem comparison_square {G : Cat.{u}} {I : Cat.{0}} (nu : NerveFunctor G I)
    {Z X Y X' Y' : G.Obj} {u : G.Hom Z X} {v : G.Hom Z Y} {u' : G.Hom Z X'} {v' : G.Hom Z Y'}
    (P : PushoutIn G u v) (P' : PushoutIn G u' v') (ex : G.Hom X X') (ey : G.Hom Y Y')
    (hx : ∀ a z, (nu.map ex).app a ((nu.map u).app a z) = (nu.map u').app a z)
    (hy : ∀ a z, (nu.map ey).app a ((nu.map v).app a z) = (nu.map v').app a z)
    (s : G.Hom P.apex P'.apex)
    (hs1 : G.comp P.inl s = G.comp ex P'.inl) (hs2 : G.comp P.inr s = G.comp ey P'.inr) :
    ∀ a w, (nu.map s).app a ((pushoutComparison nu P).app a w) =
      (pushoutComparison nu P').app a
        ((pushoutMap (nu.map ex) (nu.map ey) hx hy).app a w) := by
  intro a w
  induction w using Quot.ind with
  | _ t =>
    cases t with
    | inl x =>
      show (nu.map s).app a ((nu.map P.inl).app a x) =
        (nu.map P'.inl).app a ((nu.map ex).app a x)
      rw [← nu.map_comp, ← nu.map_comp, hs1]
    | inr y =>
      show (nu.map s).app a ((nu.map P.inr).app a y) =
        (nu.map P'.inr).app a ((nu.map ey).app a y)
      rw [← nu.map_comp, ← nu.map_comp, hs2]

-- Retract of a pasting map onto an equal-dimension one

def upMap {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.Hom (S.cellPushout i j k hij hik).apex (S.cellPushout i m m him him).apex :=
  (S.cellPushout i j k hij hik).desc
    (S.G.comp (S.embed j m hjm) (S.cellPushout i m m him him).inl)
    (S.G.comp (S.embed k m hkm) (S.cellPushout i m m him him).inr)
    (by
      rw [← S.G.comp_assoc, ← S.G.comp_assoc, S.embed_tgt i j m hij hjm,
        S.embed_src i k m hik hkm]
      exact (S.cellPushout i m m him him).comm)

def downMap {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.Hom (S.cellPushout i m m him him).apex (S.cellPushout i j k hij hik).apex :=
  (S.cellPushout i m m him him).desc
    (S.G.comp (S.retract j m hjm) (S.cellPushout i j k hij hik).inl)
    (S.G.comp (S.retract k m hkm) (S.cellPushout i j k hij hik).inr)
    (by
      rw [← S.G.comp_assoc, ← S.G.comp_assoc, S.retract_tgt i j m hij hjm,
        S.retract_src i k m hik hkm]
      exact (S.cellPushout i j k hij hik).comm)

theorem up_inl {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.comp (S.cellPushout i j k hij hik).inl (upMap S i j k m hij hik him hjm hkm) =
      S.G.comp (S.embed j m hjm) (S.cellPushout i m m him him).inl :=
  (S.cellPushout i j k hij hik).desc_inl _ _ _

theorem up_inr {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.comp (S.cellPushout i j k hij hik).inr (upMap S i j k m hij hik him hjm hkm) =
      S.G.comp (S.embed k m hkm) (S.cellPushout i m m him him).inr :=
  (S.cellPushout i j k hij hik).desc_inr _ _ _

theorem down_inl {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.comp (S.cellPushout i m m him him).inl (downMap S i j k m hij hik him hjm hkm) =
      S.G.comp (S.retract j m hjm) (S.cellPushout i j k hij hik).inl :=
  (S.cellPushout i m m him him).desc_inl _ _ _

theorem down_inr {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.comp (S.cellPushout i m m him him).inr (downMap S i j k m hij hik him hjm hkm) =
      S.G.comp (S.retract k m hkm) (S.cellPushout i j k hij hik).inr :=
  (S.cellPushout i m m him him).desc_inr _ _ _

theorem up_down {n : Nat} (S : GlobularCellSystem.{u} n) (i j k m : Fin (n + 1))
    (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1) (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1) :
    S.G.comp (upMap S i j k m hij hik him hjm hkm) (downMap S i j k m hij hik him hjm hkm) =
      S.G.id (S.cellPushout i j k hij hik).apex := by
  have e1 : S.G.comp (S.cellPushout i j k hij hik).inl
      (S.G.comp (upMap S i j k m hij hik him hjm hkm) (downMap S i j k m hij hik him hjm hkm)) =
      (S.cellPushout i j k hij hik).inl := by
    rw [← S.G.comp_assoc, up_inl S i j k m hij hik him hjm hkm, S.G.comp_assoc,
      down_inl S i j k m hij hik him hjm hkm, ← S.G.comp_assoc, S.retract_embed, S.G.id_comp]
  have e2 : S.G.comp (S.cellPushout i j k hij hik).inr
      (S.G.comp (upMap S i j k m hij hik him hjm hkm) (downMap S i j k m hij hik him hjm hkm)) =
      (S.cellPushout i j k hij hik).inr := by
    rw [← S.G.comp_assoc, up_inr S i j k m hij hik him hjm hkm, S.G.comp_assoc,
      down_inr S i j k m hij hik him hjm hkm, ← S.G.comp_assoc, S.retract_embed, S.G.id_comp]
  exact ((S.cellPushout i j k hij hik).desc_uniq _ _ (S.cellPushout i j k hij hik).comm _
    e1 e2).trans ((S.cellPushout i j k hij hik).desc_uniq _ _ (S.cellPushout i j k hij hik).comm _
    (S.G.comp_id _) (S.G.comp_id _)).symm

theorem pasting_bij {n : Nat} (S : GlobularCellSystem.{u} n) (F : Presheaf S.Upsilon)
    (i j k m : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1) (him : i.1 < m.1)
    (hjm : j.1 ≤ m.1) (hkm : k.1 ≤ m.1)
    (hbij : IsBijective (fun g : PShNat (pastingMap S i m m him him).cod F =>
      pshNatComp (pastingMap S i m m him him).hom g)) :
    IsBijective (fun g : PShNat (pastingMap S i j k hij hik).cod F =>
      pshNatComp (pastingMap S i j k hij hik).hom g) := by
  have hx : ∀ a z, (S.nu.map (S.embed j m hjm)).app a ((S.nu.map (S.tgtIncl i j hij)).app a z) =
      (S.nu.map (S.tgtIncl i m him)).app a z := by
    intro a z
    rw [← S.nu.map_comp, S.embed_tgt i j m hij hjm]
  have hy : ∀ a z, (S.nu.map (S.embed k m hkm)).app a ((S.nu.map (S.srcIncl i k hik)).app a z) =
      (S.nu.map (S.srcIncl i m him)).app a z := by
    intro a z
    rw [← S.nu.map_comp, S.embed_src i k m hik hkm]
  have hx' : ∀ a z,
      (S.nu.map (S.retract j m hjm)).app a ((S.nu.map (S.tgtIncl i m him)).app a z) =
      (S.nu.map (S.tgtIncl i j hij)).app a z := by
    intro a z
    rw [← S.nu.map_comp, S.retract_tgt i j m hij hjm]
  have hy' : ∀ a z,
      (S.nu.map (S.retract k m hkm)).app a ((S.nu.map (S.srcIncl i m him)).app a z) =
      (S.nu.map (S.srcIncl i k hik)).app a z := by
    intro a z
    rw [← S.nu.map_comp, S.retract_src i k m hik hkm]
  have ex : ∀ a x,
      (S.nu.map (S.retract j m hjm)).app a ((S.nu.map (S.embed j m hjm)).app a x) = x := by
    intro a x
    rw [← S.nu.map_comp, S.retract_embed, S.nu.map_id]
  have ey : ∀ a y,
      (S.nu.map (S.retract k m hkm)).app a ((S.nu.map (S.embed k m hkm)).app a y) = y := by
    intro a y
    rw [← S.nu.map_comp, S.retract_embed, S.nu.map_id]
  have hB : ∀ a x, (S.nu.map (downMap S i j k m hij hik him hjm hkm)).app a
      ((S.nu.map (upMap S i j k m hij hik him hjm hkm)).app a x) = x := by
    intro a x
    rw [← S.nu.map_comp, up_down S i j k m hij hik him hjm hkm, S.nu.map_id]
  have h1 := comparison_square S.nu (S.cellPushout i j k hij hik) (S.cellPushout i m m him him)
    (S.embed j m hjm) (S.embed k m hkm) hx hy (upMap S i j k m hij hik him hjm hkm)
    (up_inl S i j k m hij hik him hjm hkm) (up_inr S i j k m hij hik him hjm hkm)
  have h2 := comparison_square S.nu (S.cellPushout i m m him him) (S.cellPushout i j k hij hik)
    (S.retract j m hjm) (S.retract k m hkm) hx' hy' (downMap S i j k m hij hik him hjm hkm)
    (down_inl S i j k m hij hik him hjm hkm) (down_inr S i j k m hij hik him hjm hkm)
  exact bij_of_retract (pastingMap S i j k hij hik).hom (pastingMap S i m m him him).hom
    (pushoutMap (S.nu.map (S.embed j m hjm)) (S.nu.map (S.embed k m hkm)) hx hy)
    (pushoutMap (S.nu.map (S.retract j m hjm)) (S.nu.map (S.retract k m hkm)) hx' hy')
    (S.nu.map (upMap S i j k m hij hik him hjm hkm))
    (S.nu.map (downMap S i j k m hij hik him hjm hkm))
    (pushoutMap_retr _ _ _ _ hx hy hx' hy' ex ey) hB h1 h2 hbij

theorem part1 : ∀ (n : Nat) (S : GlobularCellSystem.{u} n) (S00 : PShMor S.Upsilon → Prop),
    (∀ f, EqualDimPasting S f → S00 f) →
    ∀ (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1),
      IsLocalEquiv S00 (pastingMap S i j k hij hik).hom := by
  intro n S S00 hS i j k hij hik F hF
  have hjm : j.1 ≤ n := Nat.le_of_lt_succ j.isLt
  have hkm : k.1 ≤ n := Nat.le_of_lt_succ k.isLt
  have him : i.1 < n := Nat.lt_of_lt_of_le hij hjm
  exact pasting_bij S F i j k (Fin.last n) hij hik him hjm hkm
    (hF (pastingMap S i (Fin.last n) (Fin.last n) him him)
      (hS (pastingMap S i (Fin.last n) (Fin.last n) him him) ⟨i, Fin.last n, him, rfl⟩))

theorem part2 : ∀ (n : Nat) (S : GlobularCellSystem.{u} n) (A : PShMor S.Upsilon → Prop)
    (F : Presheaf S.Upsilon),
    IsLocal (fun f => A f ∨ EqualDimPasting S f) F ↔
    IsLocal (fun f => A f ∨ GeneralPasting S f) F := by
  intro n S A F
  constructor
  · intro hF mm hm
    rcases hm with hA | ⟨i, j, k, hij, hik, rfl⟩
    · exact hF mm (Or.inl hA)
    · have hjm : j.1 ≤ n := Nat.le_of_lt_succ j.isLt
      have hkm : k.1 ≤ n := Nat.le_of_lt_succ k.isLt
      have him : i.1 < n := Nat.lt_of_lt_of_le hij hjm
      exact pasting_bij S F i j k (Fin.last n) hij hik him hjm hkm
        (hF (pastingMap S i (Fin.last n) (Fin.last n) him him)
          (Or.inr ⟨i, Fin.last n, him, rfl⟩))
  · intro hF mm hm
    rcases hm with hA | ⟨i, m, him, rfl⟩
    · exact hF mm (Or.inl hA)
    · exact hF (pastingMap S i m m him him) (Or.inr ⟨i, m, m, him, him, rfl⟩)

-- A concrete cell system in locally posetal 2-categories

def Disc (α : Type) : PosetCat where
  Obj := α
  Hom x y := PLift (x = y)
  id1 _ := PLift.up rfl
  comp1 f g := PLift.up (Eq.trans (PLift.down f) (PLift.down g))
  id1_comp1 f := by cases f; rfl
  comp1_id1 f := by cases f; rfl
  comp1_assoc f g h := by cases f; cases g; cases h; rfl
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm {x y f g} _ _ := by cases f; cases g; rfl
  comp1_mono _ _ := trivial

def discMap {α : Type} {W : PosetCat} (o : α → W.Obj) {x y : α} (h : x = y) :
    W.Hom (o x) (o y) :=
  match y, h with
  | _, rfl => W.id1 (o x)

def discFun {α : Type} {W : PosetCat} (o : α → W.Obj) : PosetFunctor (Disc α) W where
  obj := o
  map1 f := discMap o (PLift.down f)
  map1_id _ := rfl
  map1_comp {x y z} f g := by
    cases f with
    | up h1 =>
      cases g with
      | up h2 =>
        cases h2
        cases h1
        exact (W.id1_comp1 _).symm
  map2 {x y f g} _ := by
    cases f with
    | up h1 =>
      cases g with
      | up h2 =>
        cases h1
        exact W.le2_refl _

theorem disc_ext {α : Type} {W : PosetCat} (F G : PosetFunctor (Disc α) W)
    (h : ∀ x, F.obj x = G.obj x) : F = G := by
  obtain ⟨Fo, Fm, Fid, Fcomp, F2⟩ := F
  obtain ⟨Go, Gm, Gid, Gcomp, G2⟩ := G
  have ho : Fo = Go := funext h
  subst ho
  have hm : @Fm = @Gm := by
    funext x y f
    cases f with
    | up e =>
      cases e
      exact (Fid x).trans (Gid x).symm
  subst hm
  rfl

inductive Pt3 : Type
  | a : Pt3
  | b : Pt3
  | c : Pt3

def inlObj : Bool → Pt3
  | false => Pt3.a
  | true => Pt3.b

def inrObj : Bool → Pt3
  | false => Pt3.b
  | true => Pt3.c

def isA : Pt3 → Bool
  | Pt3.a => true
  | Pt3.b => false
  | Pt3.c => false

def isC : Pt3 → Bool
  | Pt3.a => false
  | Pt3.b => false
  | Pt3.c => true

theorem isC_inl (x : Bool) : isC (inlObj x) = false := by
  cases x
  · rfl
  · rfl

theorem isA_inr (x : Bool) : isA (inrObj x) = false := by
  cases x
  · rfl
  · rfl

def srcF : PosetFunctor (Disc Bool) (Disc Bool) := discFun (W := Disc Bool) (fun _ => false)

def tgtF : PosetFunctor (Disc Bool) (Disc Bool) := discFun (W := Disc Bool) (fun _ => true)

def pDescObj {W : PosetCat} (p q : PosetFunctor (Disc Bool) W) : Pt3 → W.Obj
  | Pt3.a => p.obj false
  | Pt3.b => p.obj true
  | Pt3.c => q.obj true

def thePushout : @PushoutIn posetCatCat (Disc Bool) (Disc Bool) (Disc Bool) tgtF srcF where
  apex := Disc Pt3
  inl := discFun (W := Disc Pt3) inlObj
  inr := discFun (W := Disc Pt3) inrObj
  comm := disc_ext _ _ (fun _ => rfl)
  desc p q _ := discFun (pDescObj p q)
  desc_inl p q _ := disc_ext _ _ (fun x => by cases x <;> rfl)
  desc_inr p q h := disc_ext _ _ (fun x => by
    cases x
    · have hh := congrArg (fun F : PosetFunctor (Disc Bool) _ => F.obj false) h
      exact hh
    · rfl)
  desc_uniq p q _ k hp hq := disc_ext _ _ (fun t => by
    cases t
    · have hh := congrArg (fun F : PosetFunctor (Disc Bool) _ => F.obj false) hp
      exact hh
    · have hh := congrArg (fun F : PosetFunctor (Disc Bool) _ => F.obj true) hp
      exact hh
    · have hh := congrArg (fun F : PosetFunctor (Disc Bool) _ => F.obj true) hq
      exact hh)

def unitCat : Cat.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc _ _ _ := rfl

def pairPsh (A : PosetCat) : Presheaf unitCat where
  obj _ := A.Obj × A.Obj
  map _ x := x
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

def pairMap {A B : PosetCat} (F : PosetFunctor A B) : PShNat (pairPsh A) (pairPsh B) where
  app _ x := (F.obj (Prod.fst x), F.obj (Prod.snd x))
  natural _ _ := rfl

def objPairs : NerveFunctor posetCatCat unitCat where
  obj A := pairPsh A
  map F := pairMap F
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

def theSystem : GlobularCellSystem.{1} 2 where
  G := posetCatCat
  Upsilon := unitCat
  nu := objPairs
  cell _ := Disc Bool
  srcIncl _ _ _ := srcF
  tgtIncl _ _ _ := tgtF
  embed _ _ _ := posetCatCat.id (Disc Bool)
  retract _ _ _ := posetCatCat.id (Disc Bool)
  retract_embed _ _ _ := rfl
  embed_src _ _ _ _ _ := rfl
  embed_tgt _ _ _ _ _ := rfl
  retract_src _ _ _ _ _ := rfl
  retract_tgt _ _ _ _ _ := rfl
  cellPushout _ _ _ _ _ := thePushout

theorem not_surj (i j k : Fin (2 + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1) :
    ¬ IsSurjAt (pastingMap theSystem i j k hij hik).hom () := by
  intro h
  obtain ⟨w, hw⟩ := h (Pt3.a, Pt3.c)
  revert hw
  induction w using Quot.ind with
  | _ s =>
    cases s with
    | inl x =>
      intro hw
      have h3 := congrArg (fun p => isC (Prod.snd p)) hw
      have h4 : isC (inlObj (Prod.snd x)) = true := h3
      rw [isC_inl] at h4
      cases h4
    | inr y =>
      intro hw
      have h3 := congrArg (fun p => isA (Prod.fst p)) hw
      have h4 : isA (inrObj (Prod.fst y)) = true := h3
      rw [isA_inr] at h4
      cases h4

end Sol

theorem OMA.solution : type_of% @OMA.S_mo_507760.main := by
  refine ⟨Sol.part1, Sol.part2, ?_⟩
  refine ⟨Sol.theSystem, (), rfl, Sol.not_surj _ _ _ _ _, ?_⟩
  intro S00 hS
  exact Sol.part1 2 Sol.theSystem S00 hS _ _ _ _ _
