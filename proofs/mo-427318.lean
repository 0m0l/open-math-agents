import OMAStatements.S_mo_427318
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_427318

namespace OMA.S427Aux

theorem castHom_heq {D : SmallCat} {a a' b b' : D.Obj} (ha : a = a') (hb : b = b')
    (m : D.Hom a b) : HEq (castHom ha hb m) m := by
  subst ha; subst hb; rfl

theorem comp_heq {D : SmallCat} {a a' b b' c c' : D.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') {g : D.Hom b c} {g' : D.Hom b' c'} {f : D.Hom a b} {f' : D.Hom a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (D.comp g f) (D.comp g' f') := by
  subst ha; subst hb; subst hc; cases hg; cases hf; rfl

theorem id_heq {D : SmallCat} {a a' : D.Obj} (ha : a = a') : HEq (D.id a) (D.id a') := by
  subst ha; rfl

theorem mapHom_heq {C : SmallCat} (F : CatFunctor C) {X Y : C.Obj} {f f' : C.Hom X Y}
    (hf : f = f') {a a' b b' : (F.obj X).Obj} (ha : a = a') (hb : b = b')
    {m : (F.obj X).Hom a b} {m' : (F.obj X).Hom a' b'} (hm : HEq m m') :
    HEq (F.mapHom f m) (F.mapHom f' m') := by
  subst hf; subst ha; subst hb; cases hm; rfl

theorem mapHom_id_heq {C : SmallCat} (F : CatFunctor C) {X : C.Obj} {a b : (F.obj X).Obj}
    (m : (F.obj X).Hom a b) : HEq (F.mapHom (C.id X) m) m := by
  have := F.mapHom_id_base m
  exact (castHom_heq _ _ _).symm.trans (heq_of_eq this)

theorem mapHom_comp_heq {C : SmallCat} (F : CatFunctor C) {X Y Z : C.Obj} (g : C.Hom Y Z)
    (f : C.Hom X Y) {a b : (F.obj X).Obj} (m : (F.obj X).Hom a b) :
    HEq (F.mapHom (C.comp g f) m) (F.mapHom g (F.mapHom f m)) := by
  have := F.mapHom_comp_base g f m
  exact (castHom_heq _ _ _).symm.trans (heq_of_eq this)

theorem snd_heq_of_eq {C : SmallCat} (F : CatFunctor C) {p q : (grothCat C F).Obj}
    {φ ψ : (grothCat C F).Hom p q} (h : φ = ψ) : HEq φ.2 ψ.2 := by subst h; rfl

theorem fst_eq_of_eq {C : SmallCat} (F : CatFunctor C) {p q : (grothCat C F).Obj}
    {φ ψ : (grothCat C F).Hom p q} (h : φ = ψ) : φ.1 = ψ.1 := by subst h; rfl

theorem part2 (C : SmallCat) (F : CatFunctor C)
    {p q : (grothCat C F).Obj} (φ : (grothCat C F).Hom p q) :
    IsCocartesian C F φ ↔ IsIso (F.obj q.1) φ.2 := by
  obtain ⟨c, u⟩ := p
  obtain ⟨d, v⟩ := q
  obtain ⟨f, α⟩ := φ
  constructor
  · intro H
    obtain ⟨⟨h0, β⟩, ⟨hh0, hcomp⟩, -⟩ :=
      H ⟨d, F.mapObj f u⟩ ⟨f, (F.obj d).id _⟩ (C.id d) (C.id_comp f)
    dsimp only at hh0
    subst hh0
    have hc2 := snd_heq_of_eq F hcomp
    let β' : (F.obj d).Hom v (F.mapObj f u) := castHom (F.mapObj_id v) rfl β
    have claim1 : (F.obj d).comp β' α = (F.obj d).id _ := by
      refine eq_of_heq (HEq.trans ?_ hc2)
      refine comp_heq (congrArg (fun g => F.mapObj g u) (C.id_comp f).symm)
        (F.mapObj_id v).symm rfl (castHom_heq _ _ _) ?_
      exact ((castHom_heq _ _ _).trans (mapHom_id_heq F α)).symm
    obtain ⟨χ, -, huniq⟩ := H ⟨d, v⟩ ⟨f, α⟩ (C.id d) (C.id_comp f)
    have ha := huniq ((grothCat C F).id ⟨d, v⟩) ⟨rfl, (grothCat C F).id_comp _⟩
    have hb := huniq ⟨C.id d, castHom (F.mapObj_id v).symm rfl ((F.obj d).comp α β')⟩ ⟨rfl, ?_⟩
    · have hh : HEq (castHom (F.mapObj_id v).symm rfl ((F.obj d).id v))
          (castHom (F.mapObj_id v).symm rfl ((F.obj d).comp α β')) :=
        snd_heq_of_eq F (ha.trans hb.symm)
      refine ⟨β', claim1, ?_⟩
      exact eq_of_heq ((castHom_heq _ _ _).symm.trans (hh.symm.trans (castHom_heq _ _ _)))
    · refine Sigma.ext (C.id_comp f) ?_
      show HEq ((F.obj d).comp (castHom (F.mapObj_id v).symm rfl ((F.obj d).comp α β'))
        (castHom (F.mapObj_comp (C.id d) f u).symm rfl (F.mapHom (C.id d) α))) α
      have e1 : HEq ((F.obj d).comp (castHom (F.mapObj_id v).symm rfl ((F.obj d).comp α β'))
          (castHom (F.mapObj_comp (C.id d) f u).symm rfl (F.mapHom (C.id d) α)))
          ((F.obj d).comp ((F.obj d).comp α β') α) :=
        comp_heq (congrArg (fun g => F.mapObj g u) (C.id_comp f)) (F.mapObj_id v) rfl
          (castHom_heq _ _ _) ((castHom_heq _ _ _).trans (mapHom_id_heq F α))
      refine e1.trans (heq_of_eq ?_)
      rw [(F.obj d).comp_assoc, claim1, (F.obj d).comp_id]
  · rintro ⟨α', h1, h2⟩
    rintro ⟨e, w⟩ ⟨ψ0, ψ1⟩ h hc
    dsimp only at hc h
    subst hc
    have E := (F.mapObj_comp h f u).symm
    let A : (F.obj e).Hom (F.mapObj h v) (F.mapObj (C.comp h f) u) :=
      castHom rfl E (F.mapHom h α')
    let B : (F.obj e).Hom (F.mapObj (C.comp h f) u) (F.mapObj h v) :=
      castHom E rfl (F.mapHom h α)
    have inner : (F.obj e).comp A B = (F.obj e).id _ := by
      refine eq_of_heq ?_
      have e1 : HEq ((F.obj e).comp A B) ((F.obj e).comp (F.mapHom h α') (F.mapHom h α)) :=
        comp_heq E.symm rfl E.symm (castHom_heq _ _ _) (castHom_heq _ _ _)
      refine e1.trans ?_
      rw [← F.mapHom_comp, h1, F.mapHom_id]
      exact id_heq E
    have inner2 : (F.obj e).comp B A = (F.obj e).id _ := by
      refine eq_of_heq ?_
      have e1 : HEq ((F.obj e).comp B A) ((F.obj e).comp (F.mapHom h α) (F.mapHom h α')) :=
        comp_heq rfl E.symm rfl (castHom_heq _ _ _) (castHom_heq _ _ _)
      refine e1.trans ?_
      rw [← F.mapHom_comp, h2, F.mapHom_id]
    refine ⟨⟨h, (F.obj e).comp ψ1 A⟩, ⟨rfl, ?_⟩, ?_⟩
    · refine Sigma.ext rfl (heq_of_eq ?_)
      show (F.obj e).comp ((F.obj e).comp ψ1 A) B = ψ1
      rw [(F.obj e).comp_assoc, inner, (F.obj e).comp_id]
    · rintro ⟨h', χ1⟩ ⟨hh', hcomp'⟩
      dsimp only at hh'
      subst hh'
      have hc' : (F.obj e).comp χ1 B = ψ1 := eq_of_heq (snd_heq_of_eq F hcomp')
      refine Sigma.ext rfl (heq_of_eq ?_)
      show χ1 = (F.obj e).comp ψ1 A
      rw [← hc', (F.obj e).comp_assoc, inner2, (F.obj e).comp_id]

theorem isIso_castHom {D : SmallCat} {a a' b b' : D.Obj} (ha : a = a') (hb : b = b')
    {m : D.Hom a b} (h : IsIso D m) : IsIso D (castHom ha hb m) := by
  subst ha; subst hb; exact h

theorem prodC {C : SmallCat} (P : FinProdData C) (X Y : C.Obj) :
    IsBinaryProduct C (P.fst X Y) (P.snd X Y) := by
  intro W f g
  exact ⟨P.pair f g, ⟨P.fst_pair f g, P.snd_pair f g⟩, fun h ⟨e1, e2⟩ => P.pair_uniq h e1 e2⟩

theorem part1 (C : SmallCat) (P : FinProdData C) (F : SetFunctor C) :
    PreservesFinProdSet P F ↔ HasPreservedFinProdSet C F := by
  constructor
  · rintro ⟨⟨⟨t0⟩, hsub⟩, hbij⟩
    refine ⟨⟨⟨P.term, t0⟩, ?_, ?_⟩, ?_⟩
    · rintro ⟨c, u⟩
      exact ⟨⟨P.toTerm c, hsub _ _⟩, trivial, fun g _ => Subtype.ext (P.toTerm_uniq g.1)⟩
    · intro X
      exact ⟨P.toTerm X, trivial, fun g _ => P.toTerm_uniq g⟩
    · rintro ⟨c, u⟩ ⟨d, w⟩
      obtain ⟨z, hz⟩ := (hbij c d).2 (u, w)
      have hz1 : F.map (P.fst c d) z = u := congrArg Prod.fst hz
      have hz2 : F.map (P.snd c d) z = w := congrArg Prod.snd hz
      refine ⟨⟨P.prod c d, z⟩, ⟨P.fst c d, hz1⟩, ⟨P.snd c d, hz2⟩, ?_, prodC P c d⟩
      rintro ⟨e, v⟩ ⟨f0, hf⟩ ⟨g0, hg⟩
      have hv : F.map (P.pair f0 g0) v = z := by
        apply (hbij c d).1
        refine Prod.ext ?_ ?_
        · show F.map (P.fst c d) (F.map (P.pair f0 g0) v) = F.map (P.fst c d) z
          rw [← F.map_comp, P.fst_pair, hz1]; exact hf
        · show F.map (P.snd c d) (F.map (P.pair f0 g0) v) = F.map (P.snd c d) z
          rw [← F.map_comp, P.snd_pair, hz2]; exact hg
      refine ⟨⟨P.pair f0 g0, hv⟩, ⟨Subtype.ext (P.fst_pair f0 g0), Subtype.ext (P.snd_pair f0 g0)⟩, ?_⟩
      rintro ⟨h, hh⟩ ⟨e1, e2⟩
      exact Subtype.ext (P.pair_uniq h (congrArg Subtype.val e1) (congrArg Subtype.val e2))
  · rintro ⟨⟨t, ht, htC⟩, hprod⟩
    have hsub : ∀ a : F.obj P.term, a = F.map (P.toTerm t.1) t.2 := by
      intro a
      obtain ⟨⟨fa, hfa⟩, -, -⟩ := ht ⟨P.term, a⟩
      have hid : C.comp (P.toTerm t.1) fa = C.id P.term :=
        (P.toTerm_uniq _).trans (P.toTerm_uniq _).symm
      calc a = F.map (C.id P.term) a := (F.map_id a).symm
        _ = F.map (P.toTerm t.1) (F.map fa a) := by rw [← hid, F.map_comp]
        _ = F.map (P.toTerm t.1) t.2 := by rw [hfa]
    refine ⟨⟨⟨F.map (P.toTerm t.1) t.2⟩, fun x y => (hsub x).trans (hsub y).symm⟩, ?_⟩
    intro X Y
    constructor
    · intro z1 z2 hz
      have hz1 : F.map (P.fst X Y) z2 = F.map (P.fst X Y) z1 := (congrArg Prod.fst hz).symm
      have hz2 : F.map (P.snd X Y) z2 = F.map (P.snd X Y) z1 := (congrArg Prod.snd hz).symm
      obtain ⟨⟨Z, ζ⟩, ⟨q1, hq1⟩, ⟨q2, hq2⟩, hP, hPC⟩ :=
        hprod ⟨X, F.map (P.fst X Y) z1⟩ ⟨Y, F.map (P.snd X Y) z1⟩
      obtain ⟨⟨m1, hm1⟩, ⟨e11, e12⟩, -⟩ :=
        hP (W := ⟨P.prod X Y, z1⟩) ⟨P.fst X Y, rfl⟩ ⟨P.snd X Y, rfl⟩
      obtain ⟨⟨m2, hm2⟩, ⟨e21, e22⟩, -⟩ :=
        hP (W := ⟨P.prod X Y, z2⟩) ⟨P.fst X Y, hz1⟩ ⟨P.snd X Y, hz2⟩
      have b11 : C.comp q1 m1 = P.fst X Y := congrArg Subtype.val e11
      have b12 : C.comp q2 m1 = P.snd X Y := congrArg Subtype.val e12
      have b21 : C.comp q1 m2 = P.fst X Y := congrArg Subtype.val e21
      have b22 : C.comp q2 m2 = P.snd X Y := congrArg Subtype.val e22
      have hm : m1 = m2 := (hPC (P.fst X Y) (P.snd X Y)).unique ⟨b11, b12⟩ ⟨b21, b22⟩
      have hk : ∀ m : C.Hom (P.prod X Y) Z, C.comp q1 m = P.fst X Y →
          C.comp q2 m = P.snd X Y → C.comp (P.pair q1 q2) m = C.id _ := by
        intro m h1 h2
        refine (P.pair_uniq _ ?_ ?_).trans (P.pair_uniq (C.id _) (C.comp_id _) (C.comp_id _)).symm
        · rw [← C.comp_assoc, P.fst_pair, h1]
        · rw [← C.comp_assoc, P.snd_pair, h2]
      have hz : ∀ (z : F.obj (P.prod X Y)) (m : C.Hom (P.prod X Y) Z), F.map m z = ζ →
          C.comp q1 m = P.fst X Y → C.comp q2 m = P.snd X Y → z = F.map (P.pair q1 q2) ζ := by
        intro z m hmz h1 h2
        rw [← hmz, ← F.map_comp, hk m h1 h2, F.map_id]
      rw [hz z1 m1 hm1 b11 b12, hz z2 m2 hm2 b21 b22]
    · rintro ⟨u, w⟩
      obtain ⟨⟨Z, ζ⟩, ⟨q1, hq1⟩, ⟨q2, hq2⟩, -, -⟩ := hprod ⟨X, u⟩ ⟨Y, w⟩
      refine ⟨F.map (P.pair q1 q2) ζ, Prod.ext ?_ ?_⟩
      · show F.map (P.fst X Y) (F.map (P.pair q1 q2) ζ) = u
        rw [← F.map_comp, P.fst_pair]; exact hq1
      · show F.map (P.snd X Y) (F.map (P.pair q1 q2) ζ) = w
        rw [← F.map_comp, P.snd_pair]; exact hq2

theorem part3 (C : SmallCat) (P : FinProdData C) (F : CatFunctor C) :
    PreservesFinProdCat P F ↔ CocartesianFinProdCond P F := by
  constructor
  · rintro ⟨⟨hne, hcontr⟩, hprod⟩
    refine ⟨⟨hne, ?_⟩, ?_, ?_⟩
    · rintro x ⟨c, u⟩
      obtain ⟨γ, -, -⟩ := hcontr (F.mapObj (P.toTerm c) u) x
      refine ⟨⟨P.toTerm c, γ⟩, trivial, ?_⟩
      rintro ⟨g, δ⟩ -
      have hg := P.toTerm_uniq g
      subst hg
      exact Sigma.ext rfl (heq_of_eq ((hcontr _ _).unique trivial trivial))
    · intro X Y x y
      obtain ⟨z, α1, α2, i1, i2⟩ := (hprod X Y).1 x y
      exact ⟨z, ⟨P.fst X Y, α1⟩, ⟨P.snd X Y, α2⟩, rfl, rfl, (part2 C F _).2 i1,
        (part2 C F _).2 i2⟩
    · intro X Y z q1 q2
      rintro ⟨w, u⟩ ⟨f0, α⟩ ⟨g0, β⟩
      have eq1 : F.mapObj f0 u = F.mapObj (P.fst X Y) (F.mapObj (P.pair f0 g0) u) := by
        rw [← F.mapObj_comp, P.fst_pair]
      have eq2 : F.mapObj g0 u = F.mapObj (P.snd X Y) (F.mapObj (P.pair f0 g0) u) := by
        rw [← F.mapObj_comp, P.snd_pair]
      obtain ⟨γ, ⟨hγ1, hγ2⟩, γuniq⟩ := (hprod X Y).2 (F.mapObj (P.pair f0 g0) u) z
        (castHom eq1 rfl α) (castHom eq2 rfl β)
      refine ⟨⟨P.pair f0 g0, γ⟩, ⟨?_, ?_⟩, ?_⟩
      · refine Sigma.ext (P.fst_pair f0 g0) ?_
        show HEq ((F.obj X).comp ((F.obj X).id _) (castHom _ rfl (F.mapHom (P.fst X Y) γ))) α
        rw [(F.obj X).id_comp]
        exact (castHom_heq _ _ _).trans ((heq_of_eq hγ1).trans (castHom_heq _ _ _))
      · refine Sigma.ext (P.snd_pair f0 g0) ?_
        show HEq ((F.obj Y).comp ((F.obj Y).id _) (castHom _ rfl (F.mapHom (P.snd X Y) γ))) β
        rw [(F.obj Y).id_comp]
        exact (castHom_heq _ _ _).trans ((heq_of_eq hγ2).trans (castHom_heq _ _ _))
      · rintro ⟨h', γ'⟩ ⟨e1, e2⟩
        have hb : h' = P.pair f0 g0 := P.pair_uniq h' (fst_eq_of_eq F e1) (fst_eq_of_eq F e2)
        subst hb
        have s1 : HEq ((F.obj X).comp ((F.obj X).id _)
            (castHom (F.mapObj_comp (P.fst X Y) (P.pair f0 g0) u).symm rfl
              (F.mapHom (P.fst X Y) γ'))) α := snd_heq_of_eq F e1
        have s2 : HEq ((F.obj Y).comp ((F.obj Y).id _)
            (castHom (F.mapObj_comp (P.snd X Y) (P.pair f0 g0) u).symm rfl
              (F.mapHom (P.snd X Y) γ'))) β := snd_heq_of_eq F e2
        rw [(F.obj X).id_comp] at s1
        rw [(F.obj Y).id_comp] at s2
        refine Sigma.ext rfl (heq_of_eq (γuniq γ' ⟨?_, ?_⟩))
        · exact eq_of_heq ((castHom_heq _ _ _).symm.trans (s1.trans (castHom_heq _ _ _).symm))
        · exact eq_of_heq ((castHom_heq _ _ _).symm.trans (s2.trans (castHom_heq _ _ _).symm))
  · rintro ⟨⟨hne, hterm⟩, hb, hc⟩
    refine ⟨⟨hne, fun a b => ?_⟩, fun X Y => ⟨?_, ?_⟩⟩
    · obtain ⟨⟨g, δ⟩, -, huniq⟩ := hterm b ⟨P.term, a⟩
      have hg : g = C.id P.term := (P.toTerm_uniq g).trans (P.toTerm_uniq _).symm
      subst hg
      refine ⟨castHom (F.mapObj_id a) rfl δ, trivial, fun γ _ => ?_⟩
      have := huniq ⟨C.id P.term, castHom (F.mapObj_id a).symm rfl γ⟩ trivial
      have h2 : HEq (castHom (F.mapObj_id a).symm rfl γ) δ := snd_heq_of_eq F this
      exact eq_of_heq ((castHom_heq (F.mapObj_id a).symm rfl γ).symm.trans
        (h2.trans (castHom_heq (F.mapObj_id a) rfl δ).symm))
    · intro x y
      obtain ⟨z, q1, q2, hq1, hq2, c1, c2⟩ := hb X Y x y
      refine ⟨z, castHom (congrArg (fun g => F.mapObj g z) hq1) rfl q1.2,
        castHom (congrArg (fun g => F.mapObj g z) hq2) rfl q2.2, ?_, ?_⟩
      · exact isIso_castHom _ _ ((part2 C F q1).1 c1)
      · exact isIso_castHom _ _ ((part2 C F q2).1 c2)
    · intro z1 z2 β1 β2
      have hcz : IsBinaryProduct (grothCat C F)
          (⟨P.fst X Y, (F.obj X).id _⟩ :
            (grothCat C F).Hom ⟨P.prod X Y, z2⟩ ⟨X, F.mapObj (P.fst X Y) z2⟩)
          (⟨P.snd X Y, (F.obj Y).id _⟩ :
            (grothCat C F).Hom ⟨P.prod X Y, z2⟩ ⟨Y, F.mapObj (P.snd X Y) z2⟩) := hc X Y z2
      obtain ⟨⟨h0, γ⟩, ⟨e1, e2⟩, huniq⟩ :=
        hcz (W := ⟨P.prod X Y, z1⟩) ⟨P.fst X Y, β1⟩ ⟨P.snd X Y, β2⟩
      have hid : h0 = C.id _ := (P.pair_uniq h0 (fst_eq_of_eq F e1) (fst_eq_of_eq F e2)).trans
        (P.pair_uniq (C.id _) (C.comp_id _) (C.comp_id _)).symm
      subst hid
      have s1 : HEq ((F.obj X).comp ((F.obj X).id _)
          (castHom (F.mapObj_comp (P.fst X Y) (C.id _) z1).symm rfl
            (F.mapHom (P.fst X Y) γ))) β1 := snd_heq_of_eq F e1
      have s2 : HEq ((F.obj Y).comp ((F.obj Y).id _)
          (castHom (F.mapObj_comp (P.snd X Y) (C.id _) z1).symm rfl
            (F.mapHom (P.snd X Y) γ))) β2 := snd_heq_of_eq F e2
      rw [(F.obj X).id_comp] at s1
      rw [(F.obj Y).id_comp] at s2
      refine ⟨castHom (F.mapObj_id z1) rfl γ, ⟨?_, ?_⟩, ?_⟩
      · exact eq_of_heq ((mapHom_heq F rfl (F.mapObj_id z1).symm rfl (castHom_heq _ _ _)).trans
          ((castHom_heq _ _ _).symm.trans s1))
      · exact eq_of_heq ((mapHom_heq F rfl (F.mapObj_id z1).symm rfl (castHom_heq _ _ _)).trans
          ((castHom_heq _ _ _).symm.trans s2))
      · rintro δ ⟨d1, d2⟩
        have := huniq ⟨C.id _, castHom (F.mapObj_id z1).symm rfl δ⟩ ⟨?_, ?_⟩
        · have h2 : HEq (castHom (F.mapObj_id z1).symm rfl δ) γ := snd_heq_of_eq F this
          exact eq_of_heq ((castHom_heq (F.mapObj_id z1).symm rfl δ).symm.trans
            (h2.trans (castHom_heq (F.mapObj_id z1) rfl γ).symm))
        · refine Sigma.ext (C.comp_id _) ?_
          show HEq ((F.obj X).comp ((F.obj X).id _) (castHom _ rfl
            (F.mapHom (P.fst X Y) (castHom (F.mapObj_id z1).symm rfl δ)))) β1
          rw [(F.obj X).id_comp]
          exact (castHom_heq _ _ _).trans ((mapHom_heq F rfl (F.mapObj_id z1) rfl
            (castHom_heq _ _ _)).trans (heq_of_eq d1))
        · refine Sigma.ext (C.comp_id _) ?_
          show HEq ((F.obj Y).comp ((F.obj Y).id _) (castHom _ rfl
            (F.mapHom (P.snd X Y) (castHom (F.mapObj_id z1).symm rfl δ)))) β2
          rw [(F.obj Y).id_comp]
          exact (castHom_heq _ _ _).trans ((mapHom_heq F rfl (F.mapObj_id z1) rfl
            (castHom_heq _ _ _)).trans (heq_of_eq d2))

end OMA.S427Aux

namespace OMA.S427Aux

theorem cover (X Y : ℕ) (k : Fin (X + Y)) :
    (∃ i, (lawvereSetProd.fst X Y : Fin X → Fin (X + Y)) i = k) ∨
      (∃ j, (lawvereSetProd.snd X Y : Fin Y → Fin (X + Y)) j = k) := by
  by_cases h : k.val < X
  · exact Or.inl ⟨⟨k.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨k.val - X, by omega⟩, Fin.ext ?_⟩
    show X + (k.val - X) = k.val
    omega

def glue {α : Type} (X Y : ℕ) (x : Fin X → α) (y : Fin Y → α) : Fin (X + Y) → α :=
  fun k => if h : k.val < X then x ⟨k.val, h⟩ else y ⟨k.val - X, by omega⟩

theorem glue_fst {α : Type} (X Y : ℕ) (x : Fin X → α) (y : Fin Y → α) :
    (fun i => glue X Y x y ((lawvereSetProd.fst X Y : Fin X → Fin (X + Y)) i)) = x := by
  funext i
  simp [glue, lawvereSetProd, i.isLt]

theorem glue_snd {α : Type} (X Y : ℕ) (x : Fin X → α) (y : Fin Y → α) :
    (fun j => glue X Y x y ((lawvereSetProd.snd X Y : Fin Y → Fin (X + Y)) j)) = y := by
  funext j
  simp [glue, lawvereSetProd]

def F4a : SetFunctor lawvereSetCat where
  obj n := Fin n → Bool
  map f x := fun i => x (f i)
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem pres4a : PreservesFinProdSet lawvereSetProd F4a := by
  refine ⟨⟨⟨fun i => i.elim0⟩, fun x y => funext fun i => i.elim0⟩, fun X Y => ⟨?_, ?_⟩⟩
  · intro z1 z2 hz
    funext k
    rcases cover X Y k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun (congrArg Prod.fst hz) i
    · exact congrFun (congrArg Prod.snd hz) j
  · rintro ⟨u, w⟩
    exact ⟨glue X Y u w, Prod.ext (glue_fst X Y u w) (glue_snd X Y u w)⟩

def F5a : SetFunctor lawvereSetCat where
  obj _ := Bool
  map _ x := x
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem notpres5a : ¬ PreservesFinProdSet lawvereSetProd F5a := by
  rintro ⟨⟨_, h⟩, -⟩
  exact Bool.noConfusion (h true false)

def obj5b : ℕ → Type
  | 0 => Unit
  | _ + 1 => Bool

def map5b : (X Y : ℕ) → (Fin Y → Fin X) → obj5b X → obj5b Y
  | _, 0, _, _ => ()
  | 0, _ + 1, f, _ => (f 0).elim0
  | _ + 1, _ + 1, _, x => x

def F5b : SetFunctor lawvereSetCat where
  obj := obj5b
  map {X Y} f x := map5b X Y f x
  map_id {X} x := by rcases X with _ | X <;> rfl
  map_comp {X Y Z} g f x := by
    rcases Z with _ | Z
    · rfl
    rcases Y with _ | Y
    · exact (g 0).elim0
    rcases X with _ | X
    · exact (f 0).elim0
    rfl

theorem term5b : Nonempty (F5b.obj lawvereSetProd.term) ∧
    ∀ x y : F5b.obj lawvereSetProd.term, x = y :=
  ⟨⟨(() : Unit)⟩, fun x y => by cases x; cases y; rfl⟩

theorem notpres5b : ¬ PreservesFinProdSet lawvereSetProd F5b := by
  rintro ⟨-, hb⟩
  obtain ⟨z, hz⟩ := (hb 1 1).2 ((true : Bool), (false : Bool))
  have h1 : (z : Bool) = true := congrArg Prod.fst hz
  have h2 : (z : Bool) = false := congrArg Prod.snd hz
  rw [h1] at h2
  exact Bool.noConfusion h2

def F5c : CatFunctor unitCat where
  obj _ := arrowCat
  mapObj _ a := a
  mapHom _ _ _ α := α
  mapHom_id _ _ := rfl
  mapHom_comp _ _ _ _ _ _ := rfl
  mapObj_id _ := rfl
  mapObj_comp _ _ _ := rfl
  mapHom_id_base := by intros; rfl
  mapHom_comp_base := by intros; rfl

theorem sub5c {p q : (grothCat unitCat F5c).Obj} (a b : (grothCat unitCat F5c).Hom p q) :
    a = b := by
  obtain ⟨⟨⟩, ⟨_⟩⟩ := a
  obtain ⟨⟨⟩, ⟨_⟩⟩ := b
  rfl

theorem has5c : HasPreservedFinProdCat unitCat F5c := by
  refine ⟨⟨⟨(), true⟩, fun X => ⟨⟨(), ⟨Or.inr rfl⟩⟩, trivial, fun _ _ => sub5c _ _⟩,
    fun X => ⟨(), trivial, fun _ _ => rfl⟩⟩, ?_⟩
  rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
  refine ⟨⟨(), a && b⟩, ⟨(), ⟨by cases a <;> cases b <;> simp [F5c]⟩⟩,
    ⟨(), ⟨by cases a <;> cases b <;> simp [F5c]⟩⟩, ?_, ?_⟩
  · rintro ⟨⟨⟩, c⟩ ⟨⟨⟩, ⟨hf⟩⟩ ⟨⟨⟩, ⟨hg⟩⟩
    refine ⟨⟨(), ⟨?_⟩⟩, ⟨sub5c _ _, sub5c _ _⟩, fun _ _ => sub5c _ _⟩
    change c = false ∨ a = true at hf
    change c = false ∨ b = true at hg
    show c = false ∨ (a && b) = true
    cases a <;> cases b <;> cases c <;> simp_all <;> rfl
  · intro W f g
    exact ⟨(), ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem notpres5c : ¬ PreservesFinProdCat unitCatProd F5c := by
  rintro ⟨⟨-, h⟩, -⟩
  obtain ⟨⟨hh⟩, -, -⟩ := h true false
  change true = false ∨ false = true at hh
  simp at hh

def cat4b (n : ℕ) : SmallCat where
  Obj := Fin n → Bool
  Hom a b := PLift (∀ i, a i = false ∨ b i = true)
  id a := ⟨fun i => by cases a i <;> simp⟩
  comp {a b c} g f := ⟨fun i => by
    have h1 := f.down i
    have h2 := g.down i
    cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp_all⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def F4b : CatFunctor lawvereSetCat where
  obj n := cat4b n
  mapObj f a := fun i => a (f i)
  mapHom f _ _ α := ⟨fun i => α.down (f i)⟩
  mapHom_id _ _ := rfl
  mapHom_comp _ _ _ _ _ _ := rfl
  mapObj_id _ := rfl
  mapObj_comp _ _ _ := rfl
  mapHom_id_base := by intros; rfl
  mapHom_comp_base := by intros; rfl

def homOfEq {n : ℕ} {a b : (cat4b n).Obj} (h : a = b) : (cat4b n).Hom a b :=
  ⟨fun i => by subst h; cases a i <;> simp⟩

theorem sub4b {n : ℕ} {a b : (cat4b n).Obj} (f g : (cat4b n).Hom a b) : f = g := by
  cases f; cases g; rfl

theorem pres4b : PreservesFinProdCat lawvereSetProd F4b := by
  refine ⟨⟨⟨fun i => i.elim0⟩, fun a b => ⟨⟨fun i => i.elim0⟩, trivial, fun _ _ => sub4b _ _⟩⟩,
    fun X Y => ⟨?_, ?_⟩⟩
  · intro x y
    refine ⟨glue X Y x y, homOfEq (glue_fst X Y x y), homOfEq (glue_snd X Y x y), ?_, ?_⟩
    · exact ⟨homOfEq (glue_fst X Y x y).symm, sub4b _ _, sub4b _ _⟩
    · exact ⟨homOfEq (glue_snd X Y x y).symm, sub4b _ _, sub4b _ _⟩
  · intro z1 z2 β1 β2
    refine ⟨⟨fun k => ?_⟩, ⟨sub4b _ _, sub4b _ _⟩, fun _ _ => sub4b _ _⟩
    rcases cover X Y k with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact β1.down i
    · exact β2.down j

end OMA.S427Aux

open OMA.S_mo_427318 OMA.S427Aux in
theorem OMA.solution : type_of% @OMA.S_mo_427318.main := by
  refine ⟨part1, part2, part3, ⟨F4a, fun _ => rfl, pres4a, (part1 _ _ _).1 pres4a⟩,
    ⟨F4b, fun _ => rfl, ?_, pres4b, (part3 _ _ _).1 pres4b⟩,
    ⟨F5a, fun _ => rfl, notpres5a, fun h => notpres5a ((part1 _ _ _).2 h)⟩,
    ⟨F5b, term5b, notpres5b, fun h => notpres5b ((part1 _ _ _).2 h)⟩,
    ⟨F5c, rfl, has5c, notpres5c, fun h => notpres5c ((part3 _ _ _).2 h)⟩⟩
  refine ⟨fun _ => false, fun _ => true, ⟨fun _ => Or.inl rfl⟩, ?_⟩
  rintro ⟨⟨g⟩, -, -⟩
  have := g 0
  simp at this
