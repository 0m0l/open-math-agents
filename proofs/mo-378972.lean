import OMAStatements.S_mo_378972
import Mathlib

-- Credit: @pankajarm

namespace OMA.X97w8E
open OMA.S_mo_378972

section
variable {F : SmallCat} {S : Type} {N : IdLaxSpanFunctor F S}

theorem elHom_heq {p q p' q' : F.Obj × S} (x : ElHom N p q) (y : ElHom N p' q')
    (hp : p = p') (hq : q = q') (hm : HEq x.mor y.mor) (he : HEq x.elem y.elem) : HEq x y := by
  subst hp hq
  cases x with
  | mk m e s t =>
    cases y with
    | mk m' e' s' t' =>
      simp only at hm he
      cases eq_of_heq hm
      cases eq_of_heq he
      rfl

def induced {C : SmallCat} (L : StrictPullbackCone N C) : StrictFunctor C (catOfElements N) where
  obj c := (L.R.obj c, L.pt c)
  map u := ⟨L.R.map u, L.elem u, L.elem_src u, L.elem_tgt u⟩
  map_id a := by
    apply eq_of_heq
    apply elHom_heq _ _ rfl rfl
    · exact heq_of_eq (L.R.map_id a)
    · exact L.elem_id a
  map_comp g f := by
    apply eq_of_heq
    apply elHom_heq _ _ rfl rfl
    · exact heq_of_eq (L.R.map_comp g f)
    · exact L.elem_comp g f

theorem induced_cone {C : SmallCat} (L : StrictPullbackCone N C) :
    ConeEq ((elCone N).whisker (induced L)) L :=
  ⟨⟨rfl, fun _ => HEq.rfl⟩, rfl, fun _ => HEq.rfl⟩

theorem uniq {C : SmallCat} (L : StrictPullbackCone N C) (G : StrictFunctor C (catOfElements N))
    (h : ConeEq ((elCone N).whisker G) L) : StrictFunctorEq G (induced L) := by
  obtain ⟨⟨ho, hm⟩, hp, he⟩ := h
  have hobj : ∀ c, G.obj c = (induced L).obj c := fun c =>
    Prod.ext (congrFun ho c) (congrFun hp c)
  refine ⟨funext hobj, fun {a b} u => ?_⟩
  exact elHom_heq _ _ (hobj a) (hobj b) (hm u) (he u)

theorem sfe_symm {C D : SmallCat} {G1 G2 : StrictFunctor C D} (h : StrictFunctorEq G1 G2) :
    StrictFunctorEq G2 G1 := ⟨h.1.symm, fun u => (h.2 u).symm⟩

theorem sfe_trans {C D : SmallCat} {G1 G2 G3 : StrictFunctor C D} (h : StrictFunctorEq G1 G2)
    (h' : StrictFunctorEq G2 G3) : StrictFunctorEq G1 G3 :=
  ⟨h.1.trans h'.1, fun u => (h.2 u).trans (h'.2 u)⟩

theorem cone_trans {C : SmallCat} {K1 K2 K3 : StrictPullbackCone N C} (h : ConeEq K1 K2)
    (h' : ConeEq K2 K3) : ConeEq K1 K3 :=
  ⟨sfe_trans h.1 h'.1, h.2.1.trans h'.2.1, fun u => (h.2.2 u).trans (h'.2.2 u)⟩

theorem cone_whisker {C D : SmallCat} {K1 K2 : StrictPullbackCone N D} (h : ConeEq K1 K2)
    (T : StrictFunctor C D) : ConeEq (K1.whisker T) (K2.whisker T) :=
  ⟨⟨funext fun c => congrFun h.1.1 (T.obj c), fun u => h.1.2 (T.map u)⟩,
    funext fun c => congrFun h.2.1 (T.obj c), fun u => h.2.2 (T.map u)⟩

theorem cone_whisker_comp {C D E : SmallCat} (K : StrictPullbackCone N E) (H : StrictFunctor D E)
    (T : StrictFunctor C D) :
    ConeEq (K.whisker (StrictFunctor.comp H T)) ((K.whisker H).whisker T) :=
  ⟨⟨rfl, fun _ => HEq.rfl⟩, rfl, fun _ => HEq.rfl⟩

theorem cone_whisker_id {D : SmallCat} (K : StrictPullbackCone N D) :
    ConeEq (K.whisker (StrictFunctor.id D)) K :=
  ⟨⟨rfl, fun _ => HEq.rfl⟩, rfl, fun _ => HEq.rfl⟩

theorem part1 (S : Type) (N : IdLaxSpanFunctor F S) :
    IsStrictPullback N (catOfElements N) (elCone N) :=
  fun _ L => ⟨induced L, induced_cone L, fun G' h => uniq L G' h⟩

theorem part2 {C : SmallCat} (K1 K2 : StrictPullbackCone N C)
    (G1 G2 : StrictFunctor C (catOfElements N))
    (h1 : ConeEq ((elCone N).whisker G1) K1) (h2 : ConeEq ((elCone N).whisker G2) K2)
    (hi : ConeIcon K1 K2) : StrictFunctorEq G1 G2 := by
  have h12 : ConeEq K1 K2 := ⟨⟨hi.obj_eq, hi.mor_eq⟩, hi.pt_eq, hi.elem_eq⟩
  exact sfe_trans (uniq K2 G1 (cone_trans h1 h12)) (sfe_symm (uniq K2 G2 h2))

theorem part3 (FB : SmallCat) (KB : StrictPullbackCone N FB) (hB : IsStrictPullback N FB KB) :
    ∃ iso : CatIso FB (catOfElements N),
      ConeEq ((elCone N).whisker iso.toFun) KB ∧
      ConeEq (KB.whisker iso.invFun) (elCone N) := by
  obtain ⟨H, hH, -⟩ := hB _ (elCone N)
  let T := induced KB
  have hT : ConeEq ((elCone N).whisker T) KB := induced_cone KB
  obtain ⟨G0, -, hG0⟩ := hB FB KB
  have l1 : StrictFunctorEq (StrictFunctor.comp H T) G0 :=
    hG0 _ (cone_trans (cone_whisker_comp KB H T) (cone_trans (cone_whisker hH T) hT))
  have l2 : StrictFunctorEq (StrictFunctor.id FB) G0 := hG0 _ (cone_whisker_id KB)
  have r1 : StrictFunctorEq (StrictFunctor.comp T H) (induced (elCone N)) :=
    uniq _ _ (cone_trans (cone_whisker_comp (elCone N) T H) (cone_trans (cone_whisker hT H) hH))
  have r2 : StrictFunctorEq (StrictFunctor.id (catOfElements N)) (induced (elCone N)) :=
    uniq _ _ (cone_whisker_id (elCone N))
  exact ⟨⟨T, H, sfe_trans l1 (sfe_symm l2), sfe_trans r1 (sfe_symm r2)⟩, hT, hH⟩

end

def unitCat : SmallCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def boolN : IdLaxSpanFunctor unitCat Unit where
  summit _ := Bool
  src _ := ()
  tgt _ := ()
  un _ _ := false
  un_src _ _ := rfl
  un_tgt _ _ := rfl
  mcomp e1 e2 _ := e1 || e2
  mcomp_src _ _ _ := rfl
  mcomp_tgt _ _ _ := rfl
  mcomp_un_left e := heq_of_eq (Bool.false_or e)
  mcomp_un_right e := heq_of_eq (Bool.or_false e)
  mcomp_assoc e1 e2 e3 _ _ := heq_of_eq (Bool.or_assoc e1 e2 e3)

def unitR : StrictFunctor unitCat unitCat where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

theorem part4 : (∃ (F : SmallCat) (S : Type) (N : IdLaxSpanFunctor F S)
        (a0 : F.Obj) (eExtra : N.summit (F.id a0)),
      (∀ x : S, N.un a0 x ≠ eExtra) ∧
      IsStrictPullback N (catOfElements N) (elCone N) ∧
      (∃ (C : SmallCat) (R : StrictFunctor C F) (pt : C.Obj → S)
          (elem : {a b : C.Obj} → (u : C.Hom a b) → N.summit (R.map u)) (c0 : C.Obj),
        (∀ {a b : C.Obj} (u : C.Hom a b), N.src (elem u) = pt a) ∧
        (∀ {a b : C.Obj} (u : C.Hom a b), N.tgt (elem u) = pt b) ∧
        (∀ {a b c : C.Obj} (v : C.Hom b c) (u : C.Hom a b)
            (h : N.tgt (elem u) = N.src (elem v)),
          HEq (elem (C.comp v u)) (N.mcomp (elem u) (elem v) h)) ∧
        (¬ HEq (elem (C.id c0)) (N.un (R.obj c0) (pt c0))) ∧
        (∀ G : StrictFunctor C (catOfElements N),
          ¬ (G.obj c0 = (R.obj c0, pt c0) ∧
             HEq (G.map (C.id c0)).elem (elem (C.id c0)))))) := by
  refine ⟨unitCat, Unit, boolN, (), (true : Bool), fun _ h => Bool.noConfusion h,
    part1 Unit boolN, unitCat, unitR, fun _ => (), fun _ => (true : Bool), (), fun _ => rfl,
    fun _ => rfl, fun _ _ _ => HEq.rfl, fun h => Bool.noConfusion (eq_of_heq h), ?_⟩
  rintro G ⟨-, h⟩
  have e := G.map_id ()
  have e2 : (G.map (unitCat.id ())).elem = (false : Bool) := by rw [e]; rfl
  have e3 : (G.map (unitCat.id ())).elem = (true : Bool) := eq_of_heq h
  rw [e2] at e3
  exact Bool.noConfusion e3

end OMA.X97w8E

theorem OMA.solution : type_of% @OMA.S_mo_378972.main :=
  ⟨fun _ S N => OMA.X97w8E.part1 S N,
   fun _ _ _ _ K1 K2 G1 G2 h1 h2 hi => OMA.X97w8E.part2 K1 K2 G1 G2 h1 h2 hi,
   fun _ _ _ FB KB hB => OMA.X97w8E.part3 FB KB hB,
   OMA.X97w8E.part4⟩
