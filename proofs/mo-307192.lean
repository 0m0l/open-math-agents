import OMAStatements.S_mo_307192
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

open OMA.S_mo_307192

namespace NerveProof

variable {C : SmallCat} {G H : SmallGrpd} {n : Nat}

private def point (C : SmallCat) (X : C.Obj) (n : Nat := 0) : CatChain C n where
  obj _ := X
  mor _ _ _ := C.id X
  mor_id _ := rfl
  mor_comp _ _ _ _ _ := C.id_comp _

private lemma chainExt {x y : CatChain C n} (ho : ∀ i, x.obj i = y.obj i)
    (hm : ∀ i j h, HEq (x.mor i j h) (y.mor i j h)) : x = y := by
  cases x
  cases y
  have e := funext ho
  dsimp only at e
  cases e
  congr 1
  funext i j h
  exact eq_of_heq (hm i j h)

private lemma zeroExt {x y : CatChain C 0} (e : x.obj 0 = y.obj 0) : x = y := by
  apply chainExt
  · intro i
    fin_cases i
    exact e
  · intro i j h
    fin_cases i
    fin_cases j
    change HEq (x.mor 0 0 _) (y.mor 0 0 _)
    rw [x.mor_id, y.mor_id]
    exact (show ∀ a b : C.Obj, a = b → HEq (C.id a) (C.id b) from
      fun _ _ h => by cases h; rfl) _ _ e

private def ends {α : Type} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def arr (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) :
    (i j : Fin 2) → i.val ≤ j.val → C.Hom (ends X Y i) (ends X Y j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
  | ⟨0, _⟩, ⟨1, _⟩, _ => f
  | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (Nat.not_succ_le_zero _ h)

private def edge (C : SmallCat) {X Y : C.Obj} (f : C.Hom X Y) : CatChain C 1 where
  obj := ends X Y
  mor := arr C f
  mor_id i := by fin_cases i <;> rfl
  mor_comp i j k h l := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact C.id_comp _ | exact C.comp_id _ | contradiction

private abbrev arrow (x : CatChain C 1) := x.mor 0 1 (Nat.zero_le _)

private lemma asEdge (x : CatChain C 1) : x = edge C (arrow x) := by
  apply chainExt
  · intro i
    fin_cases i <;> rfl
  · intro i j h
    rcases Nat.eq_or_lt_of_le h with e | e
    · obtain rfl := Fin.ext e
      rw [x.mor_id]
      fin_cases i <;> rfl
    · have a : i = 0 := Fin.ext (by change i.val = 0; omega)
      have b : j = 1 := Fin.ext (by change j.val = 1; omega)
      subst i j
      rfl

private lemma edgeEq {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    (a : X = X') (b : Y = Y') (e : HEq f g) : edge C f = edge C g := by
  cases a
  cases b
  rw [eq_of_heq e]

private lemma arrowEq {x y : CatChain C 1} (h : x = y) : HEq (arrow x) (arrow y) := by
  cases h
  rfl

private lemma path {x y : (nerve G).S 0} (u : G.Hom (x.obj 0) (y.obj 0)) :
    HomotRelBdry (nerve G) 0 x y :=
  ⟨edge G.toCat u, zeroExt rfl, zeroExt rfl⟩

private def ray (x : CatChain C n) (i : Fin (n+1)) :=
  edge C (x.mor 0 i (Nat.zero_le _))

private lemma rayExt {x y : CatChain G.toCat n}
    (h : ∀ i, ray x i = ray y i) : x = y := by
  have e : x.obj = y.obj := funext fun i => congrArg (fun z => z.obj 1) (h i)
  cases x with
  | mk a f fi fc =>
    cases y with
    | mk b g gi gc =>
      dsimp only at e
      subst b
      have u (i : Fin (n+1)) : f 0 i (Nat.zero_le _) = g 0 i (Nat.zero_le _) :=
        eq_of_heq (arrowEq (h i))
      congr 1
      funext i j hij
      have t := fc 0 i j (Nat.zero_le _) hij
      rw [u, u, ← gc 0 i j (Nat.zero_le _) hij] at t
      have cancel {A B D : G.Obj} (v w : G.Hom B D) (s : G.Hom A B)
          (q : G.comp v s = G.comp w s) : v = w := by
        have r := congrArg (fun k => G.comp k (G.inv s)) q
        simpa only [G.comp_assoc, G.comp_inv, G.comp_id] using r
      exact cancel _ _ _ t

private lemma skip (i : Fin (n+3)) :
    ∃ (k : Fin (n+3)) (j : Fin (n+2)), coface k 0 = 0 ∧ coface k j = i := by
  by_cases h : i.val < n+2
  · refine ⟨⟨n+2, by omega⟩, ⟨i.val, h⟩, rfl, ?_⟩
    unfold coface
    exact (dif_pos h).trans rfl
  · refine ⟨⟨1, by omega⟩, ⟨n+1, by omega⟩, rfl, ?_⟩
    apply Fin.ext
    unfold coface
    rw [dif_neg (show ¬ n+1 < 1 by omega)]
    change n+2 = i.val
    omega

private lemma faceRay (x : CatChain G.toCat (n+1)) (k : Fin (n+2)) (j : Fin (n+1))
    (i : Fin (n+2)) (a : coface k 0 = 0) (b : coface k j = i) :
    ray ((nerve G).face k x) j = ray x i := by
  have aux (s t : Fin (n+2)) (h : s.val ≤ t.val) (hs : s = 0) (ht : t = i) :
      edge G.toCat (x.mor s t h) = ray x i := by
    subst s t
    rfl
  exact aux _ _ _ a b

private lemma triangle {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D)
    (e : B = D) (u : HEq g (C.id B)) : edge C (C.comp g f) = edge C f := by
  subst D
  rw [eq_of_heq u, C.id_comp]

private lemma minimal (G : SmallGrpd) : IsMinimalKan (nerve G) ↔ IsSkeletal G := by
  constructor
  · intro hm X Y f
    have e := hm 0 (point G.toCat X) (point G.toCat Y) (path (G := G) f)
    exact congrArg (fun z => z.obj 0) e
  intro hs n x y h
  match n with
  | 0 =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact zeroExt (hs _ _ (arrow e))
  | 1 =>
    obtain ⟨_, t, rfl, rfl, ht⟩ := h
    have q := ht 0
    have a : t.obj 1 = t.obj 2 := congrArg (fun z => z.obj 0) q
    have b : HEq (t.mor 1 2 (by decide)) (G.toCat.id (t.obj 2)) :=
      (arrowEq q).trans (heq_of_eq (t.mor_id 2))
    have c : HEq (G.toCat.id (t.obj 2)) (G.toCat.id (t.obj 1)) :=
      (show ∀ u v : G.Obj, u = v → HEq (G.toCat.id v) (G.toCat.id u) from
        fun _ _ e => by cases e; rfl) _ _ a
    refine (asEdge _).trans (Eq.trans ?_ (asEdge _).symm)
    change edge G.toCat (t.mor 0 2 _) = edge G.toCat (t.mor 0 1 _)
    rw [← t.mor_comp 0 1 2 (by decide) (by decide)]
    exact triangle _ _ a (b.trans c)
  | m+2 =>
    apply rayExt (G := G)
    intro i
    obtain ⟨k,j,a,b⟩ := skip i
    erw [← faceRay (G := G) x k j i a b, ← faceRay (G := G) y k j i a b, h.1 k]

private lemma mapRay (f : SSetMap (nerve G) (nerve H)) (x : CatChain G.toCat n)
    (i : Fin (n+1)) : f.map 1 (ray x i) = ray (f.map n x) i := by
  induction n with
  | zero =>
    have u {K : SmallGrpd} (z : CatChain K.toCat 0) :
        ray z i = (nerve K).degen 0 z := by
      fin_cases i
      exact (asEdge ((nerve K).degen 0 z)).symm
    erw [u (K := G), u (K := H), f.map_degen]
  | succ m ih =>
    cases m with
    | zero =>
      fin_cases i
      · have a : coface (n := 0) 1 0 = 0 := rfl
        change f.map 1 (ray x 0) = ray (f.map 1 x) 0
        erw [← faceRay (G := G) x 1 0 0 a a, ← faceRay (G := H) (f.map 1 x) 1 0 0 a a,
          ih, f.map_face]
      · exact (congrArg (f.map 1) (asEdge x).symm).trans (asEdge _)
    | succ m =>
      obtain ⟨k,j,a,b⟩ := skip i
      erw [← faceRay (G := G) x k j i a b, ← faceRay (G := H) (f.map _ x) k j i a b,
        ih, f.map_face]

private def fan (G : SmallGrpd) (X : G.Obj) (u : Fin (n+1) → G.Hom X X) :
    CatChain G.toCat n where
  obj _ := X
  mor i j _ := G.comp (u j) (G.inv (u i))
  mor_id i := G.comp_inv _
  mor_comp i j k _ _ := by
    change G.comp (G.comp (u k) (G.inv (u j))) (G.comp (u j) (G.inv (u i))) = _
    rw [G.comp_assoc, ← G.comp_assoc (G.inv (u j)), G.inv_comp, G.id_comp]

private lemma loopEdge (e : CatChain C 1) (X : C.Obj)
    (a : e.obj 0 = X) (b : e.obj 1 = X) : ∃ v : C.Hom X X, edge C v = e := by
  have aux (A B : C.Obj) (w : C.Hom A B) (p : A = X) (q : B = X) :
      ∃ v : C.Hom X X, edge C v = edge C w := by
    subst A B
    exact ⟨w, rfl⟩
  obtain ⟨v,h⟩ := aux _ _ (arrow e) a b
  exact ⟨v,h.trans (asEdge e).symm⟩

private lemma idEdge (G : SmallGrpd) (X : G.Obj) :
    edge G.toCat (G.id X) = (nerve G).degen 0 (point G.toCat X) :=
  (asEdge ((nerve G).degen 0 (point G.toCat X))).symm

private lemma isoOfBij {X Y : SSet} (f : SSetMap X Y)
    (b : ∀ n, Function.Bijective (f.map n)) : IsSSetIso f := by
  choose g h using fun n => Function.bijective_iff_has_inverse.mp (b n)
  refine ⟨{ map := g
            map_face := ?_
            map_degen := ?_ }, fun n => (h n).1, fun n => (h n).2⟩
  · intro n i x
    apply (b n).1
    rw [(h n).2 _, f.map_face, (h (n+1)).2 _]
  · intro n i x
    apply (b (n+1)).1
    rw [(h (n+1)).2 _, f.map_degen, (h n).2 _]

private lemma rigid (G H : SmallGrpd) (f : SSetMap (nerve G) (nerve H))
    (_ : IsSkeletal G) (hs : IsSkeletal H)
    (sur : ∀ y, ∃ x, f.map 0 x = y)
    (_ : ∀ x y, f.map 0 x = f.map 0 y → x = y)
    (lift : ∀ x e, (nerve H).face 1 e = f.map 0 x → (nerve H).face 0 e = f.map 0 x →
      ∃ d, (nerve G).face 1 d = x ∧ (nerve G).face 0 d = x ∧ f.map 1 d = e)
    (inj : ∀ x y, f.map 1 x = f.map 1 y → x = y) : IsSSetIso f := by
  apply isoOfBij
  intro n
  constructor
  · intro x y he
    apply rayExt (G := G)
    intro i
    apply inj
    erw [mapRay f x i, mapRay f y i, he]
  intro y
  obtain ⟨x,hx⟩ := sur (point H.toCat (y.obj 0))
  let X := x.obj 0
  have pre (i : Fin (n+1)) : ∃ v : G.Hom X X, f.map 1 (edge G.toCat v) = ray y i := by
    obtain ⟨d,a,b,c⟩ := lift x (ray y i)
      (by rw [hx]; exact zeroExt rfl)
      (by rw [hx]; exact zeroExt (hs _ _ (y.mor 0 i (Nat.zero_le _))).symm)
    obtain ⟨v,hv⟩ := loopEdge d X (congrArg (fun z => z.obj 0) a)
      (congrArg (fun z => z.obj 0) b)
    exact ⟨v, (congrArg (f.map 1) hv).trans c⟩
  choose u hu using pre
  have h0 : u 0 = G.id X := by
    have e : edge G.toCat (u 0) = edge G.toCat (G.id X) := by
      apply inj
      have ex : point G.toCat X = x := zeroExt rfl
      erw [hu 0, idEdge G X, ex, f.map_degen, hx, ← idEdge H (y.obj 0)]
      unfold ray
      rw [y.mor_id]
      rfl
    exact eq_of_heq (arrowEq e)
  refine ⟨fan G X u, rayExt (G := H) ?_⟩
  intro i
  have e : ray (fan G X u) i = edge G.toCat (u i) := by
    change edge G.toCat (G.comp (u i) (G.inv (u 0))) = _
    have hi : G.inv (G.id X) = G.id X :=
      (G.comp_id _).symm.trans (G.inv_comp _)
    erw [h0, hi, G.comp_id]
  exact (mapRay f (fan G X u) i).symm.trans ((congrArg (f.map 1) e).trans (hu i))

private def pairDep {P : Fin 2 → Type} (a : P 0) (b : P 1) : (i : Fin 2) → P i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private def square {F D : CatChain C 1} (a : CatIso C (F.obj 0) (D.obj 0))
    (b : CatIso C (F.obj 1) (D.obj 1))
    (h : C.comp b.hom (arrow F) = C.comp (arrow D) a.hom) : ChainIso C 1 F D where
  comp := pairDep (P := fun i => CatIso C (F.obj i) (D.obj i)) a b
  nat i j hij := by
    rcases Nat.eq_or_lt_of_le hij with e | e
    · obtain rfl := Fin.ext e
      rw [F.mor_id, D.mor_id, C.comp_id, C.id_comp]
    · have a0 : i = 0 := Fin.ext (by change i.val = 0; omega)
      have b1 : j = 1 := Fin.ext (by change j.val = 1; omega)
      subst i j
      exact h

private lemma isoExt {p : Nat} {F D : CatChain C p} {a b : ChainIso C p F D}
    (h : ∀ i, a.comp i = b.comp i) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

private abbrev Base (C : SmallCat) := CatChain (ChainGrpd C 0).toCat 1

private lemma baseExt {x y : Base C}
    (a : (x.obj 0).obj 0 = (y.obj 0).obj 0)
    (b : (x.obj 1).obj 0 = (y.obj 1).obj 0)
    (h : HEq ((arrow x).comp 0) ((arrow y).comp 0)) : x = y := by
  have aux {F D F' D' : CatChain C 0} (e : F = F') (d : D = D')
      (u : ChainIso C 0 F D) (v : ChainIso C 0 F' D')
      (q : HEq (u.comp 0) (v.comp 0)) : HEq u v := by
    subst F' D'
    apply heq_of_eq
    apply isoExt
    intro i
    fin_cases i
    exact eq_of_heq q
  have e : x.obj 0 = y.obj 0 := zeroExt a
  have d : x.obj 1 = y.obj 1 := zeroExt b
  exact (asEdge x).trans ((edgeEq e d (aux e d (arrow x) (arrow y) h)).trans (asEdge y).symm)

private lemma moveIso {A B D : C.Obj} (e : A = B) (a : CatIso C A D) :
    ∃ b : CatIso C B D, HEq b a := by
  subst B
  exact ⟨a, HEq.rfl⟩

private lemma lifting (C : SmallCat) : HasPathLifting (matching1 (rezkNerve C)) := by
  intro x z h
  let l : Base C := z.1
  let r : Base C := z.2
  let F : CatChain C 1 := x.obj 0
  have hl : (l.obj 0).obj 0 = F.obj 0 := congrArg (fun u => (u.1.obj 0).obj 0) h
  have hr : (r.obj 0).obj 0 = F.obj 1 := congrArg (fun u => (u.2.obj 0).obj 0) h
  obtain ⟨a,ha⟩ := moveIso hl ((arrow l).comp 0)
  obtain ⟨b,hb⟩ := moveIso hr ((arrow r).comp 0)
  let D := edge C (C.comp (C.comp b.hom (arrow F)) a.inv)
  have q : C.comp b.hom (arrow F) = C.comp (arrow D) a.hom := by
    change _ = C.comp (C.comp (C.comp b.hom (arrow F)) a.inv) a.hom
    rw [C.comp_assoc, a.inv_hom, C.comp_id]
  let e := edge (ChainGrpd C 1).toCat (square (F := F) (D := D) a b q)
  refine ⟨e, zeroExt rfl, Prod.ext ?_ ?_⟩
  · exact baseExt (C := C) hl.symm rfl ha
  · exact baseExt (C := C) hr.symm rfl hb

private lemma degenerate (C : SmallCat) (x : ((rezkNerve C).level 1).S 0)
    (h : ∃ v, C.comp v (arrow (x.obj 0)) = C.id ((x.obj 0).obj 0) ∧
        C.comp (arrow (x.obj 0)) v = C.id ((x.obj 0).obj 1)) :
    ∃ y, HomotRelBdry ((rezkNerve C).level 1) 0
      (((rezkNerve C).hDegen 0).map 0 y) x := by
  obtain ⟨v,hv,hu⟩ := h
  let F : CatChain C 1 := x.obj 0
  let y := point (ChainGrpd C 0).toCat (point C (F.obj 0))
  let a : CatIso C (F.obj 0) (F.obj 1) := ⟨arrow F,v,hv,hu⟩
  refine ⟨y, path (G := ChainGrpd C 1) ?_⟩
  exact square (C := C) (F := point C (F.obj 0) 1) (D := F) ((Core C).id _) a rfl

private lemma obstruction (X Y : SSet) (d₀ d₁ : SSetMap Y X) (s : SSetMap X Y)
    (h₀ : ∀ n x, d₀.map n (s.map n x) = x)
    (h₁ : ∀ n x, d₁.map n (s.map n x) = x)
    (iso : IsSSetIso s)
    (loop : ∃ (x : X.S 0) (e : X.S 1), X.face 1 e = x ∧ X.face 0 e = x ∧ e ≠ X.degen 0 x) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  obtain ⟨g,_,hg⟩ := iso
  obtain ⟨x,e,he,_,hne⟩ := loop
  intro lift
  obtain ⟨u,_,hu⟩ := lift (s.map 0 x) (e, X.degen 0 x)
    (Prod.ext (he.trans (h₁ 0 x).symm) ((X.face1_degen0 x).trans (h₀ 0 x).symm))
  have a : d₁.map 1 u = e := congrArg Prod.fst hu
  have b : d₀.map 1 u = X.degen 0 x := congrArg Prod.snd hu
  apply hne
  rw [← a, ← b, ← hg 1 u, h₁, h₀]

private def groupIso (G : SmallGrpd) {X Y : G.Obj} (f : G.Hom X Y) : CatIso G.toCat X Y :=
  ⟨f, G.inv f, G.inv_comp f, G.comp_inv f⟩

private def contract (G : SmallGrpd) (F : CatChain G.toCat n) :
    ChainIso G.toCat n (point G.toCat (F.obj 0) n) F where
  comp i := groupIso G (F.mor 0 i (Nat.zero_le _))
  nat i j h := by
    change G.toCat.comp (F.mor 0 j _) (G.toCat.id _) = _
    rw [G.toCat.comp_id]
    exact (F.mor_comp 0 i j (Nat.zero_le _) h).symm

private def twist := edge BZ2.toCat (X := ()) (Y := ()) true

private lemma notMinimal : ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) := by
  intro h
  have e := (minimal (ChainGrpd BZ2.toCat 1)).mp h _ _ (contract BZ2 twist)
  have f : false = true := congrArg (fun z : CatChain BZ2.toCat 1 => arrow z) e
  contradiction

private lemma loopBZ : ∃ (x : (nerve BZ2).S 0) (e : (nerve BZ2).S 1),
    (nerve BZ2).face 1 e = x ∧ (nerve BZ2).face 0 e = x ∧
    e ≠ (nerve BZ2).degen 0 x := by
  refine ⟨point BZ2.toCat (), twist, zeroExt rfl, zeroExt rfl, ?_⟩
  intro h
  have f : true = false := congrArg (fun z : CatChain BZ2.toCat 1 => arrow z) h
  contradiction

private lemma homExt {X Y : C.Obj} {a b : CatIso C X Y} (h : a.hom = b.hom) : a = b := by
  have e : a.inv = b.inv := by
    calc
      a.inv = C.comp a.inv (C.comp b.hom b.inv) := by rw [b.hom_inv, C.comp_id]
      _ = b.inv := by rw [← h, ← C.comp_assoc, a.inv_hom, C.id_comp]
  cases a
  cases b
  congr 1

private def constantIso (G : SmallGrpd) (p : Nat) {X Y : G.Obj} (u : G.Hom X Y) :
    ChainIso G.toCat p (point G.toCat X p) (point G.toCat Y p) where
  comp _ := groupIso G u
  nat _ _ _ := (G.comp_id u).trans (G.id_comp u).symm

private lemma retract (G : SmallGrpd) (hs : IsSkeletal G) (p : Nat) :
    IsMinimalKan ((constMinimal G).level p) ∧
    ∃ (i : SSetMap ((constMinimal G).level p) ((rezkNerve G.toCat).level p))
      (r : SSetMap ((rezkNerve G.toCat).level p) ((constMinimal G).level p)),
      (∀ n x, r.map n (i.map n x) = x) ∧
      NerveHomotopic (SSetMap.comp i r) (SSetMap.id ((rezkNerve G.toCat).level p)) := by
  let i : SSetMap (nerve G) (nerve (ChainGrpd G.toCat p)) :=
    nerveMap (fun x => point G.toCat x p) (constantIso G p)
      (fun _ => isoExt fun _ => homExt rfl)
      (fun _ _ => isoExt fun _ => homExt rfl)
  let r : SSetMap (nerve (ChainGrpd G.toCat p)) (nerve G) :=
    nerveMap (fun F => F.obj 0) (fun u => (u.comp 0).hom) (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨(minimal G).mpr hs, i, r, fun _ _ => rfl, ?_⟩
  intro x
  exact path (G := ChainGrpd G.toCat p) (x := (SSetMap.comp i r).map 0 x)
    (y := x) (contract G (x.obj 0))

private lemma discrete (C : SmallCat) (hd : IsDiscreteGrpd (Core C)) :
    (∀ p, IsMinimalKan ((rezkNerve C).level p)) ∧ HasPathLifting (matching1 (rezkNerve C)) := by
  refine ⟨fun p => (minimal (ChainGrpd C p)).mpr ?_, lifting C⟩
  intro F D a
  have e : F.obj = D.obj := funext fun i => hd.1 _ _ (a.comp i)
  cases F with
  | mk x f fi fc =>
    cases D with
    | mk y g gi gc =>
      dsimp only at e
      subst y
      have u (i : Fin (p+1)) : (a.comp i).hom = C.id (x i) :=
        congrArg (fun z : CatIso C (x i) (x i) => z.hom) (hd.2 _ (a.comp i))
      congr 1
      funext i j h
      have t := a.nat i j h
      erw [u, u, C.id_comp, C.comp_id] at t
      exact t

private lemma walking : IsDiscreteGrpd (Core WalkingArrow) := by
  constructor
  · intro X Y f
    cases X <;> cases Y
    · rfl
    · have h : true = false ∨ false = true := f.inv.down
      simp at h
    · have h : true = false ∨ false = true := f.hom.down
      simp at h
    · rfl
  · intro X f
    apply homExt (C := WalkingArrow)
    cases f.hom
    rfl

end NerveProof

open NerveProof

theorem OMA.solution : type_of% @OMA.S_mo_307192.main := by
  have hz : IsSkeletal BZ2 := by
    intro x y _
    cases x
    cases y
    rfl
  exact ⟨⟨minimal, rigid⟩, fun C => ⟨lifting C, degenerate C⟩,
    ⟨obstruction, (minimal BZ2).mpr hz, notMinimal,
      fun Y d₀ d₁ s a b e => obstruction (nerve BZ2) Y d₀ d₁ s a b e loopBZ⟩,
    retract, ⟨discrete, walking, discrete WalkingArrow walking⟩⟩
