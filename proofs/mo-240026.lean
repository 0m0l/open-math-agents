import OMAStatements.S_mo_240026
import Mathlib

open OMA.S_mo_240026

namespace OMA.P_mo_240026

variable {A B C : SmallCat}

theorem iso_ext {a b : C.Obj} {i j : Iso C a b} (h : i.hom = j.hom) : i = j := by
  have hi : i.inv = j.inv := by
    calc
      i.inv = C.comp i.inv (C.id b) := (C.comp_id _).symm
      _ = C.comp i.inv (C.comp j.hom j.inv) := by rw [j.hom_inv]
      _ = j.inv := by rw [← h, ← C.comp_assoc, i.inv_hom, C.id_comp]
  cases i; cases j; cases h; cases hi; rfl

def reflIso (a : C.Obj) : Iso C a a := eqToIso C rfl

def revIso {a b : C.Obj} (i : Iso C a b) : Iso C b a :=
  ⟨i.inv, i.hom, i.hom_inv, i.inv_hom⟩

def transIso {a b c : C.Obj} (i : Iso C a b) (j : Iso C b c) : Iso C a c :=
  ⟨C.comp j.hom i.hom, C.comp i.inv j.inv, by
    rw [C.comp_assoc, ← C.comp_assoc j.inv, j.inv_hom, C.id_comp, i.inv_hom],
    by rw [C.comp_assoc, ← C.comp_assoc i.hom, i.hom_inv, C.id_comp, j.hom_inv]⟩

def conj {a b c d : C.Obj} (i : Iso C a b) (j : Iso C c d)
    (f : C.Hom a c) : C.Hom b d := C.comp j.hom (C.comp f i.inv)

theorem conj_id {a b : C.Obj} (i : Iso C a b) :
    conj i i (C.id a) = C.id b := by rw [conj, C.id_comp, i.hom_inv]

theorem conj_comp {a b c d e f : C.Obj} (i : Iso C a b) (j : Iso C c d)
    (k : Iso C e f) (g : C.Hom c e) (h : C.Hom a c) :
    conj i k (C.comp g h) = C.comp (conj j k g) (conj i j h) := by
  simp only [conj, C.comp_assoc]
  rw [← C.comp_assoc j.inv, j.inv_hom, C.id_comp]

theorem square_iff {a b c d : C.Obj} (i : Iso C a b) (j : Iso C c d)
    (f : C.Hom a c) (g : C.Hom b d) :
    C.comp g i.hom = C.comp j.hom f ↔ conj i j f = g := by
  constructor
  · intro h
    rw [conj, ← C.comp_assoc, ← h, C.comp_assoc, i.hom_inv, C.comp_id]
  · rintro rfl
    rw [conj, C.comp_assoc, C.comp_assoc, i.inv_hom, C.comp_id]

theorem cast_square {a b c d : C.Obj} (i : a = b) (j : c = d)
    (f : C.Hom a c) (g : C.Hom b d) :
    castHom C i j f = g ↔ C.comp g (eqToIso C i).hom = C.comp (eqToIso C j).hom f := by
  subst b; subst d
  simp [castHom, eqToIso, C.comp_id, C.id_comp, eq_comm]

theorem functor_ext {F G : Functor A B} (h : F.obj = G.obj)
    (hm : ∀ a b (f : A.Hom a b), HEq (F.map f) (G.map f)) : F = G := by
  cases F; cases G; cases h
  congr
  funext a b f
  exact eq_of_heq (hm a b f)

theorem equiv_exists (F : Functor A B)
    (full : ∀ a b, Function.Surjective (F.map : A.Hom a b → _))
    (faith : ∀ a b, Function.Injective (F.map : A.Hom a b → _))
    (q : B.Obj → A.Obj) (i : ∀ b, Iso B (F.obj (q b)) b) :
    ∃ E : CatEquiv A B, E.toF = F := by
  classical
  let pull (a b : A.Obj) (f : B.Hom (F.obj a) (F.obj b)) := Classical.choose (full a b f)
  have hp (a b : A.Obj) (f : B.Hom (F.obj a) (F.obj b)) : F.map (pull a b f) = f :=
    Classical.choose_spec (full a b f)
  let Q : Functor B A :=
    { obj := q
      map := fun {a b} f => pull (q a) (q b) (conj (revIso (i a)) (revIso (i b)) f)
      map_id := fun a => faith _ _ (by rw [hp, conj_id, F.map_id])
      map_comp := fun g f => faith _ _ (by rw [hp, F.map_comp, hp, hp, conj_comp]) }
  have hQ (a b : B.Obj) (f : B.Hom a b) :
      F.map (Q.map f) = conj (revIso (i a)) (revIso (i b)) f := hp _ _ _
  let u (a : A.Obj) : Iso A a (q (F.obj a)) :=
    ⟨pull _ _ (i (F.obj a)).inv, pull _ _ (i (F.obj a)).hom,
      faith _ _ (by rw [F.map_comp, hp, hp, F.map_id, (i _).hom_inv]),
      faith _ _ (by rw [F.map_comp, hp, hp, F.map_id, (i _).inv_hom])⟩
  refine ⟨⟨F, Q, ⟨u, ?_⟩, ⟨i, ?_⟩⟩, rfl⟩
  · intro a b f
    apply faith _ _
    change F.map (A.comp (u b).hom f) = F.map (A.comp (Q.map (F.map f)) (u a).hom)
    rw [F.map_comp, F.map_comp, hQ]
    change B.comp (F.map (pull _ _ (i _).inv)) (F.map f) =
      B.comp (conj (revIso (i _)) (revIso (i _)) (F.map f)) (F.map (pull _ _ (i _).inv))
    simp only [hp, conj, revIso, B.comp_assoc, Iso.hom_inv, B.comp_id]
  · intro a b f
    change B.comp (i b).hom (F.map (Q.map f)) = B.comp f (i a).hom
    rw [hQ]
    simp only [conj, revIso, ← B.comp_assoc, Iso.hom_inv, B.id_comp]

theorem first (F : Functor A C) (G : Functor B C) (L : ClovenIsofibration F) :
    ∃ E : CatEquiv (StrictPullback F G) (PseudoPullback F G), E.toF = strictToPseudo F G := by
  let q (x : PseudoPullbackObj F G) : StrictPullbackObj F G :=
    ⟨L.liftObj x.fst _ x.iso, x.snd, L.liftObj_eq x.fst _ x.iso⟩
  have h (x : PseudoPullbackObj F G) :
      C.comp (G.map (B.id x.snd)) x.iso.hom =
        C.comp (eqToIso C (q x).eq).hom (F.map (L.liftIso x.fst _ x.iso).hom) := by
    rw [G.map_id, C.id_comp]
    have aux {a b c : C.Obj} (e : b = c) (f : C.Hom a b) :
        C.comp (eqToIso C e).hom f = castHom C rfl e f := by
      subst c; exact C.id_comp f
    rw [aux]
    exact (L.liftHom_eq x.fst _ x.iso).symm
  have hi (x : PseudoPullbackObj F G) :
      C.comp (G.map (B.id x.snd)) (eqToIso C (q x).eq).hom =
        C.comp x.iso.hom (F.map (L.liftIso x.fst _ x.iso).inv) := by
    have hh := h x
    rw [G.map_id, C.id_comp] at hh ⊢
    rw [hh, C.comp_assoc, ← F.map_comp, (L.liftIso x.fst _ x.iso).hom_inv, F.map_id, C.comp_id]
  refine equiv_exists (strictToPseudo F G) ?_ ?_ q ?_
  · intro a b f
    exact ⟨⟨f.fst, f.snd, (cast_square a.eq b.eq _ _).mpr f.compat⟩, by cases f; rfl⟩
  · intro a b f g hfg
    cases f; cases g; cases hfg; rfl
  · intro x
    refine revIso (C := PseudoPullback F G) ⟨⟨(L.liftIso x.fst _ x.iso).hom, B.id x.snd, h x⟩,
      ⟨(L.liftIso x.fst _ x.iso).inv, B.id x.snd, hi x⟩, ?_, ?_⟩
    · change PseudoPullbackHom.mk _ _ _ = PseudoPullbackHom.mk _ _ _
      congr 1
      · exact (L.liftIso x.fst _ x.iso).inv_hom
      · exact B.id_comp _
    · change PseudoPullbackHom.mk _ _ _ = PseudoPullbackHom.mk _ _ _
      congr 1
      · exact (L.liftIso x.fst _ x.iso).hom_inv
      · exact B.id_comp _

abbrev repl (F : Functor A C) : SmallCat where
  Obj := PseudoPullbackObj F (idF C)
  Hom x y := A.Hom x.fst y.fst
  id x := A.id x.fst
  comp g f := A.comp g f
  id_comp := A.id_comp
  comp_id := A.comp_id
  comp_assoc := A.comp_assoc

def proj (F : Functor A C) : Functor (repl F) C where
  obj x := x.snd
  map {x y} f := conj x.iso y.iso (F.map f)
  map_id x := by
    change conj x.iso x.iso (F.map (A.id x.fst)) = C.id x.snd
    rw [F.map_id, conj_id]
    rfl
  map_comp {a b c} g f := by
    change conj a.iso c.iso (F.map (A.comp g f)) = C.comp (conj b.iso c.iso (F.map g)) (conj a.iso b.iso (F.map f))
    rw [F.map_comp, conj_comp]

def incl (F : Functor A C) : Functor A (repl F) :=
  ⟨fun a => ⟨a, F.obj a, reflIso _⟩, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

theorem repl_lift (F : Functor A C) : Nonempty (ClovenIsofibration (proj F)) := by
  refine ⟨⟨fun x c i => ⟨x.fst, c, transIso x.iso i⟩,
    fun x c i => ⟨A.id x.fst, A.id x.fst, A.id_comp _, A.id_comp _⟩,
    fun _ _ _ => rfl, ?_⟩⟩
  intro x c i
  change conj x.iso (transIso x.iso i) (F.map (A.id x.fst)) = i.hom
  simp [conj, transIso, F.map_id, C.id_comp, C.comp_assoc, Iso.hom_inv, C.comp_id]

theorem repl_equiv (F : Functor A C) :
    ∃ J : CatEquiv A (repl F), J.toF = incl F := by
  apply equiv_exists (incl F) (fun _ _ => fun f => ⟨f,rfl⟩) (fun _ _ => fun _ _ h => h) (fun x => x.fst)
  exact fun x => ⟨A.id x.fst, A.id x.fst, A.id_comp _, A.id_comp _⟩

theorem repl_factor (F : Functor A C) : compF (proj F) (incl F) = F := by
  apply functor_ext (F := compF (proj F) (incl F)) (G := F) rfl
  intro a b f
  change HEq (conj (reflIso _) (reflIso _) (F.map f)) (F.map f)
  simp [conj, reflIso, eqToIso, castHom, C.id_comp, C.comp_id]

def back (F : Functor A C) (G : Functor B C) :
    Functor (PseudoPullback F G) (StrictPullback (proj F) G) where
  obj x := ⟨⟨x.fst, G.obj x.snd, x.iso⟩, x.snd, rfl⟩
  map {x y} f := ⟨f.fst, f.snd, (square_iff x.iso y.iso _ _).mp f.compat⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def forth (F : Functor A C) (G : Functor B C) :
    Functor (StrictPullback (proj F) G) (PseudoPullback F G) where
  obj x := ⟨x.fst.fst, x.snd, x.eq ▸ x.fst.iso⟩
  map {x y} f := ⟨f.fst, f.snd, by
    rcases x with ⟨⟨a,c,i⟩,b,e⟩
    rcases y with ⟨⟨a',c',i'⟩,b',e'⟩
    change c = G.obj b at e
    change c' = G.obj b' at e'
    subst c; subst c'
    exact (square_iff i i' _ _).mpr f.compat⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem third_iso (F : Functor A C) (G : Functor B C) :
    Nonempty (StrictCatIso (StrictPullback (proj F) G) (PseudoPullback F G)) := by
  refine ⟨⟨forth F G, back F G, ?_, ?_⟩⟩
  · apply functor_ext
    · funext x
      rcases x with ⟨⟨a,c,i⟩,b,e⟩
      change c = G.obj b at e
      subst c; rfl
    · intro x y f
      rcases x with ⟨⟨a,c,i⟩,b,e⟩
      rcases y with ⟨⟨a',c',i'⟩,b',e'⟩
      change c = G.obj b at e
      change c' = G.obj b' at e'
      subst c; subst c'
      cases f; rfl
  · apply functor_ext (F := compF (forth F G) (back F G)) (G := idF _) rfl
    intro x y f
    cases f; rfl

def indiscrete (T : Type) : SmallCat :=
  ⟨T, fun _ _ => Unit, fun _ => (), fun _ _ => (), fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl⟩

def constF (A : SmallCat) {T : Type} (t : T) : Functor A (indiscrete T) :=
  ⟨fun _ => t, fun _ => (), fun _ => rfl, fun _ _ => rfl⟩

theorem fourth (D : DescentDatum) :
    ∃ (E1 E2 : SmallCat) (Φ1 Φ2 : Functor E1 E2),
      Nonempty (StrictCatIso (StrictEqualizer Φ1 Φ2) (DescentCat D)) := by
  let F := constF (DescentCat D) ()
  let X := StrictEqualizer F F
  let J : Functor X (DescentCat D) := ⟨fun x => x.val, fun f => f.val, fun _ => rfl, fun _ _ => rfl⟩
  let K : Functor (DescentCat D) X :=
    ⟨fun x => ⟨x,rfl⟩, fun f => ⟨f,rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨_, _, F, F, ⟨⟨J,K, ?_, ?_⟩⟩⟩
  · apply functor_ext (F := compF K J) (G := idF _) rfl
    intro a b f
    cases f; rfl
  · rfl

end OMA.P_mo_240026

open OMA.P_mo_240026

theorem OMA.solution : type_of% @OMA.S_mo_240026.main := by
  refine ⟨fun F G L => first F G L, ?_, ?_, fourth, ?_⟩
  · intro A C F
    obtain ⟨J,h⟩ := repl_equiv F
    exact ⟨repl F, J, proj F, repl_lift F, h ▸ repl_factor F⟩
  · intro A B C F G
    obtain ⟨J,h⟩ := repl_equiv F
    exact ⟨repl F, J, proj F, repl_lift F, h ▸ repl_factor F, third_iso F G⟩
  · let A := indiscrete Unit
    let C := indiscrete Bool
    let F := constF A false
    let G := constF A true
    have emp : IsEmpty (StrictPullback F G).Obj := ⟨fun x => Bool.noConfusion x.eq⟩
    have ne : Nonempty (PseudoPullback F G).Obj := ⟨⟨(),(),⟨(),(),rfl,rfl⟩⟩⟩
    exact ⟨A,A,C,F,G,emp,ne,fun ⟨E⟩ => ne.elim (fun x => emp.false (E.invF.obj x))⟩
