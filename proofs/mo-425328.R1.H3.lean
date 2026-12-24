import OMAReductions.R_mo_425328_R1

/-!
# Proof of mo-425328.R1.H3

We prove that every monoidal biclosed structure `M` on `SmallCat` has a terminal monoidal unit.
First, the adjunction `M.rAdj` shows `M.unit.Obj` is nonempty (otherwise `M.unit ⊗ terminalCat`
could not admit two distinct functors into the discrete two-object category). Picking an object
`u : M.unit.Obj` gives a section `uBar : terminalCat → M.unit` of the unique functor
`bang : M.unit → terminalCat`. Tensoring `uBar` and `bang` on the right with `id A` and
conjugating by `M.leftUnitor A` yields a natural endomorphism `e A : A → A` of the identity
functor on `SmallCat`. Evaluating naturality on functors from `terminalCat` and the walking arrow
category forces `e A = id A` for every `A`. Thus `M.unit ≅ terminalCat ⊗ M.unit ≅ terminalCat`.
-/

open OMA.S_mo_425328

namespace OMA.Proof_mo_425328_R1_H3

private lemma catFunctor_comp_assoc {A B C D : SmallCat}
    (F : CatFunctor A B) (G : CatFunctor B C) (H : CatFunctor C D) :
    CatFunctor.comp (CatFunctor.comp F G) H = CatFunctor.comp F (CatFunctor.comp G H) :=
  rfl

private lemma catFunctor_id_comp {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp (CatFunctor.id A) F = F := by
  cases F
  rfl

private lemma catFunctor_comp_id {A B : SmallCat} (F : CatFunctor A B) :
    CatFunctor.comp F (CatFunctor.id B) = F := by
  cases F
  rfl

private lemma catFunctor_eq_id {B : SmallCat} (F : CatFunctor B B)
    (hobj : ∀ x, F.obj x = x)
    (hmap : ∀ {x y : B.Obj} (f : B.Hom x y), HEq (F.map f) f) :
    F = CatFunctor.id B := by
  cases F with
  | mk obj map map_id map_comp =>
    have h1 : obj = fun x => x := funext hobj
    subst h1
    have h2 : @map = fun _ _ f => f := by
      funext x y f
      exact eq_of_heq (hmap f)
    subst h2
    rfl

private lemma catFunctor_to_terminal_eq {A : SmallCat} (F G : CatFunctor A terminalCat) :
    F = G := by
  cases F with
  | mk obj1 map1 _ _ =>
    cases G with
    | mk obj2 map2 _ _ =>
      have h1 : obj1 = obj2 := by
        funext x
        cases obj1 x
        cases obj2 x
        rfl
      subst h1
      have h2 : @map1 = @map2 := by
        funext x y f
        cases map1 f
        cases map2 f
        rfl
      subst h2
      rfl

private def discreteBool : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private lemma unit_obj_nonempty (M : MonoidalBiclosedCat) : Nonempty M.unit.Obj := by
  by_contra hne
  have hemp : ∀ x : M.unit.Obj, False := fun x => hne ⟨x⟩
  have hsub : ∀ D : SmallCat, ∀ F G : CatFunctor M.unit D, F = G := by
    intro D F G
    cases F with
    | mk obj1 map1 _ _ =>
      cases G with
      | mk obj2 map2 _ _ =>
        have h1 : obj1 = obj2 := funext fun x => (hemp x).elim
        subst h1
        have h2 : @map1 = @map2 := funext fun x => (hemp x).elim
        subst h2
        rfl
  let Ffalse : CatFunctor terminalCat discreteBool :=
    { obj := fun _ => false
      map := fun _ => ⟨rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let Ftrue : CatFunctor terminalCat discreteBool :=
    { obj := fun _ => true
      map := fun _ => ⟨rfl⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let Gfalse := CatFunctor.comp (M.leftUnitor terminalCat).toFun Ffalse
  let Gtrue := CatFunctor.comp (M.leftUnitor terminalCat).toFun Ftrue
  have hGeq : Gfalse = Gtrue := by
    apply (M.rAdj M.unit terminalCat discreteBool).injective
    exact hsub _ _ _
  have hFeq : Ffalse = Ftrue := by
    calc
      Ffalse = CatFunctor.comp (CatFunctor.id terminalCat) Ffalse := (catFunctor_id_comp _).symm
      _ = CatFunctor.comp (CatFunctor.comp (M.leftUnitor terminalCat).invFun
            (M.leftUnitor terminalCat).toFun) Ffalse := by
          rw [(M.leftUnitor terminalCat).right_inv]
      _ = CatFunctor.comp (M.leftUnitor terminalCat).invFun Gfalse := rfl
      _ = CatFunctor.comp (M.leftUnitor terminalCat).invFun Gtrue := by rw [hGeq]
      _ = CatFunctor.comp (CatFunctor.comp (M.leftUnitor terminalCat).invFun
            (M.leftUnitor terminalCat).toFun) Ftrue := rfl
      _ = CatFunctor.comp (CatFunctor.id terminalCat) Ftrue := by
          rw [(M.leftUnitor terminalCat).right_inv]
      _ = Ftrue := catFunctor_id_comp _
  have hbf : false = true := congrArg (fun F : CatFunctor terminalCat discreteBool => F.obj PUnit.unit) hFeq
  exact Bool.noConfusion hbf

private def walkArrow : SmallCat where
  Obj := Bool
  Hom x y := PLift (x = false ∨ y = true)
  id x := ⟨by cases x <;> simp⟩
  comp {x y z} f g := ⟨by
    rcases f with ⟨hf⟩
    rcases g with ⟨hg⟩
    cases y
    · exact hf.elim Or.inl (fun h => by contradiction)
    · exact hg.elim (fun h => by contradiction) Or.inr⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def constObj {B : SmallCat} (x : B.Obj) : CatFunctor terminalCat B where
  obj _ := x
  map _ := B.id x
  map_id _ := rfl
  map_comp _ _ := (B.id_comp _).symm

private def arrowFun {B : SmallCat} {x y : B.Obj} (f : B.Hom x y) : CatFunctor walkArrow B where
  obj
    | false => x
    | true => y
  map {a b} h := by
    cases a <;> cases b
    · exact B.id x
    · exact f
    · exact False.elim (h.down.elim (fun hc => by contradiction) (fun hc => by contradiction))
    · exact B.id y
  map_id a := by
    cases a <;> rfl
  map_comp {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c
    · exact (B.id_comp _).symm
    · exact (B.id_comp _).symm
    · exact (h₂.down.elim (fun hc => by contradiction) (fun hc => by contradiction))
    · exact (B.comp_id _).symm
    · exact (h₁.down.elim (fun hc => by contradiction) (fun hc => by contradiction))
    · exact (h₁.down.elim (fun hc => by contradiction) (fun hc => by contradiction))
    · exact (h₂.down.elim (fun hc => by contradiction) (fun hc => by contradiction))
    · exact (B.id_comp _).symm

private def uBar (M : MonoidalBiclosedCat) (u : M.unit.Obj) : CatFunctor terminalCat M.unit :=
  constObj u

private def bang (M : MonoidalBiclosedCat) : CatFunctor M.unit terminalCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

private def retractFun (M : MonoidalBiclosedCat) (A : SmallCat) :
    CatFunctor A (M.tensor terminalCat A) :=
  CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap (bang M) (CatFunctor.id A))

private def sectionFun (M : MonoidalBiclosedCat) (u : M.unit.Obj) (A : SmallCat) :
    CatFunctor (M.tensor terminalCat A) A :=
  CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A)) (M.leftUnitor A).toFun

private def endom (M : MonoidalBiclosedCat) (u : M.unit.Obj) (A : SmallCat) : CatFunctor A A :=
  CatFunctor.comp (retractFun M A) (sectionFun M u A)

private lemma section_retract (M : MonoidalBiclosedCat) (u : M.unit.Obj) (A : SmallCat) :
    CatFunctor.comp (sectionFun M u A) (retractFun M A) = CatFunctor.id (M.tensor terminalCat A) := by
  dsimp [sectionFun, retractFun]
  calc
    CatFunctor.comp
        (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A)) (M.leftUnitor A).toFun)
        (CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap (bang M) (CatFunctor.id A)))
      = CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A))
          (CatFunctor.comp (CatFunctor.comp (M.leftUnitor A).toFun (M.leftUnitor A).invFun)
            (M.tensorMap (bang M) (CatFunctor.id A))) := rfl
    _ = CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A))
          (M.tensorMap (bang M) (CatFunctor.id A)) := by
        rw [(M.leftUnitor A).left_inv, catFunctor_id_comp]
    _ = M.tensorMap (CatFunctor.comp (uBar M u) (bang M))
          (CatFunctor.comp (CatFunctor.id A) (CatFunctor.id A)) := (M.tensorMap_comp _ _ _ _).symm
    _ = M.tensorMap (CatFunctor.id terminalCat) (CatFunctor.id A) := by
        rw [catFunctor_to_terminal_eq (CatFunctor.comp (uBar M u) (bang M)) (CatFunctor.id terminalCat),
          catFunctor_id_comp]
    _ = CatFunctor.id (M.tensor terminalCat A) := M.tensorMap_id terminalCat A

private lemma leftUnitor_inv_nat (M : MonoidalBiclosedCat) {A B : SmallCat}
    (f : CatFunctor A B) :
    CatFunctor.comp f (M.leftUnitor B).invFun =
      CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap (CatFunctor.id M.unit) f) := by
  calc
    CatFunctor.comp f (M.leftUnitor B).invFun
      = CatFunctor.comp (CatFunctor.comp (CatFunctor.id A) f) (M.leftUnitor B).invFun := by
          rw [catFunctor_id_comp]
    _ = CatFunctor.comp (CatFunctor.comp (CatFunctor.comp (M.leftUnitor A).invFun
          (M.leftUnitor A).toFun) f) (M.leftUnitor B).invFun := by
          rw [(M.leftUnitor A).right_inv]
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (CatFunctor.comp (M.leftUnitor A).toFun f) (M.leftUnitor B).invFun) := rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (CatFunctor.comp (M.tensorMap (CatFunctor.id M.unit) f)
            (M.leftUnitor B).toFun) (M.leftUnitor B).invFun) := by
          rw [← M.leftUnitor_nat f]
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (M.tensorMap (CatFunctor.id M.unit) f)
            (CatFunctor.comp (M.leftUnitor B).toFun (M.leftUnitor B).invFun)) := rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun (M.tensorMap (CatFunctor.id M.unit) f) := by
          rw [(M.leftUnitor B).left_inv, catFunctor_comp_id]

private lemma endom_nat (M : MonoidalBiclosedCat) (u : M.unit.Obj) {A B : SmallCat}
    (f : CatFunctor A B) :
    CatFunctor.comp f (endom M u B) = CatFunctor.comp (endom M u A) f := by
  dsimp [endom, retractFun, sectionFun]
  have h1 : CatFunctor.comp (M.tensorMap (CatFunctor.id M.unit) f)
      (M.tensorMap (bang M) (CatFunctor.id B)) =
      CatFunctor.comp (M.tensorMap (bang M) (CatFunctor.id A))
        (M.tensorMap (CatFunctor.id terminalCat) f) := by
    rw [← M.tensorMap_comp, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id,
      catFunctor_comp_id, catFunctor_id_comp]
  have h2 : CatFunctor.comp (M.tensorMap (CatFunctor.id terminalCat) f)
      (M.tensorMap (uBar M u) (CatFunctor.id B)) =
      CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A))
        (M.tensorMap (CatFunctor.id M.unit) f) := by
    rw [← M.tensorMap_comp, ← M.tensorMap_comp, catFunctor_id_comp, catFunctor_comp_id,
      catFunctor_comp_id, catFunctor_id_comp]
  calc
    CatFunctor.comp f
        (CatFunctor.comp
          (CatFunctor.comp (M.leftUnitor B).invFun (M.tensorMap (bang M) (CatFunctor.id B)))
          (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id B)) (M.leftUnitor B).toFun))
      = CatFunctor.comp (CatFunctor.comp f (M.leftUnitor B).invFun)
          (CatFunctor.comp (M.tensorMap (bang M) (CatFunctor.id B))
            (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id B)) (M.leftUnitor B).toFun)) := rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp
            (CatFunctor.comp (M.tensorMap (CatFunctor.id M.unit) f)
              (M.tensorMap (bang M) (CatFunctor.id B)))
            (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id B)) (M.leftUnitor B).toFun)) := by
          rw [leftUnitor_inv_nat]
          rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (M.tensorMap (bang M) (CatFunctor.id A))
            (CatFunctor.comp
              (CatFunctor.comp (M.tensorMap (CatFunctor.id terminalCat) f)
                (M.tensorMap (uBar M u) (CatFunctor.id B)))
              (M.leftUnitor B).toFun)) := by
          rw [h1]
          rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (M.tensorMap (bang M) (CatFunctor.id A))
            (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A))
              (CatFunctor.comp (M.tensorMap (CatFunctor.id M.unit) f) (M.leftUnitor B).toFun))) := by
          rw [h2]
          rfl
    _ = CatFunctor.comp (M.leftUnitor A).invFun
          (CatFunctor.comp (M.tensorMap (bang M) (CatFunctor.id A))
            (CatFunctor.comp (M.tensorMap (uBar M u) (CatFunctor.id A))
              (CatFunctor.comp (M.leftUnitor A).toFun f))) := by
          rw [M.leftUnitor_nat f]
    _ = _ := rfl

private lemma endom_obj (M : MonoidalBiclosedCat) (u : M.unit.Obj) (B : SmallCat) (x : B.Obj) :
    (endom M u B).obj x = x := by
  have h := endom_nat M u (constObj x)
  rw [catFunctor_to_terminal_eq (endom M u terminalCat) (CatFunctor.id terminalCat),
    catFunctor_id_comp] at h
  exact congrArg (fun F : CatFunctor terminalCat B => F.obj PUnit.unit) h

private lemma endom_walkArrow (M : MonoidalBiclosedCat) (u : M.unit.Obj) :
    endom M u walkArrow = CatFunctor.id walkArrow := by
  apply catFunctor_eq_id
  · exact endom_obj M u walkArrow
  · intro x y f
    have hx : (endom M u walkArrow).obj x = x := endom_obj M u walkArrow x
    have hy : (endom M u walkArrow).obj y = y := endom_obj M u walkArrow y
    have hsub : ∀ (a b : walkArrow.Obj) (p : walkArrow.Hom a b) (q : walkArrow.Hom x y),
        a = x → b = y → HEq p q := by
      rintro a b ⟨_⟩ ⟨_⟩ rfl rfl
      exact HEq.rfl
    exact hsub _ _ _ _ hx hy

private lemma endom_eq_id (M : MonoidalBiclosedCat) (u : M.unit.Obj) (B : SmallCat) :
    endom M u B = CatFunctor.id B := by
  apply catFunctor_eq_id
  · exact endom_obj M u B
  · intro x y f
    have h := endom_nat M u (arrowFun f)
    rw [endom_walkArrow, catFunctor_id_comp] at h
    have heval : ∀ {G H : CatFunctor walkArrow B}, G = H →
        HEq (G.map (x := false) (y := true) ⟨Or.inl rfl⟩)
          (H.map (x := false) (y := true) ⟨Or.inl rfl⟩) := by
      rintro G _ rfl
      exact HEq.rfl
    exact heval h

private def catIso_comp {A B C : SmallCat} (i : CatIso A B) (j : CatIso B C) : CatIso A C where
  toFun := CatFunctor.comp i.toFun j.toFun
  invFun := CatFunctor.comp j.invFun i.invFun
  left_inv := by
    calc
      CatFunctor.comp (CatFunctor.comp i.toFun j.toFun) (CatFunctor.comp j.invFun i.invFun)
        = CatFunctor.comp i.toFun (CatFunctor.comp (CatFunctor.comp j.toFun j.invFun) i.invFun) := rfl
      _ = CatFunctor.comp i.toFun i.invFun := by rw [j.left_inv, catFunctor_id_comp]
      _ = CatFunctor.id A := i.left_inv
  right_inv := by
    calc
      CatFunctor.comp (CatFunctor.comp j.invFun i.invFun) (CatFunctor.comp i.toFun j.toFun)
        = CatFunctor.comp j.invFun (CatFunctor.comp (CatFunctor.comp i.invFun i.toFun) j.toFun) := rfl
      _ = CatFunctor.comp j.invFun j.toFun := by rw [i.right_inv, catFunctor_id_comp]
      _ = CatFunctor.id C := j.right_inv

end OMA.Proof_mo_425328_R1_H3

theorem OMA.solution : OMA.R_mo_425328_R1.H3 := by
  intro M
  obtain ⟨u⟩ := OMA.Proof_mo_425328_R1_H3.unit_obj_nonempty M
  let iso1 : CatIso M.unit (M.tensor terminalCat M.unit) :=
    { toFun := OMA.Proof_mo_425328_R1_H3.retractFun M M.unit
      invFun := OMA.Proof_mo_425328_R1_H3.sectionFun M u M.unit
      left_inv := OMA.Proof_mo_425328_R1_H3.endom_eq_id M u M.unit
      right_inv := OMA.Proof_mo_425328_R1_H3.section_retract M u M.unit }
  exact ⟨OMA.Proof_mo_425328_R1_H3.catIso_comp iso1 (M.rightUnitor terminalCat)⟩
