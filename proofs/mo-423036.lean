import OMAStatements.S_mo_423036

open OMA.S_mo_423036
open CategoryTheory

namespace Mo423036

abbrev B := SingleObj (Multiplicative ℤ)

structure A where
  pos : Bool
  neg : Bool

def allowed (a : A) (n : ℤ) : Prop :=
  (a.pos = true → 0 ≤ n) ∧ (a.neg = true → n ≤ 0)

structure Arrow (a b : A) where
  same : a = b
  val : ℤ
  ok : allowed a val

lemma Arrow.ext {a b : A} (f g : Arrow a b) (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category A where
  Hom := Arrow
  id a := ⟨rfl, 0, by simp [allowed]⟩
  comp {a _ _} f g := ⟨f.same.trans g.same, f.val + g.val, by
    have hg : allowed a g.val := by rw [f.same]; exact g.ok
    exact ⟨fun h => add_nonneg (f.ok.1 h) (hg.1 h),
      fun h => add_nonpos (f.ok.2 h) (hg.2 h)⟩⟩
  id_comp f := Arrow.ext _ _ (zero_add _)
  comp_id f := Arrow.ext _ _ (add_zero _)
  assoc f g h := Arrow.ext _ _ (add_assoc _ _ _)

def edge : A ⥤ B where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd (Arrow.val f)
  map_id _ := rfl
  map_comp f g := by
    change f.val + g.val = _
    first | rfl | exact add_comm _ _

def unit : B ⥤ A where
  obj _ := ⟨false, false⟩
  map f := ⟨rfl, Multiplicative.toAdd f, by simp [allowed]⟩
  map_id _ := rfl
  map_comp f g := by
    apply Arrow.ext
    first | rfl | exact add_comm _ _

def join (a b : A) : A := ⟨a.pos || b.pos, a.neg || b.neg⟩

lemma match_val {p q : ComposableObj edge edge} (f : p ⟶ q) :
    f.fst.val = f.snd.val := by
  have h := f.eq
  have hp : p.eq = rfl := Subsingleton.elim _ _
  have hq : q.eq = rfl := Subsingleton.elim _ _
  rw [hp, hq] at h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  exact congrArg Multiplicative.toAdd h

def tensor : ComposableObj edge edge ⥤ A where
  obj p := join p.fst p.snd
  map f := ⟨congrArg₂ join f.fst.same f.snd.same, f.fst.val, by
    have hg := f.snd.ok
    rw [← match_val f] at hg
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact f.fst.ok.1 h
      · exact hg.1 h
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact f.fst.ok.2 h
      · exact hg.2 h⟩
  map_id _ := Arrow.ext _ _ rfl
  map_comp _ _ := Arrow.ext _ _ rfl

lemma eq_val {a b : A} (h : a = b) : (eqToHom h : a ⟶ b).val = 0 := by
  cases h
  rfl

lemma val_conj {a b c d : A} (h : a = b) (f : b ⟶ c) (k : c = d) :
    (eqToHom h ≫ f ≫ eqToHom k).val = f.val := by
  change (eqToHom h : a ⟶ b).val + (f.val + (eqToHom k : c ⟶ d).val) = f.val
  rw [eq_val, eq_val, add_zero, zero_add]

lemma unit_edge : unit ⋙ edge = 𝟭 B := by
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro x y f
  cases x
  cases y
  simp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma tensor_edge_left : tensor ⋙ edge = fstProj edge edge ⋙ edge := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma tensor_edge_right : tensor ⋙ edge = sndProj edge edge ⋙ edge := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg Multiplicative.ofAdd (match_val f)

abbrev exampleC : DoubleCategory where
  C₀ := B
  cat₀ := inferInstance
  C₁ := A
  cat₁ := inferInstance
  src := edge
  tgt := edge
  idF := unit
  comp := tensor
  idF_src := unit_edge
  idF_tgt := unit_edge
  comp_src := tensor_edge_left
  comp_tgt := tensor_edge_right
  left_unit := by
    refine CategoryTheory.Functor.ext (fun a => by cases a; rfl) ?_
    intro a b f
    apply Arrow.ext
    rw [val_conj]
    exact match_val ((leftUnitFunctor edge edge unit unit_edge).map f)
  right_unit := by
    have hu (a : A) : join a ⟨false, false⟩ = a := by
      rcases a with ⟨a, b⟩
      simp [join]
    refine CategoryTheory.Functor.ext hu ?_
    intro a b f
    apply Arrow.ext
    erw [val_conj]
    rfl
  assoc := by
    have ha (p : ComposableTriple edge edge) :
        join (join p.fst p.snd) p.trd = join p.fst (join p.snd p.trd) := by
      simp [join, Bool.or_assoc]
    refine CategoryTheory.Functor.ext ha ?_
    intro a b f
    apply Arrow.ext
    erw [val_conj]
    rfl

def both : A := ⟨true, true⟩

def Sat := A

structure SatArrow (a b : Sat) where
  same : a = b
  val : ℤ
  ok : a = both → val = 0

lemma SatArrow.ext {a b : Sat} (f g : SatArrow a b) (h : f.val = g.val) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance : Category Sat where
  Hom := SatArrow
  id _ := ⟨rfl, 0, fun _ => rfl⟩
  comp f g := ⟨f.same.trans g.same, f.val + g.val, fun h => by
    rw [f.ok h, g.ok (f.same.symm.trans h), add_zero]⟩
  id_comp f := SatArrow.ext _ _ (zero_add _)
  comp_id f := SatArrow.ext _ _ (add_zero _)
  assoc f g h := SatArrow.ext _ _ (add_assoc _ _ _)

def saturate : A ⥤ Sat where
  obj a := a
  map f := ⟨f.same, f.val, fun h => by
    exact le_antisymm (f.ok.2 (by rw [h]; rfl)) (f.ok.1 (by rw [h]; rfl))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def satEdge : Sat ⥤ B where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd (SatArrow.val f)
  map_id _ := rfl
  map_comp f g := by
    change f.val + g.val = _
    first | rfl | exact add_comm _ _

lemma satEdge_fac : saturate ⋙ satEdge = edge := rfl

lemma sat_inv {a b : Sat} (f : a ⟶ b) : IsIso f := by
  let g : b ⟶ a := ⟨f.same.symm, -f.val, fun h => by
    rw [f.ok (f.same.trans h), neg_zero]⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply SatArrow.ext
    change f.val + -f.val = 0
    omega
  · apply SatArrow.ext
    change -f.val + f.val = 0
    omega

lemma sat_identity {z : Sat} (h : z = both) (f : z ⟶ z) : f = 𝟙 z :=
  SatArrow.ext _ _ (f.ok h)

lemma iso_trivial {X : Type*} [Category X] {a b : X} (i : a ≅ b) (f : a ⟶ a)
    (h : i.inv ≫ f ≫ i.hom = 𝟙 b) : f = 𝟙 a := by
  calc
    f = i.hom ≫ (i.inv ≫ f ≫ i.hom) ≫ i.inv := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    _ = 𝟙 _ := by rw [h]; simp

lemma frozen (D : DoubleCategory.{1}) (Q : DoubleFunctor exampleC D)
    [Q.F₁.IsLocalization (⊤ : MorphismProperty A)]
    (f : Q.F₁.obj both ⟶ Q.F₁.obj both) :
    D.src.map f = 𝟙 _ := by
  let W : MorphismProperty A := ⊤
  letI : Q.F₁.IsLocalization W := inferInstanceAs (Q.F₁.IsLocalization (⊤ : MorphismProperty A))
  have hw : W.IsInvertedBy saturate := fun _ _ g _ => sat_inv (saturate.map g)
  let L := Localization.lift saturate hw Q.F₁
  let e := Localization.fac saturate hw Q.F₁
  let K := L ⋙ satEdge ⋙ Q.F₀
  letI : Localization.Lifting Q.F₁ W (edge ⋙ Q.F₀) K :=
    ⟨by
      change Q.F₁ ⋙ (L ⋙ satEdge ⋙ Q.F₀) ≅ edge ⋙ Q.F₀
      let F := satEdge ⋙ Q.F₀
      refine NatIso.ofComponents (fun x => F.mapIso (e.app x)) ?_
      intro x y g
      change F.map ((Q.F₁ ⋙ L).map g) ≫ F.map (e.hom.app y) =
        F.map (e.hom.app x) ≫ F.map (saturate.map g)
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, e.hom.naturality]⟩
  letI : Localization.Lifting Q.F₁ W (edge ⋙ Q.F₀) D.src :=
    ⟨eqToIso Q.map_src⟩
  let n : D.src ≅ K := Localization.liftNatIso Q.F₁ W (edge ⋙ Q.F₀) (edge ⋙ Q.F₀) D.src K (Iso.refl _)
  let i : L.obj (Q.F₁.obj both) ≅ (both : Sat) := e.app both
  have hi : L.map f = 𝟙 _ := by
    have hh := sat_identity rfl (i.inv ≫ L.map f ≫ i.hom)
    exact iso_trivial i (L.map f) hh
  have hn := n.hom.naturality f
  have hk : K.map f = 𝟙 _ := by simp [K, hi]
  rw [hk, Category.comp_id] at hn
  apply (cancel_mono (n.hom.app (Q.F₁.obj both))).mp
  simpa using hn

abbrev left : A := ⟨true, false⟩
abbrev right : A := ⟨false, true⟩

def up : left ⟶ left := ⟨rfl, 1, by simp [allowed]⟩
def down : right ⟶ right := ⟨rfl, -1, by simp [allowed]⟩

abbrev b : B := SingleObj.star _

lemma edge_cancel : (edge.map up : b ⟶ b) ≫ (edge.map down : b ⟶ b) = 𝟙 b := by
  rfl

lemma edge_nontrivial : (edge.map down : b ⟶ b) ≠ 𝟙 b := by
  change (-1 : ℤ) ≠ 0
  decide

def transfer {X : Type*} [Category X] {a b : X} (h : a = b) (f : b ⟶ b) : a ⟶ a :=
  eqToHom h ≫ f ≫ eqToHom h.symm

lemma transfer_comp {X : Type*} [Category X] {a b : X} (h : a = b) (f g : b ⟶ b) :
    transfer h f ≫ transfer h g = transfer h (f ≫ g) := by
  cases h
  simp [transfer]

lemma transfer_id {X : Type*} [Category X] {a b : X} (h : a = b) :
    transfer h (𝟙 b) = 𝟙 a := by
  cases h
  simp [transfer]

lemma transfer_trivial {X : Type*} [Category X] {a b : X} (h : a = b) (f : b ⟶ b)
    (hf : transfer h f = 𝟙 a) : f = 𝟙 b := by
  cases h
  simpa [transfer] using hf

lemma transfer_match {X : Type*} [Category X] {a b c : X} (h : a = c) (k : b = c)
    (l : a = b) (f : c ⟶ c) :
    transfer h f ≫ eqToHom l = eqToHom l ≫ transfer k f := by
  cases l
  cases h
  simp [transfer]

def objEdge (D : DoubleCategory.{1}) (Q : DoubleFunctor exampleC D)
    (F : D.C₁ ⥤ D.C₀) (h : Q.F₁ ⋙ F = edge ⋙ Q.F₀) (x : A) :
    F.obj (Q.F₁.obj x) = Q.F₀.obj b :=
  congrArg (fun G => G.obj x) h

lemma mapEdge (D : DoubleCategory.{1}) (Q : DoubleFunctor exampleC D)
    (F : D.C₁ ⥤ D.C₀) (h : Q.F₁ ⋙ F = edge ⋙ Q.F₀) {x : A} (f : x ⟶ x) :
    F.map (Q.F₁.map f) = transfer (objEdge D Q F h x) (Q.F₀.map (edge.map f)) :=
  CategoryTheory.Functor.congr_hom h f

lemma mapUpInv (D : DoubleCategory.{1}) (Q : DoubleFunctor exampleC D)
    [IsIso (Q.F₁.map up)] (F : D.C₁ ⥤ D.C₀) (h : Q.F₁ ⋙ F = edge ⋙ Q.F₀) :
    F.map (inv (Q.F₁.map up)) =
      transfer (objEdge D Q F h left) (Q.F₀.map (edge.map down)) := by
  apply (cancel_epi (F.map (Q.F₁.map up))).mp
  calc
    _ = 𝟙 _ := by rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    _ = _ := by
      rw [mapEdge D Q F h up, transfer_comp, ← CategoryTheory.Functor.map_comp, edge_cancel,
        CategoryTheory.Functor.map_id, transfer_id]

end Mo423036

open Mo423036

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423036.main) := by
  intro H
  letI : Groupoid exampleC.C₀ := inferInstanceAs (Groupoid B)
  obtain ⟨D, Q, h₀, h₁, _⟩ := H exampleC (⊤ : MorphismProperty A)
    (by intro X Y f hf; exact ⟨inferInstance, inferInstance⟩) (by intros; trivial)
    (by intros; trivial)
  letI : Q.F₀.IsEquivalence := h₀
  letI : Q.F₁.IsLocalization (⊤ : MorphismProperty A) := h₁
  letI hup : IsIso (Q.F₁.map up) := h₁.inverts up trivial
  let g : Q.F₁.obj left ⟶ Q.F₁.obj left := inv (Q.F₁.map up)
  let p : ComposableObj exampleC.src exampleC.tgt := ⟨left, right, rfl⟩
  let M := mapComposableObj exampleC D Q.F₀ Q.F₁ Q.map_src Q.map_tgt
  let q := M.obj p
  let a : q ⟶ q := ⟨g, Q.F₁.map down, by
    change D.tgt.map (inv (Q.F₁.map up)) ≫ eqToHom q.eq =
      eqToHom q.eq ≫ D.src.map (Q.F₁.map down)
    erw [mapUpInv D Q D.tgt Q.map_tgt, mapEdge D Q D.src Q.map_src down]
    exact transfer_match _ _ _ _⟩
  have hc : D.comp.obj q = Q.F₁.obj both :=
    congrArg (fun G => G.obj p) Q.map_comp
  have hz (z : D.C₁) (h : z = Q.F₁.obj both) (f : z ⟶ z) :
      D.src.map f = 𝟙 _ := by
    subst z
    exact frozen D Q f
  have ha := hz (D.comp.obj q) hc (D.comp.map a)
  have he : D.src.obj (D.comp.obj q) = D.src.obj q.fst :=
    congrArg (fun G => G.obj q) D.comp_src
  have heq : D.src.map (D.comp.map a) = transfer he (D.src.map a.fst) :=
    CategoryTheory.Functor.congr_hom D.comp_src a
  rw [ha] at heq
  have hfst := transfer_trivial he (D.src.map a.fst) heq.symm
  change D.src.map (inv (Q.F₁.map up)) = 𝟙 _ at hfst
  rw [mapUpInv D Q D.src Q.map_src] at hfst
  have hmap := transfer_trivial _ _ hfst
  apply edge_nontrivial
  apply Q.F₀.map_injective
  exact hmap.trans (Q.F₀.map_id b).symm
