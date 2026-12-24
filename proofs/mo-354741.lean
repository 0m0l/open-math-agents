import OMAStatements.S_mo_354741
open OMA.S_mo_354741
open CategoryTheory


namespace Comprehensive

section Factor

variable {C T : Type 1} [LargeCategory C] [LargeCategory T] (F : C ⥤ T)

def Components (t : T) := Quot (fun x y : StructuredArrow t F => Nonempty (x ⟶ y))

def cls {t : T} (x : StructuredArrow t F) : Components F t := Quot.mk _ x

def pull {s t : T} (f : s ⟶ t) : Components F t → Components F s :=
  Quot.map (fun x : StructuredArrow t F => StructuredArrow.mk (f ≫ x.hom)) (by
    intro x y h
    obtain ⟨g⟩ := h
    exact ⟨StructuredArrow.homMk g.right (by
      change (f ≫ x.hom) ≫ F.map g.right = f ≫ y.hom
      rw [Category.assoc, StructuredArrow.w g])⟩)

lemma pull_id (t : T) (q : Components F t) : pull F (𝟙 t) q = q := by
  induction q using Quot.inductionOn with
  | _ x =>
    obtain ⟨a, h, rfl⟩ := StructuredArrow.mk_surjective x
    change cls F (StructuredArrow.mk (𝟙 t ≫ h)) = cls F (StructuredArrow.mk h)
    rw [Category.id_comp]

lemma pull_comp {s t u : T} (f : s ⟶ t) (g : t ⟶ u) (q : Components F u) :
    pull F (f ≫ g) q = pull F f (pull F g q) := by
  induction q using Quot.inductionOn with
  | _ x =>
    change cls F (StructuredArrow.mk ((f ≫ g) ≫ x.hom)) =
      cls F (StructuredArrow.mk (f ≫ g ≫ x.hom))
    rw [Category.assoc]

abbrev Total := Σ t : T, Components F t

instance : LargeCategory (Total F) where
  Hom x y := {f : x.1 ⟶ y.1 // pull F f y.2 = x.2}
  id x := ⟨𝟙 x.1, pull_id F x.1 x.2⟩
  comp f g := ⟨f.val ≫ g.val, by rw [pull_comp, g.property, f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

def proj : Total F ⥤ T where
  obj x := x.1
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

def incl : C ⥤ Total F where
  obj x := ⟨F.obj x, cls F (StructuredArrow.mk (𝟙 (F.obj x)))⟩
  map {x y} f := ⟨F.map f, by
    change cls F (StructuredArrow.mk (F.map f ≫ 𝟙 (F.obj y))) =
      cls F (StructuredArrow.mk (𝟙 (F.obj x)))
    apply (Quot.sound (r := fun a b : StructuredArrow (F.obj x) F =>
      Nonempty (a ⟶ b)) _).symm
    exact ⟨StructuredArrow.homMk f (by simp)⟩⟩
  map_id x := Subtype.ext (F.map_id x)
  map_comp f g := Subtype.ext (F.map_comp f g)

lemma proj_discrete : IsDiscreteFibration (proj F) := by
  intro e b f
  refine ⟨⟨⟨b, pull F f e.2⟩, rfl, ⟨f, rfl⟩, (Category.id_comp f).symm⟩, ?_⟩
  rintro ⟨⟨t, q⟩, h, ⟨g, hg⟩, hm⟩
  change t = b at h
  subst t
  change g = eqToHom (rfl : b = b) ≫ f at hm
  have hgf : g = f := hm.trans (Category.id_comp f)
  cases hgf
  change pull F f e.2 = q at hg
  subst q
  rfl

def inComma (d : Total F) (x : StructuredArrow d.1 F) (h : cls F x = d.2) :
    StructuredArrow d (incl F) :=
  StructuredArrow.mk ⟨x.hom, by
    change cls F (StructuredArrow.mk (x.hom ≫ 𝟙 (F.obj x.right))) = d.2
    simpa only [Category.comp_id] using
      (show cls F (StructuredArrow.mk x.hom) = d.2 by
        obtain ⟨a, f, rfl⟩ := StructuredArrow.mk_surjective x
        exact h)⟩

lemma inComma_zigzag (d : Total F) {x y : StructuredArrow d.1 F}
    (h : Relation.EqvGen (fun a b : StructuredArrow d.1 F => Nonempty (a ⟶ b)) x y) :
    ∀ hx hy, Zigzag (inComma F d x hx) (inComma F d y hy) := by
  induction h with
  | rel a b h =>
    intro ha hb
    obtain ⟨g⟩ := h
    apply Zigzag.of_hom
    refine StructuredArrow.homMk g.right ?_
    apply Subtype.ext
    exact StructuredArrow.w g
  | refl a =>
    intro ha hb
    exact Zigzag.refl _
  | symm a b h ih =>
    intro hb ha
    exact (ih ha hb).symm
  | trans a b c hab hbc ih₁ ih₂ =>
    intro ha hc
    have hb : cls F b = d.2 := (Quot.eq.mpr hab).symm.trans ha
    exact (ih₁ ha hb).trans (ih₂ hb hc)

lemma comma_rep (d : Total F) (x : StructuredArrow d (incl F)) :
    ∃ (y : StructuredArrow d.1 F) (h : cls F y = d.2), x = inComma F d y h := by
  obtain ⟨a, ⟨f, hf⟩, rfl⟩ := StructuredArrow.mk_surjective x
  refine ⟨StructuredArrow.mk (Y := a) f, ?_, rfl⟩
  change cls F (StructuredArrow.mk (Y := a) (f ≫ 𝟙 (F.obj a))) = d.2 at hf
  exact (congrArg (fun k : d.1 ⟶ F.obj a => cls F (StructuredArrow.mk (Y := a) k))
    (Category.comp_id f)).symm.trans hf

lemma incl_final : (incl F).Final := by
  constructor
  intro d
  obtain ⟨a, ha⟩ := Quot.exists_rep d.2
  letI : Nonempty (StructuredArrow d (incl F)) := ⟨inComma F d a ha⟩
  apply zigzag_isConnected
  intro x y
  obtain ⟨a, ha, rfl⟩ := comma_rep F d x
  obtain ⟨b, hb, rfl⟩ := comma_rep F d y
  exact inComma_zigzag F d (Quot.eq.mp (ha.trans hb.symm)) ha hb

lemma incl_proj : incl F ⋙ proj F = F := by
  exact CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro x y f
    change F.map f = 𝟙 (F.obj x) ≫ F.map f ≫ 𝟙 (F.obj y)
    simp)

end Factor
end Comprehensive

namespace Comprehensive

section Over

variable {E D : Type 1} [LargeCategory E] [LargeCategory D] (R : E ⥤ D)

abbrev Fiber (d : D) := {e : E // R.obj e = d}

abbrev Over {b c : D} (f : b ⟶ c) (x : Fiber R b) (y : Fiber R c) :=
  {k : x.val ⟶ y.val // R.map k = eqToHom x.property ≫ f ≫ eqToHom y.property.symm}

abbrev Placed {b c : D} (f : b ⟶ c) (y : Fiber R c) :=
  Σ x : Fiber R b, Over R f x y

lemma placed_eq (dr : IsDiscreteFibration R) {b c : D} {f : b ⟶ c}
    {y : Fiber R c} (p q : Placed R f y) : p = q := by
  obtain ⟨l, hl⟩ := dr y.val b (f ≫ eqToHom y.property.symm)
  let toLift (p : Placed R f y) : DiscreteLift R y.val b
      (f ≫ eqToHom y.property.symm) :=
    ⟨p.1.val, p.1.property, p.2.val, p.2.property⟩
  let fromLift (l : DiscreteLift R y.val b (f ≫ eqToHom y.property.symm)) :
      Placed R f y := ⟨⟨l.src, l.obj_eq⟩, ⟨l.hom, l.map_eq⟩⟩
  exact congrArg fromLift ((hl (toLift p)).trans (hl (toLift q)).symm)

lemma over_eq (dr : IsDiscreteFibration R) {b c : D} {f : b ⟶ c}
    {x : Fiber R b} {y : Fiber R c} (k l : Over R f x y) : k = l := by
  have h := placed_eq R dr (⟨x, k⟩ : Placed R f y) ⟨x, l⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

noncomputable def place (dr : IsDiscreteFibration R) {b c : D}
    (f : b ⟶ c) (y : Fiber R c) : Placed R f y :=
  let l := Classical.choose (dr y.val b (f ≫ eqToHom y.property.symm))
  ⟨⟨l.src, l.obj_eq⟩, ⟨l.hom, l.map_eq⟩⟩

def overComp {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    {x : Fiber R a} {y : Fiber R b} {z : Fiber R c}
    (k : Over R f x y) (l : Over R g y z) : Over R (f ≫ g) x z :=
  ⟨k.val ≫ l.val, by
    rw [R.map_comp, k.property, l.property]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]⟩

def overId {b : D} (x : Fiber R b) : Over R (𝟙 b) x x :=
  ⟨𝟙 x.val, by simp only [R.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]⟩

def overRebase {b c : D} {f g : b ⟶ c} {x : Fiber R b} {y : Fiber R c}
    (h : f = g) (k : Over R f x y) : Over R g x y :=
  ⟨k.val, h ▸ k.property⟩

lemma place_comp (dr : IsDiscreteFibration R) {a b c : D}
    (f : a ⟶ b) (g : b ⟶ c) (z : Fiber R c) :
    (place R dr (f ≫ g) z).1 = (place R dr f (place R dr g z).1).1 := by
  let p := place R dr g z
  let q := place R dr f p.1
  exact congrArg Sigma.fst (placed_eq R dr (place R dr (f ≫ g) z)
    ⟨q.1, overComp R q.2 p.2⟩)

def funFiber {B : Type 1} [LargeCategory B] {K : B ⥤ E} {G : B ⥤ D}
    (h : K ⋙ R = G) (b : B) : Fiber R (G.obj b) :=
  ⟨K.obj b, CategoryTheory.Functor.congr_obj h b⟩

def funOver {B : Type 1} [LargeCategory B] {K : B ⥤ E} {G : B ⥤ D}
    (h : K ⋙ R = G) {b c : B} (f : b ⟶ c) :
    Over R (G.map f) (funFiber R h b) (funFiber R h c) :=
  ⟨K.map f, CategoryTheory.Functor.congr_hom h f⟩

lemma funOver_ext {B : Type 1} [LargeCategory B] (dr : IsDiscreteFibration R)
    {K K' : B ⥤ E} {G : B ⥤ D} (h : K ⋙ R = G) (h' : K' ⋙ R = G)
    (hh : ∀ b, funFiber R h b = funFiber R h' b) : K = K' := by
  refine CategoryTheory.Functor.ext (fun b => congrArg Subtype.val (hh b)) ?_
  intro b c f
  have aux {x x' : Fiber R (G.obj b)} {y y' : Fiber R (G.obj c)}
      (hx : x = x') (hy : y = y') (k : Over R (G.map f) x y)
      (k' : Over R (G.map f) x' y') :
      k.val = eqToHom (congrArg Subtype.val hx) ≫ k'.val ≫
        eqToHom (congrArg Subtype.val hy).symm := by
    subst x'
    subst y'
    simpa using congrArg Subtype.val (over_eq R dr k k')
  exact aux (hh b) (hh c) (funOver R h f) (funOver R h' f)

end Over
end Comprehensive

namespace Comprehensive
section Orthogonal

variable {A B E D : Type 1} [LargeCategory A] [LargeCategory B]
  [LargeCategory E] [LargeCategory D]
variable {L : A ⥤ B} {R : E ⥤ D} {H : A ⥤ E} {G : B ⥤ D}
variable (dr : IsDiscreteFibration R) (sq : H ⋙ R = L ⋙ G)

noncomputable def evaluate {b : B} (x : StructuredArrow b L) : Fiber R (G.obj b) :=
  (place R dr (G.map x.hom) (funFiber R sq x.right)).1

lemma evaluate_hom {b : B} {x y : StructuredArrow b L} (g : x ⟶ y) :
    evaluate dr sq x = evaluate dr sq y := by
  let p := place R dr (G.map x.hom) (funFiber R sq x.right)
  have he : G.map x.hom ≫ (L ⋙ G).map g.right = G.map y.hom := by
    change G.map x.hom ≫ G.map (L.map g.right) = G.map y.hom
    rw [← G.map_comp, StructuredArrow.w g]
  let k := overRebase R he (overComp R p.2 (funOver R sq g.right))
  exact congrArg Sigma.fst (placed_eq R dr ⟨p.1, k⟩
    (place R dr (G.map y.hom) (funFiber R sq y.right)))

lemma evaluate_const [L.Final] {b : B} (x y : StructuredArrow b L) :
    evaluate dr sq x = evaluate dr sq y := by
  letI := Functor.Final.out (F := L) b
  have h := isPreconnected_zigzag x y
  induction h with
  | refl => rfl
  | tail _ h ih =>
    apply ih.trans
    rcases h with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact evaluate_hom dr sq g
    · exact (evaluate_hom dr sq g).symm

noncomputable def pick [L.Final] (b : B) : StructuredArrow b L :=
  letI := Functor.Final.out (F := L) b
  Classical.choice (CategoryTheory.IsConnected.is_nonempty (J := StructuredArrow b L))

noncomputable def liftObj [L.Final] (b : B) : Fiber R (G.obj b) :=
  evaluate dr sq (pick (L := L) b)

lemma evaluate_pre {b c : B} (f : b ⟶ c) (x : StructuredArrow c L) :
    evaluate dr sq (StructuredArrow.mk (f ≫ x.hom)) =
      (place R dr (G.map f) (evaluate dr sq x)).1 := by
  change (place R dr (G.map (f ≫ x.hom)) (funFiber R sq x.right)).1 = _
  rw [G.map_comp]
  exact place_comp R dr (G.map f) (G.map x.hom) (funFiber R sq x.right)

noncomputable def liftMap [L.Final] {b c : B} (f : b ⟶ c) :
    Over R (G.map f) (liftObj dr sq b) (liftObj dr sq c) := by
  let x := pick (L := L) c
  let p := place R dr (G.map f) (liftObj dr sq c)
  have h : liftObj dr sq b = p.1 :=
    (evaluate_const dr sq (pick (L := L) b)
      (StructuredArrow.mk (f ≫ x.hom))).trans (evaluate_pre dr sq f x)
  exact h.symm ▸ p.2

noncomputable def filler [L.Final] : B ⥤ E where
  obj b := (liftObj dr sq b).val
  map f := (liftMap dr sq f).val
  map_id b := congrArg Subtype.val
    (over_eq R dr (overRebase R (G.map_id b) (liftMap dr sq (𝟙 b)))
      (overId R (liftObj dr sq b)))
  map_comp f g := congrArg Subtype.val
    (over_eq R dr (overRebase R (G.map_comp f g) (liftMap dr sq (f ≫ g)))
      (overComp R (liftMap dr sq f) (liftMap dr sq g)))

lemma filler_right [L.Final] : filler dr sq ⋙ R = G := by
  refine CategoryTheory.Functor.ext (fun b => (liftObj dr sq b).property) ?_
  intro b c f
  exact (liftMap dr sq f).property

lemma evaluate_id (a : A) :
    evaluate dr sq (StructuredArrow.mk (Y := a) (𝟙 (L.obj a))) = funFiber R sq a := by
  let y := funFiber R sq a
  exact congrArg Sigma.fst
    (placed_eq R dr (place R dr (G.map (𝟙 (L.obj a))) y)
      ⟨y, overRebase R (G.map_id (L.obj a)).symm (overId R y)⟩)

lemma filler_left [L.Final] : L ⋙ filler dr sq = H := by
  have h : (L ⋙ filler dr sq) ⋙ R = L ⋙ G :=
    congrArg (fun F : B ⥤ D => L ⋙ F) (filler_right dr sq)
  apply funOver_ext R dr h sq
  intro a
  change liftObj dr sq (L.obj a) = funFiber R sq a
  exact (evaluate_const dr sq (pick (L := L) (L.obj a))
    (StructuredArrow.mk (Y := a) (𝟙 (L.obj a)))).trans (evaluate_id dr sq a)

lemma filler_unique [L.Final] {K : B ⥤ E} (h₁ : L ⋙ K = H) (h₂ : K ⋙ R = G) :
    K = filler dr sq := by
  apply funOver_ext R dr h₂ (filler_right dr sq)
  intro b
  change funFiber R h₂ b = evaluate dr sq (pick (L := L) b)
  generalize pick (L := L) b = x
  have hy : funFiber R h₂ (L.obj x.right) = funFiber R sq x.right :=
    Subtype.ext (CategoryTheory.Functor.congr_obj h₁ x.right)
  have k : Over R (G.map x.hom) (funFiber R h₂ b) (funFiber R sq x.right) :=
    hy ▸ funOver R h₂ x.hom
  exact congrArg Sigma.fst (placed_eq R dr ⟨_, k⟩
    (place R dr (G.map x.hom) (funFiber R sq x.right)))

end Orthogonal
end Comprehensive

theorem OMA.solution : type_of% @OMA.S_mo_354741.main := by
  constructor
  · intro C T _ _ F
    exact ⟨Comprehensive.Total F, inferInstance, Comprehensive.incl F, Comprehensive.proj F,
      Comprehensive.incl_final F, Comprehensive.proj_discrete F, Comprehensive.incl_proj F⟩
  · intro A B E D _ _ _ _ L R H G lf dr sq
    letI : L.Final := lf
    exact ⟨Comprehensive.filler dr sq.symm,
      ⟨Comprehensive.filler_left dr sq.symm, Comprehensive.filler_right dr sq.symm⟩,
      fun K h => Comprehensive.filler_unique dr sq.symm h.1 h.2⟩
