import OMAStatements.S_mo_365536

/-!
The model uses strictly chosen cones with a condition on representable
functors. Each representable can label its elements so that pairing
encodes the two projections of every chosen pullback. Labellings are
only witnesses. A strict map need not preserve particular labels.

The main application is `strictification`, used by `Model.leftProper`.
The remaining sections construct limits, colimits, the factorizations,
the enriched lifting properties, the comparison and the Cat powers.
-/

open OMA.S_mo_365536

open CategoryTheory CategoryTheory.Limits Filter

noncomputable section

namespace LexModel

universe u v

structure Choices (C : Type u) [SmallCategory C] where
  one : C
  terminal : IsTerminal one
  cone : ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), PullbackCone f g
  limit : ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), IsLimit (cone f g)

structure Labels where
  val : Type u
  unit : val
  pair : val → val → val
  unique : ∀ {a b c d}, pair a b = pair c d → a = c ∧ b = d

namespace Labels

variable {I : Type u} (F : Filter I) (A : I → Labels.{u})

abbrev Space := Quotient (productSetoid F (fun i => (A i).val))

def elem (f : ∀ i, (A i).val) : Space F A := Quotient.mk _ f

lemma elem_eq {f g : ∀ i, (A i).val} :
    elem F A f = elem F A g ↔ ∀ᶠ i in F, f i = g i :=
  ⟨Quotient.exact, @Quotient.sound _ (productSetoid F (fun i => (A i).val)) f g⟩

def combine : Space F A → Space F A → Space F A :=
  Quotient.lift₂ (fun f g => elem F A (fun i => (A i).pair (f i) (g i))) (by
    intro f g f' g' hf hg
    apply (elem_eq F A).2
    change ∀ᶠ i in F, f i = f' i at hf
    change ∀ᶠ i in F, g i = g' i at hg
    exact (hf.and hg).mono fun i h => congrArg₂ (A i).pair h.1 h.2)

def reduced : Labels.{u} where
  val := Space F A
  unit := elem F A (fun i => (A i).unit)
  pair := combine F A
  unique := by
    intro a b c d
    induction a, b using Quotient.inductionOn₂ with
    | _ f g =>
      induction c, d using Quotient.inductionOn₂ with
      | _ h k =>
        intro eq
        have he : ∀ᶠ i in F, (A i).pair (f i) (g i) = (A i).pair (h i) (k i) :=
          (elem_eq F A).1 eq
        exact ⟨(elem_eq F A).2 (he.mono fun i hi => ((A i).unique hi).1),
          (elem_eq F A).2 (he.mono fun i hi => ((A i).unique hi).2)⟩

end Labels

variable {C : Type u} [SmallCategory C]

structure Labelling (D : Choices C) (H : C ⥤ Type u) where
  codes : Labels.{u}
  tag : ∀ X : C, H.obj X → codes.val
  inj : ∀ X, Function.Injective (tag X)
  one : ∀ x, tag D.one x = codes.unit
  pb : ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (x : H.obj (D.cone f g).pt),
    tag _ x = codes.pair (tag X (H.map (D.cone f g).fst x)) (tag Y (H.map (D.cone f g).snd x))

def Admissible (D : Choices C) : Prop :=
  ∀ a : C, Nonempty (Labelling D (coyoneda.obj (Opposite.op a)))

/- Take cones on finite graphs in the category of elements. In the
reduced product, each prescribed triangle holds on an upper tail. -/
namespace Approx

open Classical

abbrev Stage (K : Type u) [SmallCategory K] := Finset (Σ X Y : K, X ⟶ Y)

variable {K : Type u} [SmallCategory K]

def vertices (s : Stage K) : Finset K :=
  s.image (fun e => e.1) ∪ s.image (fun e => e.2.1)

lemma source {s : Stage K} {X Y : K} {f : X ⟶ Y} (h : (⟨X,Y,f⟩ : Σ X Y : K, X ⟶ Y) ∈ s) :
    X ∈ vertices s :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)

lemma target {s : Stage K} {X Y : K} {f : X ⟶ Y} (h : (⟨X,Y,f⟩ : Σ X Y : K, X ⟶ Y) ∈ s) :
    Y ∈ vertices s :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,rfl⟩)

def edges (s : Stage K) :
    Finset (Σ' (X Y : K) (_ : X ∈ vertices s) (_ : Y ∈ vertices s), X ⟶ Y) :=
  s.attach.image fun e => ⟨e.val.1, e.val.2.1, source e.property, target e.property, e.val.2.2⟩

variable [IsCofiltered K]

def base (s : Stage K) := IsCofiltered.inf (vertices s) (edges s)

def leg (s : Stage K) {X : K} (h : X ∈ vertices s) : base s ⟶ X :=
  IsCofiltered.infTo (vertices s) (edges s) h

lemma triangle {s : Stage K} {X Y : K} {f : X ⟶ Y}
    (h : (⟨X,Y,f⟩ : Σ X Y : K, X ⟶ Y) ∈ s) :
    leg s (source h) ≫ f = leg s (target h) :=
  IsCofiltered.infTo_commutes _ _ _ _ (Finset.mem_image.mpr
    ⟨⟨⟨X,Y,f⟩,h⟩, Finset.mem_attach _ _, rfl⟩)

omit [IsCofiltered K] in
lemma eventually_edge {X Y : K} (f : X ⟶ Y) :
    ∀ᶠ s : Stage K in atTop, (⟨X,Y,f⟩ : Σ X Y : K, X ⟶ Y) ∈ s :=
  (eventually_ge_atTop {⟨X,Y,f⟩}).mono fun _ h => h (Finset.mem_singleton_self _)

end Approx

namespace Approx

open Classical

variable {D : Choices C} (hD : Admissible D) (H : C ⥤ Type u) [IsCofiltered H.Elements]

def rep (s : Stage H.Elements) :=
  (hD (base s).1).some

def code (X : C) (x : H.obj X) (s : Stage H.Elements) : (rep hD H s).codes.val :=
  if h : (⟨X,x⟩ : H.Elements) ∈ vertices s then
    (rep hD H s).tag X (leg s h).val
  else (rep hD H s).codes.unit

def algebra : Labels.{u} :=
  Labels.reduced (atTop : Filter (Stage H.Elements)) (fun s => (rep hD H s).codes)

def tag (X : C) (x : H.obj X) : (algebra hD H).val :=
  Labels.elem atTop (fun s => (rep hD H s).codes) (code hD H X x)

lemma injective (X : C) : Function.Injective (tag hD H X) := by
  intro x y e
  have eq : ∀ᶠ s in atTop, code hD H X x s = code hD H X y s :=
    (Labels.elem_eq atTop (fun s => (rep hD H s).codes)).1 e
  let a : H.Elements := ⟨X,x⟩
  let b : H.Elements := ⟨X,y⟩
  obtain ⟨s, hx, hy, he⟩ := ((eventually_edge (𝟙 a)).and
    ((eventually_edge (𝟙 b)).and eq)).exists
  erw [code, dif_pos (source hx), code, dif_pos (source hy)] at he
  have he' : (leg s (source hx)).val = (leg s (source hy)).val :=
    (rep hD H s).inj X he
  exact (leg s (source hx)).property.symm.trans
    ((congrArg (fun f => H.map f (base s).2) he').trans (leg s (source hy)).property)

def extension : Labelling D H where
  codes := algebra hD H
  tag := tag hD H
  inj := injective hD H
  one x := by
    apply (Labels.elem_eq atTop (fun s => (rep hD H s).codes)
      (f := code hD H D.one x) (g := fun s => (rep hD H s).codes.unit)).2
    apply Eventually.of_forall
    intro s
    unfold code
    split
    · exact (rep hD H s).one _
    · rfl
  pb {X Y Z} f g x := by
    let c := D.cone f g
    let a : H.Elements := ⟨c.pt,x⟩
    let b : H.Elements := ⟨X,H.map c.fst x⟩
    let d : H.Elements := ⟨Y,H.map c.snd x⟩
    let p : a ⟶ b := ⟨c.fst,rfl⟩
    let q : a ⟶ d := ⟨c.snd,rfl⟩
    apply (Labels.elem_eq atTop (fun s => (rep hD H s).codes)
      (f := code hD H c.pt x) (g := fun s => (rep hD H s).codes.pair
        (code hD H X b.2 s) (code hD H Y d.2 s))).2
    filter_upwards [eventually_edge p, eventually_edge q] with s hp hq
    erw [code, dif_pos (source hp), code, dif_pos (target hp), code, dif_pos (target hq)]
    have ep : (leg s (source hp)).val ≫ c.fst = (leg s (target hp)).val :=
      congrArg Subtype.val (triangle hp)
    have eq : (leg s (source hp)).val ≫ c.snd = (leg s (target hq)).val :=
      congrArg Subtype.val (triangle hq)
    erw [← ep, ← eq]
    exact (rep hD H s).pb f g _

end Approx

theorem Admissible.labelling {D : Choices C} (hD : Admissible D)
    [HasFiniteLimits C] (H : C ⥤ Type u) [PreservesFiniteLimits H] :
    Nonempty (Labelling D H) := by
  let := H.isCofiltered_elements
  exact ⟨Approx.extension hD H⟩

variable {D : Type u} [SmallCategory D]

structure Strict (A : Choices C) (B : Choices D) (F : C ⥤ D) : Prop where
  one : F.obj A.one = B.one
  pb : ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z),
    F.obj (A.cone f g).pt = (B.cone (F.map f) (F.map g)).pt ∧
    HEq (F.map (A.cone f g).fst) (B.cone (F.map f) (F.map g)).fst ∧
    HEq (F.map (A.cone f g).snd) (B.cone (F.map f) (F.map g)).snd

theorem Choices.finite (A : Choices C) : HasFiniteLimits C := by
  have : HasTerminal C := A.terminal.hasTerminal
  have : ∀ {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) :=
    fun {_ _ _ f g} => ⟨⟨⟨_, A.limit f g⟩⟩⟩
  have : HasPullbacks C := hasPullbacks_of_hasLimit_cospan C
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

namespace Labels

variable (L : Labels.{u}) (S : Type u)

def more : Labels.{u} where
  val := L.val × (List Bool → Option S)
  unit := (L.unit, fun _ => none)
  pair a b := (L.pair a.1 b.1, fun
    | [] => none
    | false :: t => a.2 t
    | true :: t => b.2 t)
  unique := by
    intro a b c d h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨e,f⟩ := L.unique h₁
    exact ⟨Prod.ext e (funext fun t => congrFun h₂ (false :: t)),
      Prod.ext f (funext fun t => congrFun h₂ (true :: t))⟩

def incl (x : L.val) : (more L S).val := (x, fun _ => none)

theorem incl_pair (a b : L.val) :
    incl L S (L.pair a b) = (more L S).pair (incl L S a) (incl L S b) := by
  refine Prod.ext rfl (funext ?_)
  rintro (_ | ⟨(_ | _), _⟩) <;> rfl

def extra (x : S) : (more L S).val := (L.unit, fun _ => some x)

theorem extra_injective : Function.Injective (extra L S) := by
  intro x y h
  exact Option.some.inj (congrFun (congrArg Prod.snd h) [])

end Labels

/- A labelled representative names all arrows into its underlying object.
Quotient by label-preserving isomorphisms before inducing the category
structure. This makes the equality obtained in `rigid` literal. -/
namespace Tagged

variable (L : D → Labels.{u})

structure Rep where
  obj : D
  name : ∀ d, (d ⟶ obj) → (L d).val
  inj : ∀ d, Function.Injective (name d)

def rel (X Y : Rep L) : Prop :=
  ∃ e : X.obj ≅ Y.obj, ∀ d (x : d ⟶ X.obj), Y.name d (x ≫ e.hom) = X.name d x

def relation : Setoid (Rep L) where
  r := rel L
  iseqv := by
    constructor
    · intro X
      exact ⟨Iso.refl _, fun _ _ => by simp⟩
    · rintro X Y ⟨e, he⟩
      refine ⟨e.symm, fun d x => ?_⟩
      simpa using (he d (x ≫ e.inv)).symm
    · rintro X Y Z ⟨e, he⟩ ⟨f, hf⟩
      refine ⟨e.trans f, fun d x => ?_⟩
      simpa using (hf d (x ≫ e.hom)).trans (he d x)

def repObj (X : Quotient (relation L)) : D := X.out.obj

abbrev Target := InducedCategory D (repObj L)

abbrev forget : Target L ⥤ D := inducedFunctor (repObj L)

def mk (X : Rep L) : Target L := Quotient.mk (relation L) X

def pick (X : Target L) : Rep L := Quotient.out (s := relation L) X

theorem pick_rel (X : Rep L) : rel L (pick L (mk L X)) X :=
  @Quotient.exact _ (relation L) _ _ (Quotient.out_eq (Quotient.mk (relation L) X))

def change (X : Rep L) : (forget L).obj (mk L X) ≅ X.obj :=
  (pick_rel L X).choose

def tag (X : Target L) (d : D) : (d ⟶ (forget L).obj X) → (L d).val :=
  (pick L X).name d

theorem tag_mk (X : Rep L) (d : D) (x : d ⟶ (forget L).obj (mk L X)) :
    tag L (mk L X) d x = X.name d (x ≫ (change L X).hom) :=
  ((pick_rel L X).choose_spec d x).symm

theorem rigid {X Y : Target L} (e : X ≅ Y)
    (h : ∀ d (x : d ⟶ (forget L).obj X),
      tag L Y d (x ≫ (forget L).map e.hom) = tag L X d x) :
    ∃ w : X = Y, e.hom = eqToHom w := by
  have r : rel L (pick L X) (pick L Y) := ⟨(forget L).mapIso e, h⟩
  have w : X = Y := by
    have hw := @Quotient.sound _ (relation L) (pick L X) (pick L Y) r
    unfold pick at hw
    rw [Quotient.out_eq, Quotient.out_eq] at hw
    exact hw
  subst Y
  refine ⟨rfl, InducedCategory.hom_ext ?_⟩
  have t := (pick L X).inj _ (h _ (𝟙 _))
  rw [Category.id_comp] at t
  exact t

variable [HasFiniteLimits D]

def topRep : Rep L where
  obj := ⊤_ D
  name d _ := (L d).unit
  inj _ _ _ _ := Subsingleton.elim _ _

def top := mk L (topRep L)

def topTerminal : IsTerminal (top L) :=
  IsTerminal.isTerminalOfObj (forget L) _ (terminalIsTerminal.ofIso (change L (topRep L)).symm)

lemma top_tag (d : D) (x : d ⟶ (forget L).obj (top L)) :
    tag L (top L) d x = (L d).unit :=
  tag_mk L (topRep L) d x

variable {X Y Z : Target L} (f : X ⟶ Z) (g : Y ⟶ Z)

def pullRep : Rep L where
  obj := pullback f.hom g.hom
  name d x := (L d).pair (tag L X d (x ≫ pullback.fst f.hom g.hom))
    (tag L Y d (x ≫ pullback.snd f.hom g.hom))
  inj d x y h := by
    obtain ⟨a,b⟩ := (L d).unique h
    exact pullback.hom_ext ((pick L X).inj d a) ((pick L Y).inj d b)

def left : mk L (pullRep L f g) ⟶ X :=
  InducedCategory.homMk ((change L (pullRep L f g)).hom ≫ pullback.fst f.hom g.hom)

def right : mk L (pullRep L f g) ⟶ Y :=
  InducedCategory.homMk ((change L (pullRep L f g)).hom ≫ pullback.snd f.hom g.hom)

theorem square : left L f g ≫ f = right L f g ≫ g := by
  apply InducedCategory.hom_ext
  change (_ ≫ pullback.fst f.hom g.hom) ≫ f.hom = (_ ≫ pullback.snd f.hom g.hom) ≫ g.hom
  erw [Category.assoc, Category.assoc, pullback.condition]

def pull := PullbackCone.mk (left L f g) (right L f g) (square L f g)

def limiting : IsLimit (pull L f g) := by
  apply isLimitOfIsLimitPullbackConeMap (forget L) (square L f g)
  have h : IsPullback (left L f g).hom (right L f g).hom f.hom g.hom :=
    IsPullback.of_iso_pullback ⟨congrArg InducedCategory.Hom.hom (square L f g)⟩
      (change L (pullRep L f g)) rfl rfl
  exact h.isLimit

theorem pull_tag (d : D) (x : d ⟶ (forget L).obj (pull L f g).pt) :
    tag L (pull L f g).pt d x = (L d).pair
      (tag L X d (x ≫ (pull L f g).fst.hom)) (tag L Y d (x ≫ (pull L f g).snd.hom)) := by
  refine (tag_mk L (pullRep L f g) d x).trans ?_
  change (L d).pair (tag L X d ((x ≫ _) ≫ _)) (tag L Y d ((x ≫ _) ≫ _)) = _
  erw [Category.assoc, Category.assoc]
  rfl

def choices : Choices (Target L) where
  one := top L
  terminal := topTerminal L
  cone := pull L
  limit := limiting L

theorem admissible : Admissible (choices L) := by
  intro a
  refine ⟨⟨L ((forget L).obj a), fun X x => tag L X _ x.hom, ?_, ?_, ?_⟩⟩
  · intro X x y e
    exact InducedCategory.hom_ext ((pick L X).inj _ e)
  · intro x
    exact top_tag L _ _
  · intro X Y Z f g x
    exact pull_tag L f g _ _

lemma eq_heq {B : Type u} [SmallCategory B] {a b c : B} (e : a = b)
    {p : a ⟶ c} {q : b ⟶ c} (h : eqToHom e ≫ q = p) : HEq p q := by
  subst b
  rw [eqToHom_refl, Category.id_comp] at h
  exact heq_of_eq h.symm

theorem top_unique (W : Target L) (ht : IsTerminal W)
    (h : ∀ d (x : d ⟶ (forget L).obj W), tag L W d x = (L d).unit) : W = top L :=
  (rigid L (ht.uniqueUpToIso (topTerminal L))
    (fun d x => (top_tag L d _).trans (h d x).symm)).choose

theorem pull_unique {W : Target L} (p : W ⟶ X) (q : W ⟶ Y)
    (hc : p ≫ f = q ≫ g) (hl : IsLimit (PullbackCone.mk p q hc))
    (h : ∀ d (x : d ⟶ (forget L).obj W), tag L W d x =
      (L d).pair (tag L X d (x ≫ p.hom)) (tag L Y d (x ≫ q.hom))) :
    W = (pull L f g).pt ∧ HEq p (pull L f g).fst ∧ HEq q (pull L f g).snd := by
  let e : W ≅ (pull L f g).pt := hl.conePointUniqueUpToIso (limiting L f g)
  have hp : e.hom ≫ (pull L f g).fst = p :=
    hl.conePointUniqueUpToIso_hom_comp (limiting L f g) WalkingCospan.left
  have hq : e.hom ≫ (pull L f g).snd = q :=
    hl.conePointUniqueUpToIso_hom_comp (limiting L f g) WalkingCospan.right
  have ht : ∀ d (x : d ⟶ (forget L).obj W),
      tag L (pull L f g).pt d (x ≫ (forget L).map e.hom) = tag L W d x := by
    intro d x
    rw [pull_tag, h]
    have a : e.hom.hom ≫ (pull L f g).fst.hom = p.hom :=
      congrArg InducedCategory.Hom.hom hp
    have b : e.hom.hom ≫ (pull L f g).snd.hom = q.hom :=
      congrArg InducedCategory.Hom.hom hq
    erw [Category.assoc, Category.assoc, a, b]
  obtain ⟨w,he⟩ := rigid L e ht
  rw [he] at hp hq
  exact ⟨w, eq_heq w hp, eq_heq w hq⟩

end Tagged

namespace Replacement

variable {A : Choices C} (F : C ⥤ D)
    (H : ∀ d : D, Labelling A (F ⋙ coyoneda.obj (Opposite.op d)))

include H in
def labels (d : D) : Labels.{u} := (H d).codes.more (Σ b : D, d ⟶ b)

def names (X : C) : Tagged.Rep (labels F H) where
  obj := F.obj X
  name d x := (H d).codes.incl _ ((H d).tag X x)
  inj d _ _ h := (H d).inj X (congrArg Prod.fst h)

open Tagged

def component (X : C) := change (labels F H) (names F H X)

def lift : C ⥤ Target (labels F H) where
  obj X := mk _ (names F H X)
  map {X Y} f :=
    InducedCategory.homMk ((component F H X).hom ≫ F.map f ≫ (component F H Y).inv)
  map_id X := by
    apply InducedCategory.hom_ext
    change (component F H X).hom ≫ F.map (𝟙 X) ≫ (component F H X).inv = 𝟙 _
    erw [F.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp {X Y Z} f g := by
    apply InducedCategory.hom_ext
    change (component F H X).hom ≫ F.map (f ≫ g) ≫ (component F H Z).inv =
      ((component F H X).hom ≫ F.map f ≫ (component F H Y).inv) ≫
      ((component F H Y).hom ≫ F.map g ≫ (component F H Z).inv)
    erw [F.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    rfl

def comparison : lift F H ⋙ forget (labels F H) ≅ F :=
  NatIso.ofComponents (component F H) (by
    intro X Y f
    change ((component F H X).hom ≫ F.map f ≫ (component F H Y).inv) ≫
      (component F H Y).hom = (component F H X).hom ≫ F.map f
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

def other (Y : D) : Rep (labels F H) where
  obj := Y
  name d x := (H d).codes.extra _ ⟨Y,x⟩
  inj d x y e := by
    have h : (⟨Y,x⟩ : Σ b : D, d ⟶ b) = ⟨Y,y⟩ := (H d).codes.extra_injective _ e
    exact eq_of_heq (Sigma.mk.inj h).2

instance equivalence : (forget (labels F H)).IsEquivalence where
  essSurj := ⟨fun Y => ⟨mk _ (other F H Y), ⟨change _ _⟩⟩⟩

lemma tag_obj (X : C) (d : D) (x : d ⟶ (lift F H ⋙ forget (labels F H)).obj X) :
    tag (labels F H) ((lift F H).obj X) d x =
      (H d).codes.incl (Σ b : D, d ⟶ b) ((H d).tag X (x ≫ (comparison F H).hom.app X)) :=
  tag_mk _ (names F H X) d x

lemma tag_map {X Y : C} (f : X ⟶ Y) (d : D)
    (x : d ⟶ (lift F H ⋙ forget (labels F H)).obj X) :
    tag (labels F H) ((lift F H).obj Y) d (x ≫ ((lift F H).map f).hom) =
      (H d).codes.incl (Σ b : D, d ⟶ b) ((H d).tag Y ((x ≫ (comparison F H).hom.app X) ≫ F.map f)) := by
  refine (tag_obj F H Y d (x ≫ (lift F H ⋙ forget (labels F H)).map f)).trans ?_
  erw [Category.assoc, (comparison F H).hom.naturality, Category.assoc]

variable [HasFiniteLimits D] [PreservesFiniteLimits F]

theorem strict : Strict A (choices (labels F H)) (lift F H) := by
  have : PreservesFiniteLimits (lift F H ⋙ forget (labels F H)) :=
    preservesFiniteLimits_of_natIso (comparison F H).symm
  have : PreservesFiniteLimits (lift F H) :=
    preservesFiniteLimits_of_reflects_of_preserves _ (forget (labels F H))
  constructor
  · apply top_unique _ _ (A.terminal.isTerminalObj (lift F H))
    intro d x
    refine (tag_obj F H A.one d x).trans ?_
    rw [(H d).one]
    rfl
  · intro X Y Z f g
    let t := A.cone f g
    apply pull_unique (labels F H) _ _ _ _
      (show (lift F H).map t.fst ≫ (lift F H).map f = (lift F H).map t.snd ≫ (lift F H).map g
        by rw [← (lift F H).map_comp, ← (lift F H).map_comp, t.condition])
    · exact isLimitPullbackConeMapOfIsLimit (lift F H) t.condition
        (PullbackCone.mkSelfIsLimit (A.limit f g))
    · intro d x
      refine (tag_obj F H _ d x).trans ?_
      erw [(H d).pb f g, tag_map F H t.fst, tag_map F H t.snd]
      exact (H d).codes.incl_pair _ _ _

end Replacement

theorem strictification {A : Choices C} (hA : Admissible A) [HasFiniteLimits D]
    (F : C ⥤ D) [PreservesFiniteLimits F] :
    ∃ (E : Type u) (_ : SmallCategory E) (B : Choices E) (S : C ⥤ E) (U : E ⥤ D),
      Admissible B ∧ Strict A B S ∧ U.IsEquivalence ∧ Nonempty (S ⋙ U ≅ F) := by
  have := A.finite
  let H := fun d : D => (hA.labelling (F ⋙ coyoneda.obj (Opposite.op d))).some
  let L := Replacement.labels F H
  exact ⟨Tagged.Target L, inferInstance, Tagged.choices L, Replacement.lift F H,
    Tagged.forget L, Tagged.admissible L, Replacement.strict F H,
    Replacement.equivalence F H, ⟨Replacement.comparison F H⟩⟩

lemma map_heq {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (F : C ⥤ D)
    (a : X = X') (b : Y = Y') (h : HEq f g) : HEq (F.map f) (F.map g) := by
  subst X' Y'
  rw [eq_of_heq h]

namespace Strict

variable {A : Choices C} {B : Choices D} {F : C ⥤ D}

lemma id (A : Choices C) : Strict A A (𝟭 C) :=
  ⟨rfl, fun _ _ => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

lemma comp {E : Type u} [SmallCategory E] {T : Choices E} {G : D ⥤ E}
    (h : Strict A B F) (k : Strict B T G) : Strict A T (F ⋙ G) := by
  refine ⟨(congrArg G.obj h.one).trans k.one, ?_⟩
  intro X Y Z f g
  obtain ⟨e,a,b⟩ := h.pb f g
  obtain ⟨e',a',b'⟩ := k.pb (F.map f) (F.map g)
  exact ⟨(congrArg G.obj e).trans e', (map_heq G e rfl a).trans a', (map_heq G e rfl b).trans b'⟩

lemma isLimit_of_same {X Y Z P : D} {f : X ⟶ Z} {g : Y ⟶ Z}
    (t : PullbackCone f g) (l : IsLimit t) {p : P ⟶ X} {q : P ⟶ Y} (w : p ≫ f = q ≫ g)
    (h : P = t.pt ∧ HEq p t.fst ∧ HEq q t.snd) :
    Nonempty (IsLimit (PullbackCone.mk p q w)) := by
  obtain ⟨rfl,a,b⟩ := h
  cases eq_of_heq a
  cases eq_of_heq b
  exact ⟨PullbackCone.mkSelfIsLimit l⟩

lemma lex (h : Strict A B F) : PreservesFiniteLimits F := by
  have := A.finite
  have : PreservesLimit (CategoryTheory.Functor.empty.{0} C) F := by
    apply preservesLimit_of_preserves_limit_cone A.terminal
    exact (isLimitMapConeEmptyConeEquiv F A.one).symm
      (B.terminal.ofIso (eqToIso h.one.symm))
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  have : PreservesLimitsOfShape WalkingCospan F := by
    constructor
    intro J
    let f := J.map WalkingCospan.Hom.inl
    let g := J.map WalkingCospan.Hom.inr
    have : PreservesLimit (cospan f g) F := by
      apply preservesLimit_of_preserves_limit_cone (A.limit f g)
      refine (PullbackCone.isLimitMapConeEquiv (A.cone f g) F).symm ?_
      exact (isLimit_of_same _ (B.limit _ _) _ (h.pb f g)).some
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan J).symm
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks F

end Strict

structure Model where
  obj : Type u
  [cat : SmallCategory obj]
  limits : Choices obj
  good : Admissible limits

namespace Model

instance (A : Model.{u}) : SmallCategory A.obj := A.cat

instance : CoeSort Model.{u} (Type u) := ⟨obj⟩

instance (A : Model) : HasFiniteLimits A := A.limits.finite

structure Map (A B : Model.{u}) where
  fn : A ⥤ B
  strict : Strict A.limits B.limits fn

theorem Map.ext {A B : Model.{u}} {f g : Map A B} (h : f.fn = g.fn) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : CategoryStruct Model.{u} where
  Hom := Map
  id A := ⟨𝟭 A, Strict.id _⟩
  comp f g := ⟨f.fn ⋙ g.fn, f.strict.comp g.strict⟩

variable {A B : Model.{u}}

theorem ext {f g : A ⟶ B} (h : f.fn = g.fn) : f = g := Map.ext h

instance (f : A ⟶ B) : PreservesFiniteLimits f.fn := f.strict.lex

instance localCategory (A B : Model.{u}) : SmallCategory (A ⟶ B) where
  Hom f g := f.fn ⟶ g.fn
  id f := 𝟙 f.fn
  comp a b := (show _ ⟶ _ from a) ≫ b
  id_comp := by intros; apply Category.id_comp
  comp_id := by intros; apply Category.comp_id
  assoc := by intros; apply Category.assoc

instance : Bicategory.{u,u} Model.{u} where
  whiskerLeft {_ _ _} f {_ _} η := CategoryTheory.Functor.whiskerLeft f.fn η
  whiskerRight η f := CategoryTheory.Functor.whiskerRight η f.fn
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp {_ _ _} _ {_ _ _} _ _ := rfl
  id_whiskerLeft η := by erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; rfl
  comp_whiskerLeft {_ _ _ _} _ _ {_ _} η := by
    erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; rfl
  id_whiskerRight f g := by apply NatTrans.ext; funext X; exact g.fn.map_id _
  comp_whiskerRight _ _ i := by apply NatTrans.ext; funext X; exact i.fn.map_comp _ _
  whiskerRight_id η := by erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; rfl
  whiskerRight_comp η _ _ := by erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; rfl
  whisker_assoc {_ _ _ _} _ {_ _} _ _ := by
    erw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; rfl
  whisker_exchange η θ := by apply NatTrans.ext; funext X; exact (θ.naturality (η.app X)).symm
  pentagon f g h i := by
    have e : CategoryTheory.Functor.whiskerRight (𝟙 ((f ≫ g) ≫ h).fn) i.fn = 𝟙 _ := by
      apply NatTrans.ext; funext X; exact i.fn.map_id _
    simp only [Iso.refl_hom]
    erw [Category.id_comp, e, Category.id_comp]
  triangle f g := by
    erw [Iso.refl_hom, Iso.refl_hom, Iso.refl_hom, Category.id_comp]
    apply NatTrans.ext; funext X; exact (g.fn.map_id _).symm

instance : Bicategory.Strict Model.{u} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end Model

def Labels.prod {I : Type u} (L : I → Labels.{u}) : Labels.{u} where
  val := ∀ i, (L i).val
  pair a b i := (L i).pair (a i) (b i)
  unit i := (L i).unit
  unique h := ⟨funext fun i => ((L i).unique (congrFun h i)).1,
               funext fun i => ((L i).unique (congrFun h i)).2⟩

lemma Strict.tag_one {A : Choices C} {B : Choices D} {F : C ⥤ D}
    (h : Strict A B F) (a : C) (l : Labelling B (coyoneda.obj (Opposite.op (F.obj a))))
    (x : a ⟶ A.one) : l.tag _ (F.map x) = l.codes.unit := by
  have aux : ∀ X : D, X = B.one → ∀ y : F.obj a ⟶ X, l.tag X y = l.codes.unit := by
    rintro X rfl y
    exact l.one y
  exact aux _ h.one _

lemma Strict.tag_pb {A : Choices C} {B : Choices D} {F : C ⥤ D}
    (h : Strict A B F) (a : C) (l : Labelling B (coyoneda.obj (Opposite.op (F.obj a))))
    {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (x : a ⟶ (A.cone f g).pt) :
    l.tag _ (F.map x) = l.codes.pair (l.tag _ (F.map (x ≫ (A.cone f g).fst)))
      (l.tag _ (F.map (x ≫ (A.cone f g).snd))) := by
  let t := B.cone (F.map f) (F.map g)
  have aux : ∀ (P : D) (p : P ⟶ F.obj X) (q : P ⟶ F.obj Y),
      P = t.pt ∧ HEq p t.fst ∧ HEq q t.snd →
      ∀ z : F.obj a ⟶ P, l.tag P z = l.codes.pair (l.tag _ (z ≫ p)) (l.tag _ (z ≫ q)) := by
    rintro P p q ⟨rfl,hp,hq⟩ z
    rw [eq_of_heq hp, eq_of_heq hq]
    exact l.pb _ _ z
  rw [F.map_comp, F.map_comp]
  exact aux _ _ _ (h.pb f g) _

lemma jointly {I : Type u} (A : Choices C) (B : I → Model.{u}) (F : ∀ i, C ⥤ B i)
    (s : ∀ i, Strict A (B i).limits (F i))
    (inj : ∀ {X Y : C} (f g : X ⟶ Y), (∀ i, (F i).map f = (F i).map g) → f = g) :
    Admissible A := by
  intro a
  let l := fun i => ((B i).good ((F i).obj a)).some
  refine ⟨⟨Labels.prod (fun i => (l i).codes), fun X x i => (l i).tag _ ((F i).map x),
    ?_, fun x => funext fun i => (s i).tag_one a (l i) x,
    fun f g x => funext fun i => (s i).tag_pb a (l i) f g x⟩⟩
  intro X x y h
  exact inj x y fun i => (l i).inj _ (congrFun h i)

lemma goodOfFaithful (A : Choices C) (B : Model.{u}) (F : C ⥤ B) (s : Strict A B.limits F)
    [F.Faithful] : Admissible A :=
  jointly (I := PUnit.{u+1}) A (fun _ => B) (fun _ => F) (fun _ => s)
    (fun _ _ h => F.map_injective (h .unit))

/- The categorical pullback of two lex functors has componentwise choices.
If the second functor is an equivalence, the first projection is a trivial
fibration. This construction also encodes isomorphisms on pushouts. -/
namespace SpanIso

open CategoricalPullback

variable {A B : Model.{u}} (F : A ⥤ D) (G : B ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]

def top : F ⊡ G :=
  ⟨A.limits.one, B.limits.one,
    (A.limits.terminal.isTerminalObj F).uniqueUpToIso (B.limits.terminal.isTerminalObj G)⟩

def terminal : IsTerminal (top F G) := by
  refine IsTerminal.ofUniqueHom (fun a => ⟨A.limits.terminal.from a.fst,
      B.limits.terminal.from a.snd, (B.limits.terminal.isTerminalObj G).hom_ext _ _⟩) ?_
  intro a m
  exact hom_ext (A.limits.terminal.hom_ext _ _) (B.limits.terminal.hom_ext _ _)

variable {F G} {X Y Z : F ⊡ G} (f : X ⟶ Z) (g : Y ⟶ Z)

abbrev lcone := A.limits.cone f.fst g.fst
abbrev rcone := B.limits.cone f.snd g.snd

lemma maps_pb {H : C ⥤ D} [PreservesFiniteLimits H] (T : Choices C)
    {x y z : C} (p : x ⟶ z) (q : y ⟶ z) :
    IsPullback (H.map (T.cone p q).fst) (H.map (T.cone p q).snd) (H.map p) (H.map q) :=
  IsPullback.of_isLimit (isLimitPullbackConeMapOfIsLimit H (T.cone p q).condition
    (PullbackCone.mkSelfIsLimit (T.limit p q)))

omit [PreservesFiniteLimits G] in
theorem transported :
    IsPullback (F.map (lcone f g).fst ≫ X.iso.hom) (F.map (lcone f g).snd ≫ Y.iso.hom)
      (G.map f.snd) (G.map g.snd) :=
  (maps_pb A.limits f.fst g.fst).of_iso (Iso.refl _) X.iso Y.iso Z.iso
    (by simp) (by simp) f.w g.w

def apex : F ⊡ G :=
  ⟨(lcone f g).pt, (rcone f g).pt,
    (transported f g).isoIsPullback _ _ (maps_pb B.limits f.snd g.snd)⟩

def fst : apex f g ⟶ X :=
  ⟨(lcone f g).fst, (rcone f g).fst,
    ((transported f g).isoIsPullback_hom_fst _ _ (maps_pb B.limits f.snd g.snd)).symm⟩

def snd : apex f g ⟶ Y :=
  ⟨(lcone f g).snd, (rcone f g).snd,
    ((transported f g).isoIsPullback_hom_snd _ _ (maps_pb B.limits f.snd g.snd)).symm⟩

def cone := PullbackCone.mk (fst f g) (snd f g)
  (show fst f g ≫ f = snd f g ≫ g from hom_ext (lcone f g).condition (rcone f g).condition)

lemma lift_eq {W : F ⊡ G} {p : W.fst ⟶ (apex f g).fst} {q : W.snd ⟶ (apex f g).snd}
    {a : W ⟶ X} {b : W ⟶ Y} (h : p ≫ (fst f g).fst = a.fst)
    (k : p ≫ (snd f g).fst = b.fst) (h' : q ≫ (fst f g).snd = a.snd)
    (k' : q ≫ (snd f g).snd = b.snd) :
    F.map p ≫ (apex f g).iso.hom = W.iso.hom ≫ G.map q := by
  apply (maps_pb B.limits f.snd g.snd).hom_ext
  · change _ ≫ G.map (fst f g).snd = _ ≫ G.map (fst f g).snd
    rw [Category.assoc, ← (fst f g).w, ← Category.assoc, ← F.map_comp, h,
      Category.assoc, ← G.map_comp, h', a.w]
  · change _ ≫ G.map (snd f g).snd = _ ≫ G.map (snd f g).snd
    rw [Category.assoc, ← (snd f g).w, ← Category.assoc, ← F.map_comp, k,
      Category.assoc, ← G.map_comp, k', b.w]

def limiting : IsLimit (cone f g) := by
  refine PullbackCone.isLimitAux' _ (fun s => ?_)
  let P := A.limits.limit f.fst g.fst
  let Q := B.limits.limit f.snd g.snd
  obtain ⟨p, hp, kp⟩ := PullbackCone.IsLimit.lift' P s.fst.fst s.snd.fst
    (congrArg Hom.fst s.condition)
  obtain ⟨q, hq, kq⟩ := PullbackCone.IsLimit.lift' Q s.fst.snd s.snd.snd
    (congrArg Hom.snd s.condition)
  refine ⟨⟨p,q,lift_eq f g (a := s.fst) (b := s.snd) hp kp hq kq⟩,
    hom_ext hp hq, hom_ext kp kq, ?_⟩
  intro m hm km
  exact hom_ext (PullbackCone.IsLimit.hom_ext P
      ((congrArg Hom.fst hm).trans hp.symm) ((congrArg Hom.fst km).trans kp.symm))
    (PullbackCone.IsLimit.hom_ext Q
      ((congrArg Hom.snd hm).trans hq.symm) ((congrArg Hom.snd km).trans kq.symm))

variable (F G)

def choices : Choices (F ⊡ G) where
  one := top F G
  terminal := terminal F G
  cone := cone
  limit := limiting

theorem strict₁ : Strict (choices F G) A.limits (π₁ F G) :=
  ⟨rfl, fun _ _ => ⟨rfl,HEq.rfl,HEq.rfl⟩⟩

theorem strict₂ : Strict (choices F G) B.limits (π₂ F G) :=
  ⟨rfl, fun _ _ => ⟨rfl,HEq.rfl,HEq.rfl⟩⟩

def model : Model.{u} where
  obj := F ⊡ G
  limits := choices F G
  good := by
    let E : ULift.{u} Bool → Model.{u} := fun b => if b.down then A else B
    let J : ∀ b : ULift.{u} Bool, F ⊡ G ⥤ E b := fun b =>
      match b with
      | ⟨true⟩ => π₁ F G
      | ⟨false⟩ => π₂ F G
    apply jointly _ E J
    · rintro ⟨_|_⟩
      · exact strict₂ F G
      · exact strict₁ F G
    · intro x y a b h
      exact hom_ext (h ⟨true⟩) (h ⟨false⟩)

def first : model F G ⟶ A := ⟨π₁ F G, strict₁ F G⟩
def second : model F G ⟶ B := ⟨π₂ F G, strict₂ F G⟩

def comparison : (first F G).fn ⋙ F ≅ (second F G).fn ⋙ G :=
  NatIso.ofComponents (fun (x : F ⊡ G) => x.iso) (fun f => f.w)

theorem ff [G.Full] [G.Faithful] : (first F G).fn.Full ∧ (first F G).fn.Faithful := by
  change (π₁ F G).Full ∧ (π₁ F G).Faithful
  constructor
  · constructor
    intro x y a
    refine ⟨⟨a, G.preimage (x.iso.inv ≫ F.map a ≫ y.iso.hom), ?_⟩, rfl⟩
    rw [G.map_preimage, Iso.hom_inv_id_assoc]
    rfl
  · constructor
    intro x y a b h
    apply hom_ext h
    apply G.map_injective
    rw [← cancel_epi x.iso.hom, ← a.w, ← b.w]
    exact congrArg (fun p => F.map p ≫ y.iso.hom) h

theorem surj [G.EssSurj] : Function.Surjective (first F G).fn.obj := by
  intro a
  exact ⟨(⟨a,_,(G.objObjPreimageIso (F.obj a)).symm⟩ : F ⊡ G), rfl⟩

variable {F G}

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
lemma obj_ext {U V : F ⊡ G} (a : U.fst = V.fst) (b : U.snd = V.snd)
    (e : HEq U.iso.hom V.iso.hom) : U = V := by
  rcases U with ⟨u,v,i⟩
  rcases V with ⟨u',v',j⟩
  change u = u' at a
  change v = v' at b
  subst u' v'
  rw [show i = j from Iso.ext (eq_of_heq e)]

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
lemma hom_heq {U V U' V' : F ⊡ G} {p : U ⟶ U'} {q : V ⟶ V'} (w : U = V) (t : U' = V')
    (a : HEq p.fst q.fst) (b : HEq p.snd q.snd) : HEq p q := by
  subst V V'
  exact heq_of_eq (hom_ext (eq_of_heq a) (eq_of_heq b))

lemma terminal_unique {W : F ⊡ G}
    (a : W.fst = A.limits.one) (b : W.snd = B.limits.one) : W = top F G := by
  refine obj_ext a b ?_
  rcases W with ⟨x,y,e⟩
  change x = _ at a
  change y = _ at b
  subst x y
  exact heq_of_eq ((B.limits.terminal.isTerminalObj G).hom_ext _ _)

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
lemma cone_unique {W V : F ⊡ G} {p : W ⟶ X} {q : W ⟶ Y}
    {p' : V ⟶ X} {q' : V ⟶ Y}
    (h : ∀ {R : D} (a b : R ⟶ G.obj V.snd),
      a ≫ G.map p'.snd = b ≫ G.map p'.snd → a ≫ G.map q'.snd = b ≫ G.map q'.snd → a = b)
    (a : W.fst = V.fst) (b : W.snd = V.snd)
    (c : HEq p.fst p'.fst) (d : HEq p.snd p'.snd)
    (i : HEq q.fst q'.fst) (j : HEq q.snd q'.snd) : W = V := by
  rcases W with ⟨x,y,e⟩
  rcases V with ⟨x',y',e'⟩
  change x = x' at a
  change y = y' at b
  subst x' y'
  refine obj_ext rfl rfl (heq_of_eq (h _ _ ?_ ?_))
  · erw [← eq_of_heq d, ← p.w, eq_of_heq c, p'.w, eq_of_heq d]
  · erw [← eq_of_heq j, ← q.w, eq_of_heq i, q'.w, eq_of_heq j]

theorem detect {T : Choices C} (U : C ⥤ F ⊡ G)
    (a : Strict T A.limits (U ⋙ π₁ F G)) (b : Strict T B.limits (U ⋙ π₂ F G)) :
    Strict T (choices F G) U := by
  refine ⟨terminal_unique a.one b.one, ?_⟩
  intro x y z p q
  obtain ⟨u,h,k⟩ := a.pb p q
  obtain ⟨v,h',k'⟩ := b.pb p q
  have e : U.obj (T.cone p q).pt = (cone (U.map p) (U.map q)).pt :=
    cone_unique (p := U.map (T.cone p q).fst) (q := U.map (T.cone p q).snd)
      (p' := fst (U.map p) (U.map q)) (q' := snd (U.map p) (U.map q))
      (fun _ _ => (maps_pb B.limits (U.map p).snd (U.map q).snd).hom_ext)
      u v h h' k k'
  exact ⟨e, hom_heq e rfl h h', hom_heq e rfl k k'⟩

variable {S : Model.{u}}

def lift (a : S ⟶ A) (b : S ⟶ B) (e : a.fn ⋙ F ≅ b.fn ⋙ G) : S ⟶ model F G :=
  let U : S ⥤ F ⊡ G := {
    obj x := ⟨a.fn.obj x, b.fn.obj x, e.app x⟩
    map f := ⟨a.fn.map f, b.fn.map f, e.hom.naturality f⟩
    map_id x := hom_ext (a.fn.map_id x) (b.fn.map_id x)
    map_comp f g := hom_ext (a.fn.map_comp f g) (b.fn.map_comp f g) }
  ⟨U, detect U a.strict b.strict⟩

end SpanIso

namespace Model

open SpanIso

variable {A B E P X Y : Model.{u}}

def Triv (p : X ⟶ Y) : Prop :=
  p.fn.Full ∧ p.fn.Faithful ∧ Function.Surjective p.fn.obj

def Cof (i : A ⟶ B) : Prop :=
  ∀ ⦃X Y : Model.{u}⦄ (p : X ⟶ Y), Triv p → HasLiftingProperty i p

theorem triv_first (F : A ⥤ D) (G : B ⥤ D) [PreservesFiniteLimits F] [G.IsEquivalence] :
    Triv (first F G) :=
  ⟨(ff F G).1, (ff F G).2, surj F G⟩

lemma fn_eq {a b : A ⟶ B} (h : a = b) : a.fn = b.fn :=
  congrArg Map.fn h

theorem relative (i : A ⟶ B) (hi : Cof i) (a : A ⟶ X) (F : B ⥤ D)
    (G : X ⥤ D) [PreservesFiniteLimits F] [G.IsEquivalence] (e : i.fn ⋙ F ≅ a.fn ⋙ G) :
    ∃ k : B ⟶ X, i ≫ k = a ∧ Nonempty (F ≅ k.fn ⋙ G) := by
  let s := SpanIso.lift i a e
  have sq : CommSq s i (first F G) (𝟙 B) := ⟨rfl⟩
  have := hi _ (triv_first F G)
  let k := sq.lift ≫ second F G
  refine ⟨k, ?_, ?_⟩
  · change (i ≫ sq.lift) ≫ second F G = a
    rw [sq.fac_left]
    rfl
  · have t : (sq.lift ≫ first F G).fn ⋙ F = F :=
      congrArg (fun b : B ⟶ B => b.fn ⋙ F) sq.fac_right
    exact ⟨(eqToIso t.symm).trans
      (CategoryTheory.Functor.isoWhiskerLeft sq.lift.fn (comparison F G))⟩

section Extend

variable (R T : P ⥤ D) [PreservesFiniteLimits R] [PreservesFiniteLimits T]

def isoData (a : A ⟶ P) := a.fn ⋙ R ≅ a.fn ⋙ T

def isoMap (a : A ⟶ P) (e : isoData R T a) : A ⟶ model R T :=
  SpanIso.lift a a e

def restrictIso (a : B ⟶ P) (i : A ⟶ B) (e : isoData R T a) :
    isoData R T (i ≫ a) :=
  CategoryTheory.Functor.isoWhiskerLeft i.fn e

lemma descendIso (w : A ⟶ E) [w.fn.IsEquivalence] (k : E ⟶ P)
    (a : A ⟶ P) (h : a = w ≫ k) (e : isoData R T a) :
    ∃ b : isoData R T k, isoMap R T a e = w ≫ isoMap R T k b := by
  subst a
  let J := (CategoryTheory.Functor.whiskeringLeft A.obj E.obj D).obj w.fn
  let L : isoData R T k ≃ isoData R T (w ≫ k) :=
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful J).isoEquiv
      (X := k.fn ⋙ R) (Y := k.fn ⋙ T)
  obtain ⟨b,rfl⟩ := L.surjective e
  exact ⟨b,rfl⟩

theorem extend {i : A ⟶ B} {w : A ⟶ E} {j : B ⟶ P} {k : E ⟶ P}
    (s : IsPushout i w j k) [w.fn.IsEquivalence] (e : j.fn ⋙ R ≅ j.fn ⋙ T) :
    Nonempty (R ≅ T) := by
  obtain ⟨b,hb⟩ := descendIso R T w k _ s.w (restrictIso R T j i e)
  have eq : i ≫ isoMap R T j e = w ≫ isoMap R T k b := hb
  obtain ⟨m,hm,hn⟩ := s.exists_desc _ _ eq
  have hl : m ≫ first R T = 𝟙 P := by
    apply s.hom_ext
    · rw [← Category.assoc, hm]; rfl
    · rw [← Category.assoc, hn]; rfl
  have hr : m ≫ second R T = 𝟙 P := by
    apply s.hom_ext
    · rw [← Category.assoc, hm]; rfl
    · rw [← Category.assoc, hn]; rfl
  have el : (m ≫ first R T).fn ⋙ R = R := congrArg (fun b : P ⟶ P => b.fn ⋙ R) hl
  have er : (m ≫ second R T).fn ⋙ T = T := congrArg (fun b : P ⟶ P => b.fn ⋙ T) hr
  exact ⟨(eqToIso el.symm).trans
    ((CategoryTheory.Functor.isoWhiskerLeft m.fn (comparison R T)).trans (eqToIso er))⟩

end Extend

lemma lex_comp (a : P ⟶ X) (u : X ⥤ B) [u.IsEquivalence] :
    PreservesFiniteLimits (a.fn ⋙ u) := by infer_instance

/- Strictify a quasi-inverse followed by the cofibration. Relative
lifting gives a compatible map on the other leg. Descending the pair
gives one inverse law, and extending an isomorphism gives the other. -/
theorem leftProper {i : A ⟶ B} {w : A ⟶ E} {j : B ⟶ P} {k : E ⟶ P}
    (s : IsPushout i w j k) (hi : Cof i) (hw : w.fn.IsEquivalence) :
    j.fn.IsEquivalence := by
  let r := w.fn.asEquivalence
  obtain ⟨D',c,L,S,U,hL,hS,hU,⟨e⟩⟩ := strictification E.good (r.inverse ⋙ i.fn)
  let Z : Model.{u} := ⟨D',L,hL⟩
  let a : E ⟶ Z := ⟨S,hS⟩
  let t : i.fn ⋙ 𝟭 B ≅ (w ≫ a).fn ⋙ U :=
    (CategoryTheory.Functor.isoWhiskerRight r.unitIso i.fn).trans
      (CategoryTheory.Functor.isoWhiskerLeft w.fn e.symm)
  obtain ⟨v,hv,⟨ev⟩⟩ := relative i hi (w ≫ a) (𝟭 B) U t
  obtain ⟨q,hq,_⟩ := s.exists_desc v a hv
  let d : P ⥤ B := q.fn ⋙ U
  have eu : 𝟭 B ≅ j.fn ⋙ d := ev.trans (eqToIso
    (congrArg (fun b : B ⟶ Z => b.fn ⋙ U) hq.symm))
  have : PreservesFiniteLimits d := @lex_comp _ _ _ q U hU
  obtain ⟨ec⟩ := extend (d ⋙ j.fn) (𝟭 P) s
    (CategoryTheory.Functor.isoWhiskerRight eu.symm j.fn)
  exact CategoryTheory.Functor.IsEquivalence.mk' d eu ec

end Model

lemma heq_hom {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (a : X = X') (b : Y = Y') :
    HEq f g ↔ f ≫ eqToHom b = eqToHom a ≫ g := by
  subst X' Y'
  simp

namespace Strict

variable {A : Choices C} {B : Choices D} {F : C ⥤ D}

lemma compare {X Y Z : C} {X' Y' Z' : D} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (s : Strict A B F) (a : F.obj X = X') (b : F.obj Y = Y') (c : F.obj Z = Z')
    (d : HEq (F.map f) f') (e : HEq (F.map g) g') :
    F.obj (A.cone f g).pt = (B.cone f' g').pt ∧
    HEq (F.map (A.cone f g).fst) (B.cone f' g').fst ∧
    HEq (F.map (A.cone f g).snd) (B.cone f' g').snd := by
  subst X' Y' Z'
  rw [← eq_of_heq d, ← eq_of_heq e]
  exact s.pb f g

lemma detect {I : Type v} (T : Choices C) (V : I → Model.{u}) (P : ∀ i, C ⥤ V i)
    (p : ∀ i, Strict T (V i).limits (P i))
    (obj : ∀ {X Y : C}, (∀ i, (P i).obj X = (P i).obj Y) → X = Y)
    (mor : ∀ {X Y : C} (f g : X ⟶ Y), (∀ i, (P i).map f = (P i).map g) → f = g)
    {S : Choices D} (U : D ⥤ C) (h : ∀ i, Strict S (V i).limits (U ⋙ P i)) :
    Strict S T U := by
  have mm : ∀ {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z},
      X = Y → (∀ i, HEq ((P i).map f) ((P i).map g)) → HEq f g := by
    rintro X Y Z f g rfl t
    exact heq_of_eq (mor f g fun i => eq_of_heq (t i))
  constructor
  · exact obj fun i => (h i).one.trans (p i).one.symm
  · intro X Y Z f g
    have e : U.obj (S.cone f g).pt = (T.cone (U.map f) (U.map g)).pt :=
      obj fun i => ((h i).pb f g).1.trans ((p i).pb (U.map f) (U.map g)).1.symm
    exact ⟨e, mm e (fun i => ((h i).pb f g).2.1.trans ((p i).pb (U.map f) (U.map g)).2.1.symm),
      mm e (fun i => ((h i).pb f g).2.2.trans ((p i).pb (U.map f) (U.map g)).2.2.symm)⟩

end Strict

namespace Diagram

variable {J : Type u} [SmallCategory J] (F : J ⥤ Model.{u})

structure Pt where
  atObj : ∀ j, F.obj j
  ok : ∀ {j k} (f : j ⟶ k), (F.map f).fn.obj (atObj j) = atObj k

variable {F}

lemma obj_ext {X Y : Pt F} (h : ∀ j, X.atObj j = Y.atObj j) : X = Y :=
  match X, Y, funext h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

structure Arrow (X Y : Pt F) where
  val : ∀ j, X.atObj j ⟶ Y.atObj j
  ok : ∀ {j k} (e : j ⟶ k), HEq ((F.map e).fn.map (val j)) (val k)

lemma Arrow.ext {X Y : Pt F} {f g : Arrow X Y} (h : f.val = g.val) : f = g :=
  match f, g, h with
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

lemma comp_ok {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (a : X = X') (b : Y = Y') (c : Z = Z') (d : HEq f f') (e : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst X' Y' Z'
  rw [eq_of_heq d, eq_of_heq e]

lemma id_ok {X Y : C} (a : X = Y) : HEq (𝟙 X) (𝟙 Y) := by subst Y; rfl

instance : SmallCategory (Pt F) where
  Hom := Arrow
  id X := ⟨fun _ => 𝟙 _, fun e =>
    (heq_of_eq ((F.map e).fn.map_id _)).trans (id_ok (X.ok e))⟩
  comp {X Y Z} f g := ⟨fun j => f.val j ≫ g.val j, fun e =>
    (heq_of_eq ((F.map e).fn.map_comp _ _)).trans
      (comp_ok (X.ok e) (Y.ok e) (Z.ok e) (f.ok e) (g.ok e))⟩
  id_comp _ := Arrow.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Arrow.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Arrow.ext (funext fun _ => Category.assoc _ _ _)

variable (F)

def atIndex (j : J) : Pt F ⥤ F.obj j where
  obj X := X.atObj j
  map f := f.val j

def top : Pt F :=
  ⟨fun j => (F.obj j).limits.one, fun f => (F.map f).strict.one⟩

variable {F}

lemma terminal_heq {T X Y : C} (t : IsTerminal T) {a : X ⟶ T} {b : Y ⟶ T}
    (h : X = Y) : HEq a b := by
  subst Y
  exact heq_of_eq (t.hom_ext _ _)

def terminal (F : J ⥤ Model.{u}) : IsTerminal (top F) := by
  refine IsTerminal.ofUniqueHom (fun X => ⟨fun j => (F.obj j).limits.terminal.from _, ?_⟩) ?_
  · intro j k e
    apply (heq_hom (X.ok e) ((top F).ok e)).2
    exact (F.obj k).limits.terminal.hom_ext _ _
  · intro X f
    exact Arrow.ext (funext fun j => (F.obj j).limits.terminal.hom_ext _ _)

variable {X Y Z : Pt F} (f : X ⟶ Z) (g : Y ⟶ Z)

abbrev pc (j : J) := (F.obj j).limits.cone (f.val j) (g.val j)

def apex : Pt F :=
  ⟨fun j => (pc f g j).pt, fun e =>
    ((F.map e).strict.compare (X.ok e) (Y.ok e) (Z.ok e) (f.ok e) (g.ok e)).1⟩

def fst : apex f g ⟶ X :=
  ⟨fun j => (pc f g j).fst, fun e =>
    ((F.map e).strict.compare (X.ok e) (Y.ok e) (Z.ok e) (f.ok e) (g.ok e)).2.1⟩

def snd : apex f g ⟶ Y :=
  ⟨fun j => (pc f g j).snd, fun e =>
    ((F.map e).strict.compare (X.ok e) (Y.ok e) (Z.ok e) (f.ok e) (g.ok e)).2.2⟩

def cone := PullbackCone.mk (fst f g) (snd f g)
  (show fst f g ≫ f = snd f g ≫ g from Arrow.ext (funext fun j => (pc f g j).condition))

lemma leg_eq {W : Pt F} {q : W ⟶ X} {V : Pt F} {p : V ⟶ X}
    (m : ∀ j, W.atObj j ⟶ V.atObj j) (h : ∀ j, m j ≫ p.val j = q.val j)
    {j k : J} (e : j ⟶ k) :
    ((F.map e).fn.map (m j) ≫ eqToHom (V.ok e)) ≫ p.val k =
      (eqToHom (W.ok e) ≫ m k) ≫ p.val k := by
  rw [Category.assoc, Category.assoc, h, ← (heq_hom (V.ok e) (X.ok e)).mp (p.ok e),
    ← Category.assoc, ← (F.map e).fn.map_comp, h, (heq_hom (W.ok e) (X.ok e)).mp (q.ok e)]

def limiting : IsLimit (cone f g) := by
  refine PullbackCone.isLimitAux' _ fun s => ?_
  let P := fun j => (F.obj j).limits.limit (f.val j) (g.val j)
  have w (j) : s.fst.val j ≫ f.val j = s.snd.val j ≫ g.val j :=
    congrArg (fun h : s.pt ⟶ Z => h.val j) s.condition
  let m := fun j => PullbackCone.IsLimit.lift (P j) _ _ (w j)
  have h (j) : m j ≫ (fst f g).val j = s.fst.val j :=
    PullbackCone.IsLimit.lift_fst (P j) _ _ (w j)
  have k (j) : m j ≫ (snd f g).val j = s.snd.val j :=
    PullbackCone.IsLimit.lift_snd (P j) _ _ (w j)
  have ok : ∀ {j k : J} (e : j ⟶ k), HEq ((F.map e).fn.map (m j)) (m k) := by
    intro j l e
    apply (heq_hom (s.pt.ok e) ((apex f g).ok e)).2
    exact PullbackCone.IsLimit.hom_ext (P l)
      (leg_eq (q := s.fst) (p := fst f g) m h e) (leg_eq (q := s.snd) (p := snd f g) m k e)
  refine ⟨⟨m,ok⟩, Arrow.ext (funext h), Arrow.ext (funext k), ?_⟩
  intro n a b
  exact Arrow.ext (funext fun j => PullbackCone.IsLimit.hom_ext (P j)
    ((congrArg (fun v : s.pt ⟶ X => v.val j) a).trans (h j).symm)
    ((congrArg (fun v : s.pt ⟶ Y => v.val j) b).trans (k j).symm))

variable (F)

def choices : Choices (Pt F) where
  one := top F
  terminal := terminal F
  cone := cone
  limit := limiting

lemma strict (j : J) : Strict (choices F) (F.obj j).limits (atIndex F j) :=
  ⟨rfl, fun _ _ => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

def model : Model.{u} where
  obj := Pt F
  limits := choices F
  good := jointly _ F.obj (atIndex F) (strict F) (fun _ _ h => Arrow.ext (funext h))

def proj (j : J) : model F ⟶ F.obj j := ⟨atIndex F j, strict F j⟩

def coneOf : Cone F where
  pt := model F
  π :=
    { app := proj F
      naturality := by
        intro i j e
        symm
        exact Model.ext (CategoryTheory.Functor.hext (fun X => X.ok e) (fun _ _ f => f.ok e)) }

end Diagram

lemma fn_obj_eq {F G : C ⥤ D} (e : F = G) (X : C) : F.obj X = G.obj X := by subst G; rfl

lemma fn_map_heq {F G : C ⥤ D} (e : F = G) {X Y : C} (f : X ⟶ Y) :
    HEq (F.map f) (G.map f) := by subst G; rfl

namespace Diagram

variable {J : Type u} [SmallCategory J] {F : J ⥤ Model.{u}}

def lift (s : Cone F) : s.pt ⟶ model F := by
  let U : s.pt ⥤ Pt F := {
    obj X := ⟨fun j => (s.π.app j).fn.obj X, fun e => fn_obj_eq (Model.fn_eq (s.w e)) X⟩
    map f := ⟨fun j => (s.π.app j).fn.map f, fun e => fn_map_heq (Model.fn_eq (s.w e)) f⟩
    map_id X := Arrow.ext (funext fun j => (s.π.app j).fn.map_id X)
    map_comp f g := Arrow.ext (funext fun j => (s.π.app j).fn.map_comp f g) }
  exact ⟨U, Strict.detect _ F.obj (atIndex F) (strict F) (fun h => obj_ext h)
    (fun _ _ h => Arrow.ext (funext h)) U (fun j => (s.π.app j).strict)⟩

lemma arrow_heq {V W V' W' : Pt F} {p : V ⟶ W} {q : V' ⟶ W'}
    (a : V = V') (b : W = W') (h : ∀ j, HEq (p.val j) (q.val j)) : HEq p q := by
  subst V' W'
  exact heq_of_eq (Arrow.ext (funext fun j => eq_of_heq (h j)))

lemma detect {S : Model.{u}} {a b : S ⟶ model F}
    (h : ∀ j, a ≫ proj F j = b ≫ proj F j) : a = b := by
  have e : ∀ X, a.fn.obj X = b.fn.obj X :=
    fun X => obj_ext (fun j => fn_obj_eq (Model.fn_eq (h j)) X)
  exact Model.ext (CategoryTheory.Functor.hext e fun _ _ f =>
    arrow_heq (e _) (e _) (fun j => fn_map_heq (Model.fn_eq (h j)) f))

def universal (F : J ⥤ Model.{u}) : IsLimit (coneOf F) where
  lift := lift
  fac _ _ := rfl
  uniq _ _ h := detect h

end Diagram

instance : HasLimitsOfSize.{u,u} Model.{u} :=
  ⟨fun _ _ => ⟨fun F => ⟨⟨⟨Diagram.coneOf F, Diagram.universal F⟩⟩⟩⟩⟩

/- A set of generators inside a product, possibly indexed by a large type. -/
namespace Families

variable {I : Type (u+1)} (V : I → Model.{u})

abbrev Ob := ∀ i, V i
abbrev Arr (X Y : Ob V) := ∀ i, X i ⟶ Y i

structure Cell where
  src : Ob V
  tgt : Ob V
  arrow : Arr V src tgt

variable {V}

abbrev pack {X Y : Ob V} (f : Arr V X Y) : Cell V := ⟨X,Y,f⟩
abbrev ident (X : Ob V) : Arr V X X := fun i => 𝟙 (X i)
abbrev comp {X Y Z : Ob V} (f : Arr V X Y) (g : Arr V Y Z) : Arr V X Z :=
  fun i => f i ≫ g i

variable (V) in
abbrev top : Ob V := fun i => (V i).limits.one
abbrev term (X : Ob V) : Arr V X (top V) := fun i => (V i).limits.terminal.from _

variable {X Y Z W : Ob V} (f : Arr V X Z) (g : Arr V Y Z)

abbrev pb : Ob V := fun i => ((V i).limits.cone (f i) (g i)).pt
abbrev left : Arr V (pb f g) X := fun i => ((V i).limits.cone (f i) (g i)).fst
abbrev right : Arr V (pb f g) Y := fun i => ((V i).limits.cone (f i) (g i)).snd
abbrev pair (a : Arr V W X) (b : Arr V W Y) (w : comp a f = comp b g) :
    Arr V W (pb f g) := fun i =>
  PullbackCone.IsLimit.lift ((V i).limits.limit (f i) (g i)) (a i) (b i) (congrFun w i)

variable {K : Type u} (seed : K → Cell V)

inductive Gen : ∀ {X Y : Ob V}, Arr V X Y → Prop
  | leaf (k : K) : Gen (seed k).arrow
  | source {X Y : Ob V} {p : Arr V X Y} : Gen p → Gen (ident X)
  | target {X Y : Ob V} {p : Arr V X Y} : Gen p → Gen (ident Y)
  | terminal : Gen (ident (top V))
  | toOne {X : Ob V} : Gen (ident X) → Gen (term X)
  | mul {X Y Z : Ob V} {p : Arr V X Y} {q : Arr V Y Z} : Gen p → Gen q → Gen (comp p q)
  | fst {X Y Z : Ob V} {p : Arr V X Z} {q : Arr V Y Z} : Gen p → Gen q → Gen (left p q)
  | snd {X Y Z : Ob V} {p : Arr V X Z} {q : Arr V Y Z} : Gen p → Gen q → Gen (right p q)
  | lift {X Y Z W : Ob V} {p : Arr V X Z} {q : Arr V Y Z} {a : Arr V W X} {b : Arr V W Y}
      (w : comp a p = comp b q) : Gen p → Gen q → Gen a → Gen b → Gen (pair p q a b w)

abbrev generated := {x : Cell V // Gen seed x.arrow}

inductive Shape (K : Type u)
  | leaf (k : K)
  | source (p : Shape K)
  | target (p : Shape K)
  | terminal
  | toOne (p : Shape K)
  | mul (p q : Shape K)
  | fst (p q : Shape K)
  | snd (p q : Shape K)
  | lift (p q a b : Shape K)

inductive Codes : Shape K → Cell V → Prop
  | leaf (k) : Codes (.leaf k) (seed k)
  | source {x p} : Codes x p → Codes (.source x) (pack (ident p.src))
  | target {x p} : Codes x p → Codes (.target x) (pack (ident p.tgt))
  | terminal : Codes .terminal (pack (ident (top V)))
  | toOne {x p} : Codes x p → Codes (.toOne x) (pack (term p.src))
  | mul {X Y Z x y} {p : Arr V X Y} {q : Arr V Y Z} :
      Codes x (pack p) → Codes y (pack q) → Codes (.mul x y) (pack (comp p q))
  | fst {X Y Z x y} {p : Arr V X Z} {q : Arr V Y Z} :
      Codes x (pack p) → Codes y (pack q) → Codes (.fst x y) (pack (left p q))
  | snd {X Y Z x y} {p : Arr V X Z} {q : Arr V Y Z} :
      Codes x (pack p) → Codes y (pack q) → Codes (.snd x y) (pack (right p q))
  | lift {X Y Z W x y u v} {p : Arr V X Z} {q : Arr V Y Z} {a : Arr V W X} {b : Arr V W Y}
      (w : comp a p = comp b q) : Codes x (pack p) → Codes y (pack q) →
      Codes u (pack a) → Codes v (pack b) → Codes (.lift x y u v) (pack (pair p q a b w))

variable {seed}

lemma coded {p : Arr V X Y} (h : Gen seed p) : ∃ s, Codes seed s (pack p) := by
  induction h with
  | leaf k => exact ⟨_, .leaf k⟩
  | source _ hp => exact ⟨_, .source hp.choose_spec⟩
  | target _ hp => exact ⟨_, .target hp.choose_spec⟩
  | terminal => exact ⟨_, .terminal⟩
  | toOne _ hp => exact ⟨_, .toOne hp.choose_spec⟩
  | mul _ _ hp hq => exact ⟨_, .mul hp.choose_spec hq.choose_spec⟩
  | fst _ _ hp hq => exact ⟨_, .fst hp.choose_spec hq.choose_spec⟩
  | snd _ _ hp hq => exact ⟨_, .snd hp.choose_spec hq.choose_spec⟩
  | lift w _ _ _ _ hp hq ha hb =>
    exact ⟨_, .lift w hp.choose_spec hq.choose_spec ha.choose_spec hb.choose_spec⟩

lemma deterministic {s} {x y : Cell V} (h : Codes seed s x) (k : Codes seed s y) : x = y := by
  induction h generalizing y with
  | leaf => cases k; rfl
  | source _ ih => cases k with | source h => rw [ih h]
  | target _ ih => cases k with | target h => rw [ih h]
  | terminal => cases k; rfl
  | toOne _ ih => cases k with | toOne h => rw [ih h]
  | mul _ _ ih ij =>
    cases k with | mul h j => cases ih h; cases ij j; rfl
  | fst _ _ ih ij =>
    cases k with | fst h j => cases ih h; cases ij j; rfl
  | snd _ _ ih ij =>
    cases k with | snd h j => cases ih h; cases ij j; rfl
  | lift _ _ _ _ _ ih ij ia ib =>
    cases k with | lift _ h j a b => cases ih h; cases ij j; cases ia a; cases ib b; rfl

variable (seed)

instance smallCells : Small.{u} (generated seed) := by
  let enc : generated seed → Shape K := fun p => (coded p.property).choose
  apply small_of_injective (f := enc)
  intro x y h
  have hx : Codes seed (enc x) x.val := (coded x.property).choose_spec
  rw [h] at hx
  exact Subtype.ext (deterministic hx (coded y.property).choose_spec)

abbrev Objects := {x : Ob V // Gen seed (ident x)}
abbrev Arrows (x y : Ob V) := {f : Arr V x y // Gen seed f}

instance smallObjects : Small.{u} (Objects seed) := by
  apply small_of_injective (f := fun x : Objects seed =>
    (⟨pack (ident x.val),x.property⟩ : generated seed))
  intro x y h
  exact Subtype.ext (congrArg (fun p : generated seed => p.val.src) h)

instance smallArrows (x y : Ob V) : Small.{u} (Arrows seed x y) := by
  apply small_of_injective (f := fun f : Arrows seed x y =>
    (⟨pack f.val,f.property⟩ : generated seed))
  intro f g h
  have e : Cell.mk x y f.val = Cell.mk x y g.val := congrArg Subtype.val h
  exact Subtype.ext (eq_of_heq (Cell.mk.inj e).2.2)

def Obj := Shrink.{u} (Objects seed)

variable {seed}

def repr (x : Obj seed) : Objects seed := (equivShrink.{u} _).symm x
def obj (x : Obj seed) : Ob V := (repr x).val
def realize (x : Ob V) (h : Gen seed (ident x)) : Obj seed := equivShrink.{u} _ ⟨x,h⟩

lemma obj_realize (x : Ob V) (h : Gen seed (ident x)) : obj (realize x h) = x :=
  congrArg Subtype.val ((equivShrink.{u} (Objects seed)).symm_apply_apply ⟨x,h⟩)

lemma obj_inj : Function.Injective (obj (seed := seed)) := fun _ _ h =>
  (equivShrink.{u} (Objects seed)).symm.injective (Subtype.ext h)

abbrev Hom (x y : Obj seed) := Shrink.{u} (Arrows seed (obj x) (obj y))

def read {x y : Obj seed} (f : Hom x y) : Arrows seed (obj x) (obj y) :=
  (equivShrink.{u} _).symm f

def write {x y : Obj seed} (f : Arr V (obj x) (obj y)) (h : Gen seed f) : Hom x y :=
  equivShrink.{u} _ ⟨f,h⟩

lemma read_write {x y : Obj seed} (f : Arr V (obj x) (obj y)) (h : Gen seed f) :
    (read (write (x := x) (y := y) f h)).val = f :=
  congrArg Subtype.val ((equivShrink.{u} (Arrows seed (obj x) (obj y))).symm_apply_apply ⟨f,h⟩)

lemma read_inj {x y : Obj seed} {f g : Hom x y}
    (h : ∀ i, (read f).val i = (read g).val i) : f = g :=
  (equivShrink.{u} (Arrows seed (obj x) (obj y))).symm.injective (Subtype.ext (funext h))

instance : CategoryStruct (Obj seed) where
  Hom := Hom
  id x := write _ (repr x).property
  comp a b := write _ (Gen.mul (read a).property (read b).property)

variable {x y z : Obj seed}

lemma read_id (x : Obj seed) : (read (𝟙 x)).val = ident (obj x) :=
  read_write _ _

lemma read_comp (a : x ⟶ y) (b : y ⟶ z) :
    (read (a ≫ b)).val = comp (read a).val (read b).val :=
  read_write _ _

instance : SmallCategory (Obj seed) where
  id_comp a := read_inj fun i => by rw [read_comp, read_id]; exact Category.id_comp _
  comp_id a := read_inj fun i => by rw [read_comp, read_id]; exact Category.comp_id _
  assoc a b c := read_inj fun i => by
    rw [read_comp, read_comp, read_comp, read_comp]; exact Category.assoc _ _ _

variable (seed)

def ev (i : I) : Obj seed ⥤ V i where
  obj x := obj x i
  map a := (read a).val i
  map_id x := congrFun (read_id x) i
  map_comp a b := congrFun (read_comp a b) i

variable {seed}

def cell (p : x ⟶ y) : Cell V := pack (read p).val

lemma realize_arrow {p : Cell V} (hp : Gen seed p.arrow) (a : obj x = p.src) (b : obj y = p.tgt) :
    ∃ m : x ⟶ y, cell m = p := by
  rcases p with ⟨X,Y,q⟩
  change obj x = X at a
  change obj y = Y at b
  subst X Y
  exact ⟨write q hp, congrArg pack (read_write (x := x) (y := y) q hp)⟩

lemma cell_val {p : x ⟶ y} {s : Cell V} (e : cell p = s) (i : I) :
    HEq ((ev seed i).map p) (s.arrow i) := by
  subst s
  rfl

lemma cell_unique {p q : x ⟶ y} (e : cell p = cell q) : p = q :=
  read_inj fun i => eq_of_heq (cell_val e i)

def one : Obj seed := realize (top V) Gen.terminal

def terminal : IsTerminal (one (seed := seed)) := by
  refine IsTerminal.ofUniqueHom (fun x => (realize_arrow (x := x)
    (p := pack (term (obj x))) (Gen.toOne (repr x).property) rfl (obj_realize _ _)).choose) ?_
  intro a b
  apply read_inj
  intro i
  have h : IsTerminal (obj (one (seed := seed)) i) :=
    (V i).limits.terminal.ofIso (eqToIso (congrFun (obj_realize (top V) (Gen.terminal (seed := seed))) i).symm)
  exact h.hom_ext _ _

variable (p : x ⟶ z) (q : y ⟶ z)

abbrev node := realize _ (Gen.source (Gen.fst (read p).property (read q).property))

lemma projections :
    ∃ (a : node p q ⟶ x) (b : node p q ⟶ y),
      cell a = pack (left (read p).val (read q).val) ∧
      cell b = pack (right (read p).val (read q).val) := by
  obtain ⟨a,ha⟩ := realize_arrow (x := node p q) (y := x)
    (p := pack (left (read p).val (read q).val))
    (Gen.fst (read p).property (read q).property) (obj_realize _ _) rfl
  obtain ⟨b,hb⟩ := realize_arrow (x := node p q) (y := y)
    (p := pack (right (read p).val (read q).val))
    (Gen.snd (read p).property (read q).property) (obj_realize _ _) rfl
  exact ⟨a,b,ha,hb⟩

abbrev proj₁ := (projections p q).choose
abbrev proj₂ := (projections p q).choose_spec.choose

lemma pairing {R : Ob V} {a : Arr V R X} {b : Arr V R Y}
    (u : pack a = pack (left f g)) (v : pack b = pack (right f g)) :
    comp a f = comp b g ∧
      ∀ {W : Ob V} (m : Arr V W X) (n : Arr V W Y) (w : comp m f = comp n g),
        ∃ t : Arr V W R, pack t = pack (pair f g m n w) ∧
          comp t a = m ∧ comp t b = n ∧
          ∀ t' : Arr V W R, comp t' a = m → comp t' b = n → t' = t := by
  have e : R = pb f g := congrArg Cell.src u
  subst R
  have h₁ : a = left f g := eq_of_heq (Cell.mk.inj u).2.2
  have h₂ : b = right f g := eq_of_heq (Cell.mk.inj v).2.2
  subst a b
  constructor
  · exact funext fun i => ((V i).limits.cone (f i) (g i)).condition
  · intro W m n w
    have h : comp (pair f g m n w) (left f g) = m :=
      funext fun i => PullbackCone.IsLimit.lift_fst
        ((V i).limits.limit (f i) (g i)) _ _ (congrFun w i)
    have k : comp (pair f g m n w) (right f g) = n :=
      funext fun i => PullbackCone.IsLimit.lift_snd
        ((V i).limits.limit (f i) (g i)) _ _ (congrFun w i)
    refine ⟨_,rfl,h,k,fun t u v => funext fun i => ?_⟩
    exact PullbackCone.IsLimit.hom_ext ((V i).limits.limit (f i) (g i))
      (congrFun (u.trans h.symm) i) (congrFun (v.trans k.symm) i)

def cone : PullbackCone p q :=
  PullbackCone.mk (proj₁ p q) (proj₂ p q) (by
    apply read_inj
    intro i
    rw [read_comp, read_comp]
    exact congrFun (pairing (read p).val (read q).val
      (a := (read (proj₁ p q)).val) (b := (read (proj₂ p q)).val)
      (projections p q).choose_spec.choose_spec.1 (projections p q).choose_spec.choose_spec.2).1 i)

lemma read_eq {a b : x ⟶ y} (h : a = b) : (read a).val = (read b).val := by rw [h]

def limiting : IsLimit (cone p q) := by
  refine PullbackCone.isLimitAux' _ fun s => ?_
  have w := read_eq s.condition
  rw [read_comp, read_comp] at w
  refine Classical.choice ?_
  obtain ⟨t,ht,h,k,hu⟩ := (pairing (read p).val (read q).val
    (a := (read (proj₁ p q)).val) (b := (read (proj₂ p q)).val)
    (projections p q).choose_spec.choose_spec.1 (projections p q).choose_spec.choose_spec.2).2
      (read s.fst).val (read s.snd).val w
  have gt : Gen seed t := by
    change Gen seed (pack t).arrow
    rw [ht]
    exact Gen.lift w (read p).property (read q).property (read s.fst).property (read s.snd).property
  refine ⟨⟨write t gt, ?_, ?_, ?_⟩⟩
  · apply read_inj
    intro i
    erw [read_comp, read_write]
    exact congrFun h i
  · apply read_inj
    intro i
    erw [read_comp, read_write]
    exact congrFun k i
  · intro m hm km
    have a := read_eq hm
    have b := read_eq km
    rw [read_comp] at a b
    apply read_inj
    intro i
    erw [read_write]
    exact congrFun (hu _ a b) i

variable (seed)

def choices : Choices (Obj seed) where
  one := one
  terminal := terminal
  cone := cone
  limit := limiting

lemma strict (i : I) : Strict (choices seed) (V i).limits (ev seed i) := by
  constructor
  · exact congrFun (obj_realize _ (Gen.terminal (seed := seed))) i
  · intro x y z p q
    exact ⟨congrFun (obj_realize _ (Gen.source (Gen.fst (read p).property (read q).property))) i,
      cell_val (projections p q).choose_spec.choose_spec.1 i,
      cell_val (projections p q).choose_spec.choose_spec.2 i⟩

def model : Model.{u} where
  obj := Obj seed
  limits := choices seed
  good := by
    classical
    let R := Σ (x y : Obj seed) (p q : x ⟶ y), PLift (p ≠ q)
    have witness (r : R) : ∃ i, (ev seed i).map r.2.2.1 ≠ (ev seed i).map r.2.2.2.1 := by
      by_contra! e
      exact r.2.2.2.2.down (read_inj e)
    let a := fun r => (witness r).choose
    apply jointly _ (fun r => V (a r)) (fun r => ev seed (a r)) (fun r => strict seed (a r))
    intro x y f g h
    by_contra n
    let r : R := ⟨x,y,f,g,⟨n⟩⟩
    exact (witness r).choose_spec (h r)

def project (i : I) : model seed ⟶ V i := ⟨ev seed i, strict seed i⟩

variable {seed}

lemma mor_ext (f g : x ⟶ y) (h : ∀ i, (ev seed i).map f = (ev seed i).map g) :
    f = g := read_inj h

lemma heq_ext {x' y' : Obj seed} {f : x ⟶ y} {g : x' ⟶ y'}
    (a : x = x') (b : y = y')
    (h : ∀ i, HEq ((ev seed i).map f) ((ev seed i).map g)) : HEq f g := by
  subst x' y'
  exact heq_of_eq (read_inj fun i => eq_of_heq (h i))

lemma map_ext {S : Model.{u}} {a b : S ⟶ model seed}
    (h : ∀ i, a ≫ project seed i = b ≫ project seed i) : a = b := by
  have e : ∀ X, a.fn.obj X = b.fn.obj X :=
    fun X => obj_inj (funext fun i => fn_obj_eq (Model.fn_eq (h i)) X)
  exact Model.ext (CategoryTheory.Functor.hext e fun _ _ f =>
    heq_ext (e _) (e _) (fun i => fn_map_heq (Model.fn_eq (h i)) f))

variable {S : Model.{u}} (j : ∀ i, S ⟶ V i)
    (hj : ∀ {x y : S} (f : x ⟶ y),
      Gen seed (X := fun i => (j i).fn.obj x) (Y := fun i => (j i).fn.obj y)
        (fun i => (j i).fn.map f))

include hj in
lemma assemble : ∃ a : S ⟶ model seed, ∀ i, a ≫ project seed i = j i := by
  let U (X : S) : Obj seed := realize _ (Gen.source (hj (𝟙 X)))
  have he (X : S) : obj (U X) = fun i => (j i).fn.obj X := obj_realize _ _
  have hp {X Y : S} (f : X ⟶ Y) :
      ∃ m : U X ⟶ U Y, ∀ i, HEq ((ev seed i).map m) ((j i).fn.map f) := by
    obtain ⟨m,hm⟩ := realize_arrow
      (p := ⟨fun i => (j i).fn.obj X, fun i => (j i).fn.obj Y, fun i => (j i).fn.map f⟩)
      (hj f) (he X) (he Y)
    exact ⟨m, cell_val hm⟩
  let T : S ⥤ Obj seed := {
    obj := U
    map f := (hp f).choose
    map_id X := by
      apply read_inj
      intro i
      apply eq_of_heq
      refine ((hp (𝟙 X)).choose_spec i).trans ?_
      rw [(j i).fn.map_id, read_id]
      exact Diagram.id_ok (congrFun (he X) i).symm
    map_comp {X Y Z} f g := by
      apply read_inj
      intro i
      apply eq_of_heq
      refine ((hp (f ≫ g)).choose_spec i).trans ?_
      rw [(j i).fn.map_comp, read_comp]
      exact Diagram.comp_ok (congrFun (he X) i).symm (congrFun (he Y) i).symm
        (congrFun (he Z) i).symm ((hp f).choose_spec i).symm ((hp g).choose_spec i).symm }
  have e (i : I) : T ⋙ ev seed i = (j i).fn :=
    CategoryTheory.Functor.hext (fun X => congrFun (he X) i) fun _ _ f => (hp f).choose_spec i
  have ht : Strict S.limits (choices seed) T := by
    apply Strict.detect _ V (ev seed) (strict seed) (fun h => obj_inj (funext h)) mor_ext
    intro i
    rw [e]
    exact (j i).strict
  exact ⟨⟨T,ht⟩,fun i => Model.ext (e i)⟩

end Families

namespace Colimits

open Families

variable {J : Type u} [SmallCategory J] (F : J ⥤ Model.{u})

abbrev inputs := Σ (j : J) (x y : F.obj j), x ⟶ y

abbrev vertices (s : Cocone F) := s.pt

def seed (p : inputs F) : Cell (vertices F) :=
  ⟨fun c => (c.ι.app p.1).fn.obj p.2.1, fun c => (c.ι.app p.1).fn.obj p.2.2.1,
    fun c => (c.ι.app p.1).fn.map p.2.2.2⟩

lemma solution : ∃ c : Cocone F, ∀ d : Cocone F, ∃ a : c.pt ⟶ d.pt,
    ∀ j, c.ι.app j ≫ a = d.ι.app j := by
  have h (j : J) : ∃ a : F.obj j ⟶ Families.model (seed F),
      ∀ d : Cocone F, a ≫ project (seed F) d = d.ι.app j :=
    assemble (seed := seed F) (S := F.obj j) (fun d => d.ι.app j) (fun {x y} f => Gen.leaf (seed := seed F) ⟨j,x,y,f⟩)
  choose a ha using h
  let c : Cocone F := {
    pt := Families.model (seed F)
    ι := {
      app := a
      naturality := by
        intro j k f
        apply map_ext
        intro d
        change (F.map f ≫ a k) ≫ _ = (a j ≫ 𝟙 _) ≫ _
        rw [Category.comp_id, Category.assoc, ha, ha, d.w] } }
  exact ⟨c, fun d => ⟨project (seed F) d, fun j => ha j d⟩⟩

instance all : HasColimitsOfSize.{u,u} Model.{u} := by
  constructor
  intro J _
  apply hasColimitsOfShape_iff_isRightAdjoint_const.2
  apply isRightAdjoint_of_preservesLimits_of_solutionSetCondition
  intro D
  obtain ⟨c,h⟩ := solution D
  refine ⟨PUnit, fun _ => c.pt, fun _ => c.ι, ?_⟩
  intro X f
  obtain ⟨a,ha⟩ := h ⟨X,f⟩
  exact ⟨PUnit.unit,a,NatTrans.ext (funext ha)⟩

end Colimits

namespace Model
variable {A B E X Y : Model.{u}}

def Fib (p : X ⟶ Y) : Prop :=
  ∀ (x : X) (y : Y) (e : p.fn.obj x ≅ y),
    ∃ (x' : X) (a : x ≅ x'), p.fn.obj x' = y ∧ HEq (p.fn.map a.hom) e.hom

lemma faithfulHEq {F : C ⥤ D} [F.Faithful] {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (a : x = x') (b : y = y') (e : HEq (F.map f) (F.map g)) : HEq f g := by
  subst x' y'
  exact heq_of_eq (F.map_injective (eq_of_heq e))

lemma fullHEq {F : C ⥤ D} [F.Full] {x y : C} {a b : D} (u : F.obj x = a) (v : F.obj y = b)
    (p : a ⟶ b) : ∃ f : x ⟶ y, HEq (F.map f) p := by
  subst a b
  exact ⟨F.preimage p, heq_of_eq (F.map_preimage _)⟩

lemma fullIso {F : C ⥤ D} [F.Full] [F.Faithful] {x y : C} {b : D}
    (v : F.obj y = b) (p : F.obj x ≅ b) :
    ∃ f : x ≅ y, HEq (F.map f.hom) p.hom := by
  subst b
  exact ⟨F.preimageIso p, heq_of_eq (F.map_preimage p.hom)⟩

theorem triv_iff {p : X ⟶ Y} : Triv p ↔ Fib p ∧ p.fn.IsEquivalence := by
  constructor
  · rintro ⟨a,b,c⟩
    constructor
    · intro x y e
      obtain ⟨z,rfl⟩ := c y
      obtain ⟨f,hf⟩ := fullIso (F := p.fn) (y := z) rfl e
      exact ⟨z,f,rfl,hf⟩
    · have : p.fn.EssSurj := ⟨fun y => by
        obtain ⟨x,rfl⟩ := c y
        exact ⟨x,⟨Iso.refl _⟩⟩⟩
      exact ⟨b,a,this⟩
  · rintro ⟨h,e⟩
    refine ⟨inferInstance,inferInstance,fun y => ?_⟩
    obtain ⟨x,_,hx,_⟩ := h _ y (p.fn.objObjPreimageIso y)
    exact ⟨x,hx⟩

end Model

/- For a fully faithful factorization over B the hom sets are determined
by B. Present the objects by terms over B, identifying terms precisely
when all factorizations equipped with choices of lifts agree on them. -/
namespace Factor

variable {A B D' : Model.{u}} (f : A ⟶ B)

inductive Term : B → Type u
  | original (a : A) : Term (f.fn.obj a)
  | added (b : B) : Term b
  | terminal : Term B.limits.one
  | pb {X Y Z : B} (p : X ⟶ Z) (q : Y ⟶ Z) :
      Term X → Term Y → Term Z → Term (B.limits.cone p q).pt

structure Solution where
  C : Model.{u}
  i : A ⟶ C
  p : C ⟶ B
  eqn : i ≫ p = f
  [full : p.fn.Full]
  [faithful : p.fn.Faithful]
  named : B → C
  spec : ∀ b, p.fn.obj (named b) = b

variable {f}

namespace Solution

instance (S : Solution f) : S.p.fn.Full := S.full

instance (S : Solution f) : S.p.fn.Faithful := S.faithful

abbrev Fiber (S : Solution f) (b : B) := {x : S.C // S.p.fn.obj x = b}

variable (S : Solution f) {X Y Z : B}

def arrow (x : S.Fiber X) (y : S.Fiber Y) (a : X ⟶ Y) : x.val ⟶ y.val :=
  (Model.fullHEq x.property y.property a).choose

lemma over_map (x : S.Fiber X) (y : S.Fiber Y) (a : X ⟶ Y) :
    HEq (S.p.fn.map (S.arrow x y a)) a :=
  (Model.fullHEq x.property y.property a).choose_spec

def atPB (x : S.Fiber X) (y : S.Fiber Y) (z : S.Fiber Z) (a : X ⟶ Z) (b : Y ⟶ Z) :
    S.Fiber (B.limits.cone a b).pt :=
  ⟨(S.C.limits.cone (S.arrow x z a) (S.arrow y z b)).pt,
    (S.p.strict.compare x.property y.property z.property (S.over_map x z a) (S.over_map y z b)).1⟩

def eval : ∀ {b : B}, Term f b → S.Fiber b
  | _, .original a => ⟨S.i.fn.obj a,fn_obj_eq (Model.fn_eq S.eqn) a⟩
  | _, .added b => ⟨S.named b,S.spec b⟩
  | _, .terminal => ⟨S.C.limits.one,S.p.strict.one⟩
  | _, .pb a b x y z => S.atPB (eval x) (eval y) (eval z) a b

end Solution

variable {X Y Z : B}

def relation (f : A ⟶ B) (b : B) : Setoid (Term f b) :=
  Setoid.ker (fun t (s : Solution f) => (s.eval t).val)

abbrev Q (f : A ⟶ B) (b : B) := Quotient (relation f b)

abbrev coeTerm (x : Term f X) : Q f X := Quotient.mk _ x

lemma same {x y : Term f X} : coeTerm x = coeTerm y ↔
    ∀ s : Solution f, (s.eval x).val = (s.eval y).val :=
  ⟨fun h s => congrFun (Quotient.exact h) s,
    fun h => @Quotient.sound _ (relation f X) x y (funext h)⟩

def value (s : Solution f) (x : Q f X) : s.Fiber X := s.eval x.out

lemma value_mk (s : Solution f) (x : Term f X) : value s (coeTerm x) = s.eval x :=
  Subtype.ext (same.mp (Quotient.out_eq (coeTerm x)) s)

abbrev Target (f : A ⟶ B) := InducedCategory B (Sigma.fst (β := Q f))

abbrev forget (f : A ⟶ B) : Target f ⥤ B := inducedFunctor (Sigma.fst (β := Q f))

def mk (x : Term f X) : Target f := (⟨X,coeTerm x⟩ : Σ b : B, Q f b)
def val (s : Solution f) (x : Target f) : s.Fiber ((forget f).obj x) := value s (Sigma.snd x)

lemma val_mk (s : Solution f) (x : Term f X) : val s (mk x) = s.eval x := value_mk s x

lemma obj_ext {x y : Target f} (e : (forget f).obj x = (forget f).obj y)
    (h : ∀ s : Solution f, (val s x).val = (val s y).val) : x = y := by
  revert e h
  generalize (x : Σ b : B, Q f b) = x'
  generalize (y : Σ b : B, Q f b) = y'
  rcases x' with ⟨i,p⟩
  rcases y' with ⟨j,q⟩
  intro e h
  change i = j at e
  subst j
  have eq : coeTerm p.out = coeTerm q.out := same.mpr h
  unfold coeTerm at eq
  rw [Quotient.out_eq, Quotient.out_eq] at eq
  rw [eq]

abbrev termOf (x : Target f) : Term f ((forget f).obj x) := Quotient.out (Sigma.snd x)

lemma mk_termOf (x : Target f) : mk (termOf x) = x :=
  congrArg (fun q => (⟨(forget f).obj x,q⟩ : Σ b : B, Q f b)) (Quotient.out_eq (Sigma.snd x))

variable {x y z : Target f} (p : x ⟶ z) (q : y ⟶ z)

def apex := mk (Term.pb p.hom q.hom (termOf x) (termOf y) (termOf z))

def fst : apex p q ⟶ x := InducedCategory.homMk (B.limits.cone p.hom q.hom).fst
def snd : apex p q ⟶ y := InducedCategory.homMk (B.limits.cone p.hom q.hom).snd

lemma comm : fst p q ≫ p = snd p q ≫ q :=
  InducedCategory.hom_ext (B.limits.cone p.hom q.hom).condition

def choices (f : A ⟶ B) : Choices (Target f) where
  one := mk (.terminal (f := f))
  terminal := IsTerminal.isTerminalOfObj (forget f) _ B.limits.terminal
  cone p q := PullbackCone.mk (fst p q) (snd p q) (comm p q)
  limit p q := isLimitOfIsLimitPullbackConeMap (forget f) (comm p q)
    (PullbackCone.mkSelfIsLimit (B.limits.limit p.hom q.hom))

lemma strict (f : A ⟶ B) : Strict (choices f) B.limits (forget f) :=
  ⟨rfl, fun _ _ => ⟨rfl,HEq.rfl,HEq.rfl⟩⟩

def model (f : A ⟶ B) : Model.{u} where
  obj := Target f
  limits := choices f
  good := goodOfFaithful _ _ (forget f) (strict f)

def projection (f : A ⟶ B) : model f ⟶ B := ⟨forget f, strict f⟩

theorem trivial (f : A ⟶ B) : Model.Triv (projection f) :=
  ⟨inferInstanceAs (forget f).Full, inferInstanceAs (forget f).Faithful,
    fun b => ⟨mk (.added b),rfl⟩⟩

def insert (f : A ⟶ B) : A ⥤ Target f where
  obj a := mk (.original a)
  map p := InducedCategory.homMk (f.fn.map p)
  map_id _ := InducedCategory.hom_ext (f.fn.map_id _)
  map_comp _ _ := InducedCategory.hom_ext (f.fn.map_comp _ _)

variable (s : Solution f)

def interpret : Target f ⥤ s.C where
  obj x := (val s x).val
  map {x y} a := s.arrow (val s x) (val s y) a.hom
  map_id x := by
    apply s.p.fn.map_injective
    apply eq_of_heq
    refine (s.over_map _ _ _).trans ?_
    rw [s.p.fn.map_id]
    exact Diagram.id_ok (val s x).property.symm
  map_comp {x y z} a b := by
    apply s.p.fn.map_injective
    apply eq_of_heq
    refine (s.over_map _ _ _).trans ?_
    rw [s.p.fn.map_comp]
    exact (Diagram.comp_ok (val s x).property (val s y).property (val s z).property
      (s.over_map _ _ a.hom) (s.over_map _ _ b.hom)).symm

lemma int_over : interpret s ⋙ s.p.fn = forget f :=
  CategoryTheory.Functor.hext (fun x => (val s x).property)
    (fun _ _ p => s.over_map _ _ p.hom)

lemma int_mk (x : Term f X) : (interpret s).obj (mk x) = (s.eval x).val :=
  congrArg Subtype.val (val_mk s x)

lemma int_strict : Strict (choices f) s.C.limits (interpret s) := by
  constructor
  · exact int_mk s .terminal
  · intro x y z p q
    have e : (interpret s).obj (apex p q) =
        (s.C.limits.cone ((interpret s).map p) ((interpret s).map q)).pt :=
      int_mk s (.pb _ _ _ _ _)
    have r := s.p.strict.compare (val s x).property (val s y).property (val s z).property
      (s.over_map _ _ p.hom) (s.over_map _ _ q.hom)
    exact ⟨e, Model.faithfulHEq e rfl ((s.over_map _ _ (fst p q).hom).trans r.2.1.symm),
      Model.faithfulHEq e rfl ((s.over_map _ _ (snd p q).hom).trans r.2.2.symm)⟩

lemma int_insert : insert f ⋙ interpret s = s.i.fn := by
  have h (a : A) : (insert f ⋙ interpret s).obj a = s.i.fn.obj a := int_mk s (.original a)
  refine CategoryTheory.Functor.hext h fun x y a => Model.faithfulHEq (F := s.p.fn) (h x) (h y) ?_
  exact (s.over_map (val s (mk (.original x))) (val s (mk (.original y))) (f.fn.map a)).trans
    (fn_map_heq (Model.fn_eq s.eqn) a).symm

lemma insert_strict (f : A ⟶ B) : Strict A.limits (choices f) (insert f) := by
  constructor
  · refine obj_ext ?_ ?_
    · exact f.strict.one
    intro s
    have e := fn_obj_eq (int_insert s) A.limits.one
    exact e.trans (s.i.strict.one.trans (int_strict s).one.symm)
  · intro x y z p q
    obtain ⟨u,v,w⟩ := f.strict.pb p q
    let T := (choices f).cone ((insert f).map p) ((insert f).map q)
    have e : (insert f).obj (A.limits.cone p q).pt = T.pt := by
      refine obj_ext ?_ ?_
      · exact u
      intro s
      have h : Strict A.limits s.C.limits (insert f ⋙ interpret s) :=
        (int_insert s).symm ▸ s.i.strict
      exact (h.pb p q).1.trans ((int_strict s).pb ((insert f).map p) ((insert f).map q)).1.symm
    exact ⟨e, Model.faithfulHEq (F := forget f) e rfl v, Model.faithfulHEq (F := forget f) e rfl w⟩

def inclusion (f : A ⟶ B) : A ⟶ model f := ⟨insert f, insert_strict f⟩

def mapTo : model f ⟶ s.C := ⟨interpret s, int_strict s⟩

variable (a : X ⟶ Z) (b : Y ⟶ Z) (u : Term f X) (v : Term f Y) (w : Term f Z)

def namedArrow : mk u ⟶ mk w := InducedCategory.homMk a

lemma mk_pb : mk (.pb a b u v w) = apex (namedArrow a u w) (namedArrow b v w) := by
  refine obj_ext rfl ?_
  intro s
  change (val s (mk (.pb a b u v w))).val =
    (val s (mk (.pb a b (termOf (mk u)) (termOf (mk v)) (termOf (mk w))))).val
  rw [val_mk, val_mk]
  change (s.atPB (s.eval u) (s.eval v) (s.eval w) a b).val =
    (s.atPB (s.eval (termOf (mk u))) (s.eval (termOf (mk v))) (s.eval (termOf (mk w))) a b).val
  have eu : s.eval (termOf (mk u)) = s.eval u := val_mk s u
  have ev : s.eval (termOf (mk v)) = s.eval v := val_mk s v
  have ew : s.eval (termOf (mk w)) = s.eval w := val_mk s w
  rw [eu,ev,ew]
  rfl

lemma fixes (j : model f ⟶ model f) (hi : inclusion f ≫ j = inclusion f)
    (hp : j ≫ projection f = projection f)
    (hn : ∀ b : B, j.fn.obj (mk (.added b)) = mk (.added b)) :
    j = 𝟙 (model f) := by
  have eq {d : B} (t : Term f d) : j.fn.obj (mk t) = mk t := by
    induction t with
    | original x => exact fn_obj_eq (Model.fn_eq hi) x
    | added x => exact hn x
    | terminal => exact j.strict.one
    | pb p q x y z hx hy hz =>
      rw [mk_pb]
      exact (j.strict.compare hx hy hz
        (Model.faithfulHEq (F := forget f) hx hz
          (fn_map_heq (Model.fn_eq hp) (namedArrow p x z)))
        (Model.faithfulHEq (F := forget f) hy hz
          (fn_map_heq (Model.fn_eq hp) (namedArrow q y z)))).1
  have e (x : Target f) : j.fn.obj x = x :=
    (congrArg j.fn.obj (mk_termOf x).symm).trans ((eq (termOf x)).trans (mk_termOf x))
  exact Model.ext (CategoryTheory.Functor.hext e fun x y p =>
    Model.faithfulHEq (F := forget f) (e x) (e y) (fn_map_heq (Model.fn_eq hp) p))

lemma lift_triv {T : Model.{u}} (a : A ⟶ T) (r : T ⟶ model f)
    (h : a ≫ r = inclusion f) (hr : Model.Triv r) :
    ∃ m : model f ⟶ T, inclusion f ≫ m = a ∧ m ≫ r = 𝟙 (model f) := by
  obtain ⟨hu,hv,hw⟩ := hr
  have hq : ∀ b : B, ∃ x, r.fn.obj x = mk (.added b) := fun b => hw _
  choose e he using hq
  have hh := (trivial f).1
  have hf := (trivial f).2.1
  let S : Solution f := {
    C := T
    i := a
    p := r ≫ projection f
    eqn := by rw [← Category.assoc,h]; rfl
    full := inferInstanceAs (r.fn ⋙ (projection f).fn).Full
    faithful := inferInstanceAs (r.fn ⋙ (projection f).fn).Faithful
    named := e
    spec := fun b => congrArg (forget f).obj (he b) }
  have h₁ : inclusion f ≫ mapTo S = a := Model.ext (int_insert S)
  refine ⟨mapTo S,h₁,fixes _ ?_ ?_ ?_⟩
  · rw [← Category.assoc,h₁]; exact h
  · exact Model.ext (int_over S)
  · intro b
    exact (congrArg r.fn.obj (int_mk S (.added b))).trans (he b)

end Factor

namespace Model

def points : Model.{u} ⥤ Type u where
  obj A := A
  map f := ↾f.fn.obj

structure Cell (A : Model.{u}) where
  a : A
  b : A
  m : a ⟶ b

variable {A B E P X Y : Model.{u}}

lemma cell_ext {c d : Cell A} (e : c.a = d.a) (f : c.b = d.b) (g : HEq c.m d.m) :
    c = d := by
  rcases c with ⟨a,b,m⟩
  rcases d with ⟨x,y,n⟩
  change a = x at e
  change b = y at f
  subst x y
  rw [show m = n from eq_of_heq g]

def act (f : A ⟶ B) (c : Cell A) : Cell B :=
  ⟨f.fn.obj c.a,f.fn.obj c.b,f.fn.map c.m⟩

def arrows : Model.{u} ⥤ Type u where
  obj := Cell
  map f := ↾(act f)

instance preservePts : PreservesLimitsOfSize.{u,u} points.{u} := by
  constructor
  intro J c
  constructor
  intro F
  apply preservesLimit_of_preserves_limit_cone (Diagram.universal F)
  refine Classical.choice ((Types.isLimit_iff _).2 ?_)
  intro s hs
  let X : Diagram.Pt F := ⟨s, fun i => hs i⟩
  exact ⟨X, fun _ => rfl, fun _ h => Diagram.obj_ext h⟩

instance preserveArr : PreservesLimitsOfSize.{u,u} arrows.{u} := by
  constructor
  intro J c
  constructor
  intro F
  apply preservesLimit_of_preserves_limit_cone (Diagram.universal F)
  refine Classical.choice ((Types.isLimit_iff _).2 ?_)
  intro s hs
  change ∀ j, Cell (F.obj j) at s
  have w {j k : J} (e : j ⟶ k) : act (F.map e) (s j) = s k := hs e
  let X : Diagram.Pt F := ⟨fun j => (s j).a, fun i => congrArg Cell.a (w i)⟩
  let Y : Diagram.Pt F := ⟨fun j => (s j).b, fun i => congrArg Cell.b (w i)⟩
  let m : X ⟶ Y := ⟨fun j => (s j).m, fun i => (Cell.mk.inj (w i)).2.2⟩
  refine ⟨(⟨X,Y,m⟩ : Cell (Diagram.model F)),fun _ => rfl,?_⟩
  intro d h
  change Cell (Diagram.model F) at d
  have a : d.a = X := Diagram.obj_ext (fun j => congrArg Cell.a (h j))
  have b : d.b = Y := Diagram.obj_ext (fun j => congrArg Cell.b (h j))
  exact cell_ext a b (Diagram.arrow_heq a b (fun j => (Cell.mk.inj (h j)).2.2))

instance ptsFinite : PreservesFiniteLimits points.{u} :=
  preservesFiniteLimits_of_preservesFiniteLimitsOfSize _ (fun (_ : Type u) _ _ => inferInstance)

instance arrFinite : PreservesFiniteLimits arrows.{u} :=
  preservesFiniteLimits_of_preservesFiniteLimitsOfSize _ (fun (_ : Type u) _ _ => inferInstance)

variable {j : P ⟶ A} {k : P ⟶ B} {r : A ⟶ E} {s : B ⟶ E}
    (h : IsPullback j k r s)

include h

lemma obj_lift (x : A) (y : B) (e : r.fn.obj x = s.fn.obj y) :
    ∃ p : P, j.fn.obj p = x ∧ k.fn.obj p = y :=
  Types.exists_of_isPullback (points.map_isPullback h) x y e

lemma obj_unique {x y : P} (a : j.fn.obj x = j.fn.obj y) (b : k.fn.obj x = k.fn.obj y) :
    x = y :=
  Types.ext_of_isPullback (points.map_isPullback h) (x₁ := x) (y₁ := y) a b

lemma arr_lift {x y : P} (a : j.fn.obj x ⟶ j.fn.obj y) (b : k.fn.obj x ⟶ k.fn.obj y)
    (w : HEq (r.fn.map a) (s.fn.map b)) :
    ∃ p : x ⟶ y, j.fn.map p = a ∧ k.fn.map p = b := by
  have e : act r ⟨_,_,a⟩ = act s ⟨_,_,b⟩ :=
    cell_ext (fn_obj_eq (fn_eq h.w) x) (fn_obj_eq (fn_eq h.w) y) w
  obtain ⟨p,hp,hq⟩ := Types.exists_of_isPullback (arrows.map_isPullback h)
    (⟨_,_,a⟩ : Cell A) (⟨_,_,b⟩ : Cell B) e
  change Cell P at p
  change act j p = (⟨_,_,a⟩ : Cell A) at hp
  change act k p = (⟨_,_,b⟩ : Cell B) at hq
  have ex : p.a = x := obj_unique h (congrArg Cell.a hp) (congrArg Cell.a hq)
  have ey : p.b = y := obj_unique h (congrArg Cell.b hp) (congrArg Cell.b hq)
  rcases p with ⟨u,v,m⟩
  change u = x at ex
  change v = y at ey
  subst u v
  exact ⟨m,eq_of_heq (Cell.mk.inj hp).2.2,eq_of_heq (Cell.mk.inj hq).2.2⟩

lemma arr_unique {x y : P} {a b : x ⟶ y} (u : j.fn.map a = j.fn.map b)
    (v : k.fn.map a = k.fn.map b) : a = b := by
  have e : (⟨x,y,a⟩ : Cell P) = ⟨x,y,b⟩ :=
    Types.ext_of_isPullback (arrows.map_isPullback h)
      (x₁ := (⟨x,y,a⟩ : Cell P)) (y₁ := (⟨x,y,b⟩ : Cell P))
      (cell_ext rfl rfl (heq_of_eq u)) (cell_ext rfl rfl (heq_of_eq v))
  exact eq_of_heq (Cell.mk.inj e).2.2

theorem base_ff [s.fn.Full] [s.fn.Faithful] : j.fn.Full ∧ j.fn.Faithful := by
  constructor
  · constructor
    intro x y a
    obtain ⟨b,hb⟩ := fullHEq (F := s.fn)
      (x := k.fn.obj x) (y := k.fn.obj y)
      (fn_obj_eq (fn_eq h.w.symm) x) (fn_obj_eq (fn_eq h.w.symm) y) (r.fn.map a)
    obtain ⟨p,hp,_⟩ := arr_lift h a b hb.symm
    exact ⟨p,hp⟩
  · constructor
    intro x y a b e
    apply arr_unique h e
    exact s.fn.map_injective (eq_of_heq ((fn_map_heq (fn_eq h.w.symm) a).trans
      ((heq_of_eq (congrArg (fun m => r.fn.map m) e)).trans (fn_map_heq (fn_eq h.w) b))))

theorem base_triv (hs : Triv s) : Triv j := by
  obtain ⟨a,b,c⟩ := hs
  refine ⟨(base_ff h).1,(base_ff h).2,fun x => ?_⟩
  obtain ⟨y,hy⟩ := c (r.fn.obj x)
  obtain ⟨p,e,_⟩ := obj_lift h x y hy.symm
  exact ⟨p,e⟩

theorem rightProper (hr : Fib r) (hs : s.fn.IsEquivalence) : j.fn.IsEquivalence := by
  refine ⟨(base_ff h).2,(base_ff h).1,⟨fun x => ?_⟩⟩
  let y := s.fn.objPreimage (r.fn.obj x)
  obtain ⟨x',a,ha,_⟩ := hr x (s.fn.obj y) (s.fn.objObjPreimageIso _).symm
  obtain ⟨p,e,_⟩ := obj_lift h x' y ha
  exact ⟨p,⟨(eqToIso e).trans a.symm⟩⟩

end Model

namespace Model

open Factor

variable {A B C' X Y : Model.{u}}

theorem inclusion_cof (f : A ⟶ B) : Cof (inclusion f) := by
  intro X Y p hp
  constructor
  intro a b s
  have h := IsPullback.of_hasPullback b p
  let m := h.lift (inclusion f) a s.w.symm
  obtain ⟨t,ht,kt⟩ := lift_triv m _ (h.lift_fst _ _ _) (base_triv h hp)
  refine CommSq.HasLift.mk' ⟨t ≫ pullback.snd b p, ?_, ?_⟩
  · rw [← Category.assoc,ht]; exact h.lift_snd _ _ _
  · rw [Category.assoc, ← h.w, ← Category.assoc, kt, Category.id_comp]

theorem fib_comp {p : A ⟶ B} {q : B ⟶ C'} (h : Fib p) (k : Fib q) : Fib (p ≫ q) := by
  intro x y e
  obtain ⟨b,d,a,w⟩ := k (p.fn.obj x) y e
  obtain ⟨x',u,t,v⟩ := h x b d
  exact ⟨x',u,(congrArg q.fn.obj t).trans a,(map_heq q.fn rfl t v).trans w⟩

open SpanIso CategoricalPullback

def path (f : A ⟶ B) : A ⟶ SpanIso.model f.fn (𝟭 B) :=
  SpanIso.lift (𝟙 A) f (Iso.refl _)

def endpoint (f : A ⟶ B) := second f.fn (𝟭 B)

theorem path_equiv (f : A ⟶ B) : (path f).fn.IsEquivalence := by
  have := (triv_iff.mp (triv_first f.fn (𝟭 B))).2
  have : ((path f).fn ⋙ (first f.fn (𝟭 B)).fn).IsEquivalence :=
    inferInstanceAs (𝟭 A.obj).IsEquivalence
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (first f.fn (𝟭 B)).fn

theorem endpoint_fib (f : A ⟶ B) : Fib (endpoint f) := by
  intro x y e
  change f.fn ⊡ (𝟭 B) at x
  change x.snd ≅ y at e
  let t : f.fn ⊡ (𝟭 B) := ⟨x.fst,y,x.iso.trans e⟩
  let u : x ≅ t := CategoricalPullback.mkIso (Iso.refl _) e (by
    change f.fn.map (𝟙 x.fst) ≫ (x.iso.hom ≫ e.hom) = x.iso.hom ≫ e.hom
    rw [f.fn.map_id, Category.id_comp])
  exact ⟨t,u,rfl,HEq.rfl⟩

theorem factor₂ (f : A ⟶ B) :
    ∃ (T : Model.{u}) (i : A ⟶ T) (p : T ⟶ B),
      i ≫ p = f ∧ Cof i ∧ i.fn.IsEquivalence ∧ Fib p := by
  let g := path f
  let i := inclusion g
  let q := projection g
  obtain ⟨hq,eq⟩ := triv_iff.mp (trivial g)
  have : (i.fn ⋙ q.fn).IsEquivalence := path_equiv f
  refine ⟨_,i,q ≫ endpoint f,rfl,inclusion_cof g,?_,fib_comp hq (endpoint_fib f)⟩
  exact CategoryTheory.Functor.isEquivalence_of_comp_right _ q.fn

end Model

/- Push an isomorphism forward along a fibration. The resulting map of
categories of triples is a trivial fibration, so its lifting property
can impose both the restriction and the image of a lifted isomorphism. -/
namespace Transport

open SpanIso
variable {A B X Y : Model.{u}} (F : B ⥤ X) [PreservesFiniteLimits F]

abbrev Path := model F (𝟭 X)
abbrev base := first F (𝟭 X)
abbrev target := second F (𝟭 X)

def pack (i : A ⟶ B) (g : A ⟶ X) (e : i.fn ⋙ F ≅ g.fn) : A ⟶ Path F :=
  SpanIso.lift i g e

def read (m : A ⟶ Path F) : (m ≫ base F).fn ⋙ F ≅ (m ≫ target F).fn :=
  CategoryTheory.Functor.isoWhiskerLeft m.fn (comparison F (𝟭 X))

lemma ext {i j : A ⟶ B} {g k : A ⟶ X} {a : i.fn ⋙ F ≅ g.fn} {b : j.fn ⋙ F ≅ k.fn}
    (h : i = j) (t : g = k) (e : HEq a.hom b.hom) :
    pack F i g a = pack F j k b := by
  subst j k
  rw [show a = b from Iso.ext (eq_of_heq e)]

lemma read_heq {m n : A ⟶ Path F} (h : m = n) : HEq (read F m).hom (read F n).hom := by
  subst n
  rfl

variable (p : X ⟶ Y)

def push : Path F ⟶ Path (F ⋙ p.fn) :=
  pack (F ⋙ p.fn) (base F) (target F ≫ p)
    (CategoryTheory.Functor.isoWhiskerRight (comparison F (𝟭 X)) p.fn)

lemma trivial (h : Model.Fib p) : Model.Triv (push F p) := by
  have e : (base (F ⋙ p.fn)).fn.IsEquivalence :=
    (Model.triv_iff.mp (Model.triv_first _ (𝟭 Y.obj))).2
  have ec : ((push F p).fn ⋙ (base (F ⋙ p.fn)).fn).IsEquivalence :=
    (Model.triv_iff.mp (Model.triv_first F (𝟭 X.obj))).2
  have : (push F p).fn.IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_comp_right _ (base (F ⋙ p.fn)).fn
  refine ⟨inferInstance,inferInstance,?_⟩
  intro y
  change CategoricalPullback (F ⋙ p.fn) (𝟭 Y.obj) at y
  obtain ⟨x,a,e',w⟩ := h (F.obj y.fst) y.snd y.iso
  let z : CategoricalPullback F (𝟭 X.obj) := ⟨y.fst,x,a⟩
  refine ⟨z,?_⟩
  exact SpanIso.obj_ext (U := (push F p).fn.obj z) (V := y) rfl e' w

theorem lift {i : A ⟶ B} {g : A ⟶ X} {k : B ⟶ Y}
    (hi : Model.Cof i) (hp : Model.Fib p) (sq : g ≫ p = i ≫ k)
    (a : i.fn ⋙ F ≅ g.fn) (b : F ⋙ p.fn ≅ k.fn)
    (w : HEq (CategoryTheory.Functor.whiskerRight a.hom p.fn)
      (CategoryTheory.Functor.whiskerLeft i.fn b.hom)) :
    ∃ (m : B ⟶ X) (e : F ≅ m.fn), i ≫ m = g ∧ m ≫ p = k ∧
      HEq (CategoryTheory.Functor.whiskerLeft i.fn e.hom) a.hom ∧
      HEq (CategoryTheory.Functor.whiskerRight e.hom p.fn) b.hom := by
  let l := pack F i g a
  let r := pack (F ⋙ p.fn) (𝟙 B) k b
  have s : CommSq l i (push F p) r :=
    ⟨ext (F ⋙ p.fn) (i := i) (j := i ≫ 𝟙 B) (g := g ≫ p) (k := i ≫ k)
      (a := CategoryTheory.Functor.isoWhiskerRight a p.fn)
      (b := CategoryTheory.Functor.isoWhiskerLeft i.fn b) rfl sq w⟩
  have := hi _ (trivial F p hp)
  let c := s.lift
  have hl : i ≫ c = l := s.fac_left
  have hr : c ≫ push F p = r := s.fac_right
  have hc : c ≫ base F = 𝟙 B :=
    congrArg (fun m => m ≫ base (F ⋙ p.fn)) hr
  let m := c ≫ target F
  have t : (c ≫ base F).fn ⋙ F = F :=
    congrArg (fun d : B ⟶ B => d.fn ⋙ F) hc
  let e : F ≅ m.fn := (eqToIso t.symm).trans (read F c)
  have he : HEq e.hom (read F c).hom := by
    exact (show ∀ {L R : B ⥤ X} (h : L = R) (v : L ≅ m.fn),
      HEq ((eqToIso h.symm).trans v).hom v.hom from by
        rintro L R rfl v
        simp) t (read F c)
  refine ⟨m,e,congrArg (fun d => d ≫ target F) hl,
    congrArg (fun d => d ≫ target (F ⋙ p.fn)) hr,?_,?_⟩
  · exact (map_heq ((CategoryTheory.Functor.whiskeringLeft A.obj B.obj X.obj).obj i.fn)
      t.symm rfl he).trans (read_heq F hl)
  · exact (map_heq ((CategoryTheory.Functor.whiskeringRight B.obj X.obj Y.obj).obj p.fn)
      t.symm rfl he).trans (read_heq (F ⋙ p.fn) hr)

end Transport

namespace Model

variable {A B X Y : Model.{u}} {i : A ⟶ B} {p : X ⟶ Y}

lemma extend_nat_iso (i : A ⟶ B) [i.fn.IsEquivalence] {U V : B ⥤ Y}
    {W : A ⥤ Y} (t : W = i.fn ⋙ V) (a : i.fn ⋙ U ≅ W) :
    ∃ b : U ≅ V, HEq a.hom (CategoryTheory.Functor.whiskerLeft i.fn b.hom) := by
  subst W
  let J := (CategoryTheory.Functor.whiskeringLeft A.obj B.obj Y.obj).obj i.fn
  exact ⟨J.preimageIso (X := U) (Y := V) a, heq_of_eq (J.map_preimage a.hom).symm⟩

lemma lift_weak_cof (hi : Cof i) (e : i.fn.IsEquivalence) (hp : Fib p) :
    HasLiftingProperty i p := by
  constructor
  intro g k sq
  let F := i.fn.asEquivalence.inverse ⋙ g.fn
  let a : i.fn ⋙ F ≅ g.fn :=
    CategoryTheory.Functor.isoWhiskerRight i.fn.asEquivalence.unitIso.symm g.fn
  obtain ⟨b,hb⟩ := extend_nat_iso (Y := Y) i (U := F ⋙ p.fn) (V := k.fn)
    (W := g.fn ⋙ p.fn) (fn_eq sq.w) (CategoryTheory.Functor.isoWhiskerRight a p.fn)
  obtain ⟨m,_,h,k',_⟩ := Transport.lift F p hi hp sq.w a b hb
  exact CommSq.HasLift.mk' ⟨m,h,k'⟩

open Bicategory

lemma lift_iso (hi : Cof i) (hp : Fib p) : LiftsIsos Model.{u} i p := by
  intro f g k sq a b h
  let a' : i.fn ⋙ f.fn ≅ g.fn :=
    ⟨a.hom,a.inv,a.hom_inv_id,a.inv_hom_id⟩
  let b' : f.fn ⋙ p.fn ≅ k.fn :=
    ⟨b.hom,b.inv,b.hom_inv_id,b.inv_hom_id⟩
  obtain ⟨m,e,s,t,u,v⟩ := Transport.lift f.fn p hi hp sq a' b' h
  exact ⟨m, ⟨e.hom,e.inv,e.hom_inv_id,e.inv_hom_id⟩,s,t,u,v⟩

lemma compare_pre (i : A ⟶ B) (p : X ⟶ Y) (h : i.fn.IsEquivalence)
    (l : HasLiftingProperty i p) : TrivialComparison Model.{u} i p := by
  refine ⟨l,?_⟩
  intro f k a b w
  let J := (CategoryTheory.Functor.whiskeringLeft A.obj B.obj X.obj).obj i.fn
  let K := (CategoryTheory.Functor.whiskeringLeft A.obj B.obj Y.obj).obj i.fn
  let e : f.fn ⟶ k.fn := J.preimage (X := f.fn) (Y := k.fn) a
  have t : i ◁ (show f ⟶ k from e) = a := J.map_preimage a
  refine ⟨e, ⟨t, ?_⟩, ?_⟩
  · apply K.map_injective (X := f.fn ⋙ p.fn) (Y := k.fn ⋙ p.fn)
    change (i ◁ (show f ⟶ k from e)) ▷ p = i ◁ b
    rw [t]
    exact eq_of_heq w
  · intro d hd
    exact J.map_injective (X := f.fn) (Y := k.fn) (hd.1.trans t.symm)

lemma compare_post (i : A ⟶ B) (p : X ⟶ Y) (h : p.fn.IsEquivalence)
    (l : HasLiftingProperty i p) : TrivialComparison Model.{u} i p := by
  refine ⟨l,?_⟩
  intro f k a b w
  let J := (CategoryTheory.Functor.whiskeringRight B.obj X.obj Y.obj).obj p.fn
  let K := (CategoryTheory.Functor.whiskeringRight A.obj X.obj Y.obj).obj p.fn
  let e : f.fn ⟶ k.fn := J.preimage (X := f.fn) (Y := k.fn) b
  have t : (show f ⟶ k from e) ▷ p = b := J.map_preimage b
  refine ⟨e, ⟨?_, t⟩, ?_⟩
  · apply K.map_injective (X := i.fn ⋙ f.fn) (Y := i.fn ⋙ k.fn)
    change i ◁ ((show f ⟶ k from e) ▷ p) = a ▷ p
    rw [t]
    exact (eq_of_heq w).symm
  · intro d hd
    exact J.map_injective (X := f.fn) (Y := k.fn) (hd.2.trans t.symm)

end Model

namespace Model

open HomotopicalAlgebra

variable {A B X Y : Model.{u}} {f : A ⟶ B} {g : X ⟶ Y}

lemma fib_at (h : Fib g) (x : X) {a b : Y} (e : g.fn.obj x = a) (p : a ≅ b) :
    ∃ (z : X) (v : x ≅ z), g.fn.obj z = b ∧ HEq (g.fn.map v.hom) p.hom := by
  subst a
  exact h x b p

lemma exists_iso {x x' z : A} (e : x' = x) (p : x' ≅ z) :
    ∃ a : x ≅ z, HEq a.hom p.hom := by
  subst x'
  exact ⟨p,HEq.rfl⟩

lemma fib_retract (h : RetractArrow f g) (hg : Fib g) : Fib f := by
  intro x y e
  obtain ⟨z,v,hz,he⟩ := fib_at hg (h.i.left.fn.obj x)
    (fn_obj_eq (fn_eq h.i_w) x) (h.i.right.fn.mapIso e)
  obtain ⟨a,ha⟩ := exists_iso (x := x) (x' := h.r.left.fn.obj (h.i.left.fn.obj x))
    (fn_obj_eq (fn_eq h.retract_left) x) (h.r.left.fn.mapIso v)
  refine ⟨_,a,?_,?_⟩
  · exact (fn_obj_eq (fn_eq h.r_w) z).trans ((congrArg h.r.right.fn.obj hz).trans
      (fn_obj_eq (fn_eq h.retract_right) y))
  · exact (map_heq f.fn (fn_obj_eq (fn_eq h.retract_left) x).symm rfl ha).trans
      ((fn_map_heq (fn_eq h.r_w) v.hom).trans
      ((map_heq h.r.right.fn (fn_obj_eq (fn_eq h.i_w) x) hz he).trans
        (fn_map_heq (fn_eq h.retract_right) e.hom)))

lemma eqv_retract (h : RetractArrow f g) (hg : g.fn.IsEquivalence) : f.fn.IsEquivalence := by
  let G := g.fn.asEquivalence
  let u := h.i.right.fn ⋙ G.inverse ⋙ h.r.left.fn
  have e : h.i.left.fn ⋙ g.fn = f.fn ⋙ h.i.right.fn := fn_eq h.i_w
  have t : h.r.left.fn ⋙ f.fn = g.fn ⋙ h.r.right.fn := fn_eq h.r_w
  refine CategoryTheory.Functor.IsEquivalence.mk' u ?_ ?_
  · let a := CategoryTheory.Functor.isoWhiskerRight
      (CategoryTheory.Functor.isoWhiskerLeft h.i.left.fn G.unitIso) h.r.left.fn
    exact (eqToIso (fn_eq h.retract_left).symm).trans (a.trans (eqToIso
      (congrArg (fun l => l ⋙ G.inverse ⋙ h.r.left.fn) e)))
  · let b := CategoryTheory.Functor.isoWhiskerLeft h.i.right.fn
      (CategoryTheory.Functor.isoWhiskerRight G.counitIso h.r.right.fn)
    exact (eqToIso (congrArg (fun l => h.i.right.fn ⋙ G.inverse ⋙ l) t)).trans
      (b.trans (eqToIso (fn_eq h.retract_right)))

instance weak : CategoryWithWeakEquivalences Model.{u} :=
  ⟨fun _ _ f => f.fn.IsEquivalence⟩

instance fib : CategoryWithFibrations Model.{u} := ⟨fun _ _ f => Fib f⟩
instance cof : CategoryWithCofibrations Model.{u} := ⟨fun _ _ f => Cof f⟩

instance twoThree : (weakEquivalences Model.{u}).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg := by
    change f.fn.IsEquivalence at hf
    change g.fn.IsEquivalence at hg
    exact inferInstanceAs (f.fn ⋙ g.fn).IsEquivalence
  of_postcomp f g hg e := by
    change g.fn.IsEquivalence at hg
    change (f.fn ⋙ g.fn).IsEquivalence at e
    exact CategoryTheory.Functor.isEquivalence_of_comp_right f.fn g.fn
  of_precomp f g hf e := by
    change f.fn.IsEquivalence at hf
    change (f.fn ⋙ g.fn).IsEquivalence at e
    exact CategoryTheory.Functor.isEquivalence_of_comp_left f.fn g.fn

instance : (weakEquivalences Model.{u}).IsStableUnderRetracts :=
  ⟨fun h => eqv_retract h⟩

instance : (fibrations Model.{u}).IsStableUnderRetracts :=
  ⟨fun h => fib_retract h⟩

instance : (cofibrations Model.{u}).IsStableUnderRetracts :=
  MorphismProperty.llp_isStableUnderRetracts (C := Model.{u}) (fun _ _ p => Triv p)

instance quillen : ModelCategory Model.{u} where
  categoryWithFibrations := fib
  categoryWithCofibrations := cof
  categoryWithWeakEquivalences := weak
  cm4a i p hi ei hp := lift_weak_cof hi.mem ei.mem hp.mem
  cm4b i p hi hp ep := (show Cof i from hi.mem) p (triv_iff.mpr ⟨hp.mem,ep.mem⟩)
  cm5a := by
    constructor
    intro A B f
    obtain ⟨T,i,p,h,a,b,c⟩ := factor₂ f
    exact ⟨⟨T,i,p,h,⟨a,b⟩,c⟩⟩
  cm5b := by
    constructor
    intro A B f
    exact ⟨⟨_,Factor.inclusion f,Factor.projection f,rfl,inclusion_cof f,
      triv_iff.mp (Factor.trivial f)⟩⟩

theorem proper : BothProper Model.{u} :=
  ⟨fun _ _ _ _ _ _ _ _ h i w => ⟨leftProper h i.mem w.mem⟩,
    fun _ _ _ _ _ _ _ _ h p w => ⟨rightProper h p.mem w.mem⟩⟩

theorem compatible : FolkCompatibility Model.{u} := by
  intro A B X Y i p hi hp
  refine ⟨lift_iso hi.mem hp.mem,?_⟩
  rintro (e|e)
  · exact compare_pre i p e.mem (lift_weak_cof hi.mem e.mem hp.mem)
  · exact compare_post i p e.mem ((show Cof i from hi.mem) p (triv_iff.mpr ⟨hp.mem,e.mem⟩))

end Model

namespace Model

open HomotopicalAlgebra

theorem fibrant (A : Model.{u}) : IsFibrant A := by
  let T := ⊤_ Model.{u}
  let p : A ⟶ T := terminal.from A
  let : Unique T.obj := Types.isTerminalEquivUnique _ (terminalIsTerminal.isTerminalObj points)
  let : Unique (Cell T) := Types.isTerminalEquivUnique _ (terminalIsTerminal.isTerminalObj arrows)
  refine ⟨show Fib p from ?_⟩
  intro a y e
  refine ⟨a,Iso.refl _,Subsingleton.elim _ _,?_⟩
  have h : (⟨_,_,p.fn.map (𝟙 a)⟩ : Cell T) = ⟨_,_,e.hom⟩ := Subsingleton.elim _ _
  exact (Cell.mk.inj h).2.2

lemma flexible {A B : Model.{u}} (h : IsCofibrant A) (F : A ⥤ B) [PreservesFiniteLimits F] :
    ∃ f : A ⟶ B, Nonempty (f.fn ≅ F) := by
  let p := SpanIso.first F (𝟭 B.obj)
  have := (show Cof (initial.to A) from h.mem) p (triv_first F (𝟭 B.obj))
  have sq : CommSq (initial.to _) (initial.to A) p (𝟙 A) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let k := sq.lift ≫ SpanIso.second F (𝟭 B.obj)
  have e : (sq.lift ≫ p).fn ⋙ F = F :=
    congrArg (fun m : A ⟶ A => m.fn ⋙ F) sq.fac_right
  exact ⟨k,⟨((CategoryTheory.Functor.isoWhiskerLeft sq.lift.fn
    (SpanIso.comparison F (𝟭 B.obj))).symm.trans (eqToIso e))⟩⟩

def basicLabels : Labels.{u} :=
  ⟨PUnit,PUnit.unit,fun _ _ => PUnit.unit,fun _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩

lemma presentation (D : Cat.{u,u}) [HasFiniteLimits D] :
    ∃ B : Model.{u}, Nonempty (CategoryTheory.Equivalence B.obj D) := by
  let L := fun d : D => basicLabels.more (Σ y : D, d ⟶ y)
  have : (Tagged.forget L).EssSurj := by
    constructor
    intro y
    let t : Tagged.Rep L := {
      obj := y
      name d f := basicLabels.extra _ ⟨y,f⟩
      inj d a b e := by
        have h : (⟨y,a⟩ : Σ y : D, d ⟶ y) = ⟨y,b⟩ := basicLabels.extra_injective _ e
        exact eq_of_heq (Sigma.mk.inj h).2 }
    exact ⟨Tagged.mk L t,⟨Tagged.change L t⟩⟩
  have : (Tagged.forget L).IsEquivalence := {}
  exact ⟨⟨Tagged.Target L,Tagged.choices L,Tagged.admissible L⟩,
    ⟨(Tagged.forget L).asEquivalence⟩⟩

lemma presentable (D : Cat.{u,u}) [HasFiniteLimits D] :
    ∃ X : BifibrantObject Model.{u}, Nonempty (CategoryTheory.Equivalence X.obj.obj D) := by
  obtain ⟨B,⟨e⟩⟩ := presentation D
  let f := initial.to B
  have h : IsCofibrant (Factor.model f) := by
    have t : initial.to (Factor.model f) = Factor.inclusion f := initialIsInitial.hom_ext _ _
    rw [isCofibrant_iff,t]
    exact ⟨inclusion_cof f⟩
  have := (triv_iff.mp (Factor.trivial f)).2
  exact ⟨⟨Factor.model f,h,fibrant _⟩,
    ⟨(Factor.projection f).fn.asEquivalence.trans e⟩⟩

open Bicategory

def comparison : StrictPseudofunctor (Derived Model.{u}) Cat.{u,u} :=
  StrictPseudofunctor.mk'' {
    obj X := Cat.of (BifibrantObject.ι.obj X).obj
    map f := f.hom.fn.toCatHom
    map₂ η := CategoryTheory.NatTrans.toCatHom₂ η.hom
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      intros
      erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
      rfl
    map₂_whisker_right := by
      intros
      erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
      rfl }

theorem models : ModelsLex Model.{u} := by
  refine ⟨comparison.toPseudofunctor, ?_, ?_, ?_⟩
  · intro X
    exact (BifibrantObject.ι.obj X).limits.finite
  · intro D h
    exact presentable D
  · intro X Y
    refine ⟨?_,?_,?_,?_⟩
    · constructor
      intro f g t
      exact ⟨InducedBicategory.mkHom₂ t.toNatTrans,rfl⟩
    · constructor
      intro f g a b h
      exact InducedBicategory.hom₂_ext (congrArg Cat.Hom₂.toNatTrans h)
    · intro f
      exact f.hom.strict.lex
    · intro G hg
      obtain ⟨m,hm⟩ := @flexible (BifibrantObject.ι.obj X) (BifibrantObject.ι.obj Y)
        (show BifibrantObject Model.{u} from X).property.1 G hg
      exact ⟨InducedBicategory.mkHom m,hm⟩

end Model

/- Pointwise chosen limits give cotensors. In `detect`, compatibility
of the projections also determines the action on indexing arrows. -/
namespace Power

open CategoryTheory.Functor

variable {K : Type u} [SmallCategory K] {A B : Model.{u}}

variable (K B) in
def top : K ⥤ B := (CategoryTheory.Functor.const K).obj B.limits.one

variable (K B) in
def terminal : IsTerminal (top K B) :=
  IsTerminal.ofUniqueHom (fun F => {
    app k := B.limits.terminal.from (F.obj k)
    naturality := fun _ _ _ => B.limits.terminal.hom_ext _ _ })
    (fun _ _ => NatTrans.ext (funext fun _ => B.limits.terminal.hom_ext _ _))

variable {X Y Z : K ⥤ B} (p : X ⟶ Z) (q : Y ⟶ Z)

abbrev pc (k : K) := B.limits.cone (p.app k) (q.app k)
abbrev pl (k : K) := B.limits.limit (p.app k) (q.app k)

lemma compatibility {k l : K} (u : k ⟶ l) :
    ((pc p q k).fst ≫ X.map u) ≫ p.app l = ((pc p q k).snd ≫ Y.map u) ≫ q.app l := by
  rw [Category.assoc, Category.assoc,p.naturality,q.naturality,← Category.assoc,
    ← Category.assoc,(pc p q k).condition]

def apex : K ⥤ B where
  obj k := (pc p q k).pt
  map {k l} u := PullbackCone.IsLimit.lift (pl p q l) _ _ (compatibility p q u)
  map_id k := by
    apply PullbackCone.IsLimit.hom_ext (pl p q k)
    · rw [PullbackCone.IsLimit.lift_fst,X.map_id,Category.comp_id,Category.id_comp]
    · rw [PullbackCone.IsLimit.lift_snd,Y.map_id,Category.comp_id,Category.id_comp]
  map_comp {k l m} u v := by
    apply PullbackCone.IsLimit.hom_ext (pl p q m)
    · erw [PullbackCone.IsLimit.lift_fst, Category.assoc, PullbackCone.IsLimit.lift_fst,
        ← Category.assoc, PullbackCone.IsLimit.lift_fst, Category.assoc,X.map_comp]
    · erw [PullbackCone.IsLimit.lift_snd, Category.assoc, PullbackCone.IsLimit.lift_snd,
        ← Category.assoc, PullbackCone.IsLimit.lift_snd, Category.assoc,Y.map_comp]

def fst : apex p q ⟶ X where
  app k := (pc p q k).fst
  naturality _ _ u := PullbackCone.IsLimit.lift_fst _ _ _ (compatibility p q u)

def snd : apex p q ⟶ Y where
  app k := (pc p q k).snd
  naturality _ _ u := PullbackCone.IsLimit.lift_snd _ _ _ (compatibility p q u)

def cone : PullbackCone p q :=
  PullbackCone.mk (fst p q) (snd p q)
    (NatTrans.ext (funext fun k => (pc p q k).condition))

def limiting : IsLimit (cone p q) :=
  evaluationJointlyReflectsLimits _ (fun k =>
    (PullbackCone.isLimitMapConeEquiv (cone p q) ((evaluation _ _).obj k)).symm
      (PullbackCone.mkSelfIsLimit (pl p q k)))

variable (K B) in
def choices : Choices (K ⥤ B) where
  one := top K B
  terminal := terminal K B
  cone := cone
  limit := limiting

variable (B) in
lemma strict (k : K) : Strict (choices K B) B.limits ((evaluation K B.obj).obj k) :=
  ⟨rfl, fun _ _ => ⟨rfl, HEq.rfl, HEq.rfl⟩⟩

variable (K B) in
def model : Model.{u} where
  obj := K ⥤ B
  limits := choices K B
  good := jointly _ (fun _ : K => B) ((evaluation K B.obj).obj) (strict B)
    (fun _ _ h => NatTrans.ext (funext h))

variable (B) in
def proj (k : K) : model K B ⟶ B := ⟨(evaluation K B.obj).obj k, strict B k⟩

lemma projection_agree {U V : K ⥤ B} {a : U ⟶ X} {b : V ⟶ X}
    (e : ∀ k, U.obj k = V.obj k) (h : ∀ k, HEq (a.app k) (b.app k))
    {k l : K} (u : k ⟶ l) :
    (U.map u ≫ eqToHom (e l)) ≫ b.app l = (eqToHom (e k) ≫ V.map u) ≫ b.app l := by
  have t (j) : a.app j = eqToHom (e j) ≫ b.app j := by
    simpa using (heq_hom (e j) rfl).mp (h j)
  rw [Category.assoc, ← t, a.naturality, t k, Category.assoc, Category.assoc, b.naturality]

lemma heq_of_points {U V : K ⥤ B} {a : U ⟶ X} {b : V ⟶ X}
    (e : U = V) (h : ∀ k, HEq (a.app k) (b.app k)) : HEq a b := by
  subst V
  exact heq_of_eq (NatTrans.ext (funext fun k => eq_of_heq (h k)))

lemma detect (U : A ⥤ K ⥤ B)
    (h : ∀ k, Strict A.limits B.limits (U ⋙ (evaluation K B.obj).obj k)) :
    Strict A.limits (choices K B) U := by
  constructor
  · apply CategoryTheory.Functor.hext (fun k => (h k).one)
    intro k l u
    apply (heq_hom (h k).one (h l).one).2
    exact B.limits.terminal.hom_ext _ _
  · intro x y z f g
    let p := U.map f
    let q := U.map g
    let a := U.map (A.limits.cone f g).fst
    let b := U.map (A.limits.cone f g).snd
    have e (k) : (U.obj (A.limits.cone f g).pt).obj k = (apex p q).obj k :=
      ((h k).pb f g).1
    have ha (k) : HEq (a.app k) ((fst p q).app k) := ((h k).pb f g).2.1
    have hb (k) : HEq (b.app k) ((snd p q).app k) := ((h k).pb f g).2.2
    have t : U.obj (A.limits.cone f g).pt = apex p q := by
      refine CategoryTheory.Functor.hext e ?_
      intro k l u
      exact (heq_hom (e k) (e l)).mpr (PullbackCone.IsLimit.hom_ext (pl p q l)
        (projection_agree e ha u) (projection_agree e hb u))
    exact ⟨t,heq_of_points t ha,heq_of_points t hb⟩

open Bicategory

variable (K B)

def system : K ⥤ (model K B ⟶ B) where
  obj := proj B
  map u := (evaluation K B.obj).map u
  map_id k := (evaluation K B.obj).map_id k
  map_comp u v := (evaluation K B.obj).map_comp u v

variable (A)

def underlying : (A ⟶ B) ⥤ A ⥤ B where
  obj := Model.Map.fn
  map m := m
  map_id _ := rfl
  map_comp _ _ := rfl

def curry : (A ⟶ model K B) ⥤ K ⥤ (A ⟶ B) :=
  precomposing A (model K B) B ⋙ (whiskeringLeft K _ _).obj (system K B)

variable {K A B}

def uncurry (s : K ⥤ (A ⟶ B)) : A ⟶ model K B :=
  ⟨(s ⋙ underlying A B).flip, detect _ (fun k => (s.obj k).strict)⟩

theorem bijective (K : Type u) [SmallCategory K] (A B : Model.{u}) :
    Function.Bijective (curry K A B).obj :=
  Function.bijective_iff_has_inverse.mpr ⟨uncurry, fun _ => rfl, fun _ => rfl⟩

instance full (K : Type u) [SmallCategory K] (A B : Model.{u}) :
    (curry K A B).Full where
  map_surjective {f g} s := by
    let t := (flipFunctor K A.obj B.obj).map
      (CategoryTheory.Functor.whiskerRight s (underlying A B))
    exact ⟨t,rfl⟩

instance faithful (K : Type u) [SmallCategory K] (A B : Model.{u}) :
    (curry K A B).Faithful where
  map_injective {f g} {a b} h := by
    apply NatTrans.ext
    funext x
    apply NatTrans.ext
    funext k
    exact congrArg (fun u : (curry K A B).obj f ⟶ (curry K A B).obj g =>
      (u.app k).app x) h

end Power

/- Represent diagrams of strict maps using the category of elements.
Cotensors upgrade the ordinary universal bijections to isomorphisms
of categories by testing on all small diagram categories. -/
namespace Tensor

open Bicategory

variable (K : Type u) [SmallCategory K] (A : Model.{u})

def diagrams : Model.{u} ⥤ Type u where
  obj B := K ⥤ (A ⟶ B)
  map f := ↾(fun s => s ⋙ postcomp A f)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {K A}
variable {B : Model.{u}} {k l : K}

lemma app_heq {a b c d : A ⟶ B} {m : a ⟶ b} {n : c ⟶ d}
    (e : a = c) (f : b = d) (h : HEq m n) (x : A) :
    HEq (m.app x) (n.app x) := by
  subst c d
  rw [eq_of_heq h]

lemma arrow_heq {a b c d : A ⟶ B} {m : a ⟶ b} {n : c ⟶ d}
    (e : a = c) (f : b = d) (h : ∀ x : A, HEq (m.app x) (n.app x)) :
    HEq m n := by
  subst c d
  exact heq_of_eq (NatTrans.ext (funext fun x => eq_of_heq (h x)))

lemma component_heq {s t : K ⥤ (A ⟶ B)} (e : s = t) (u : k ⟶ l) (x : A) :
    HEq ((s.map u).app x) ((t.map u).app x) :=
  app_heq (fn_obj_eq e k) (fn_obj_eq e l) (fn_map_heq e u) x

namespace Sections

variable {J : Type u} [SmallCategory J] {F : J ⥤ Model.{u}}
    (s : ∀ j, K ⥤ (A ⟶ F.obj j))
    (h : ∀ {j i} (e : j ⟶ i), s j ⋙ postcomp A (F.map e) = s i)

include h in
def atK (k : K) : A ⟶ Diagram.model F :=
  Diagram.lift {
    pt := A
    π := {
      app j := (s j).obj k
      naturality := by
        intro j i e
        exact (fn_obj_eq (h e) k).symm } }

include h in
def map (u : k ⟶ l) : atK s h k ⟶ atK s h l :=
  show (atK s h k).fn ⟶ (atK s h l).fn from {
    app x := (⟨fun j => ((s j).map u).app x,fun e => component_heq (h e) u x⟩ :
      ((atK s h k).fn.obj x : Diagram.Pt F) ⟶ ((atK s h l).fn.obj x : Diagram.Pt F))
    naturality := fun _ _ f => Diagram.Arrow.ext (funext fun j => ((s j).map u).naturality f) }

include h in
def lift : K ⥤ (A ⟶ Diagram.model F) where
  obj := atK s h
  map := map s h
  map_id k := NatTrans.ext (funext fun x => Diagram.Arrow.ext (funext fun j =>
    congrArg (fun a : (s j).obj k ⟶ (s j).obj k => a.app x) ((s j).map_id k)))
  map_comp {k _ m} u v := NatTrans.ext (funext fun x => Diagram.Arrow.ext (funext fun j =>
    congrArg (fun a : (s j).obj k ⟶ (s j).obj m => a.app x) ((s j).map_comp u v)))

lemma unique {s t : K ⥤ (A ⟶ Diagram.model F)}
    (h : ∀ j, s ⋙ postcomp A (Diagram.proj F j) = t ⋙ postcomp A (Diagram.proj F j)) :
    s = t := by
  have e (k) : s.obj k = t.obj k := Diagram.detect (fun j => fn_obj_eq (h j) k)
  refine CategoryTheory.Functor.hext e ?_
  intro k l u
  exact arrow_heq (e k) (e l) fun x =>
    Diagram.arrow_heq (fn_obj_eq (Model.fn_eq (e k)) x) (fn_obj_eq (Model.fn_eq (e l)) x)
      (fun j => component_heq (h j) u x)

end Sections

variable (K A)

instance preserves : PreservesLimitsOfSize.{u,u} (diagrams K A) := by
  constructor
  intro J c
  constructor
  intro F
  apply preservesLimit_of_preserves_limit_cone (Diagram.universal F)
  refine Classical.choice ((Types.isLimit_iff _).2 ?_)
  intro s h
  change ∀ j, K ⥤ (A ⟶ F.obj j) at s
  have e : ∀ {j i} (f : j ⟶ i), s j ⋙ postcomp A (F.map f) = s i := fun f => h f
  exact ⟨Sections.lift s e, fun _ => rfl, fun t ht => Sections.unique ht⟩

abbrev Index := (diagrams K A).Elements
abbrev vertices (s : Index K A) := s.1
abbrev input := (Σ (_ : K) (x y : A), x ⟶ y) ⊕ (Σ (k l : K) (_ : k ⟶ l), A.obj)
abbrev diagram (s : Index K A) : K ⥤ (A ⟶ vertices K A s) := s.2

def seed : input K A → Families.Cell (vertices K A)
  | .inl ⟨k,x,y,f⟩ =>
    ⟨fun s => ((diagram K A s).obj k).fn.obj x,
     fun s => ((diagram K A s).obj k).fn.obj y,
     fun s => ((diagram K A s).obj k).fn.map f⟩
  | .inr ⟨k,l,u,x⟩ =>
    ⟨fun s => ((diagram K A s).obj k).fn.obj x,
     fun s => ((diagram K A s).obj l).fn.obj x,
     fun s => ((diagram K A s).map u).app x⟩

end Tensor

namespace Tensor

open Bicategory Families
variable {K : Type u} [SmallCategory K] {A B : Model.{u}} {k l m : K}
variable {I : Type (u+1)} {V : I → Model.{u}} {R : Type u} {r : R → Cell V}

lemma joint {f g : A ⟶ Families.model r} {a b : f ⟶ g}
    (h : ∀ i, a ▷ project r i = b ▷ project r i) : a = b := by
  apply NatTrans.ext
  funext x
  exact mor_ext _ _ fun i => congrArg
    (fun u : f ≫ project r i ⟶ g ≫ project r i => u.app x) (h i)

lemma natural_of_heq {f g : A ⟶ B} {a : f ⟶ g} {u v : A ⟶ B}
    (e : u = f) (d : v = g) (t : ∀ x, u.fn.obj x ⟶ v.fn.obj x)
    (h : ∀ x, HEq (t x) (a.app x)) {x y : A} (p : x ⟶ y) :
    u.fn.map p ≫ t y = t x ≫ v.fn.map p := by
  subst u v
  rw [eq_of_heq (h x),eq_of_heq (h y)]
  exact a.naturality p

lemma assemble_cell (f g : A ⟶ Families.model r) (u v : ∀ i, A ⟶ V i)
    (a : ∀ i, u i ⟶ v i) (e : ∀ i, f ≫ project r i = u i)
    (d : ∀ i, g ≫ project r i = v i)
    (h : ∀ x : A, Gen r (X := fun i => (u i).fn.obj x)
      (Y := fun i => (v i).fn.obj x) (fun i => (a i).app x)) :
    ∃ b : f ⟶ g, ∀ i, HEq (b ▷ project r i) (a i) := by
  have witness (x : A) : ∃ b : f.fn.obj x ⟶ g.fn.obj x,
      ∀ i, HEq ((ev r i).map b) ((a i).app x) := by
    obtain ⟨m,hm⟩ := realize_arrow (seed := r) (x := f.fn.obj x) (y := g.fn.obj x)
      (p := ⟨fun i => (u i).fn.obj x,fun i => (v i).fn.obj x,fun i => (a i).app x⟩)
      (h x) (funext fun i => fn_obj_eq (Model.fn_eq (e i)) x)
      (funext fun i => fn_obj_eq (Model.fn_eq (d i)) x)
    exact ⟨m, cell_val hm⟩
  choose t ht using witness
  have nat {x y : A} (p : x ⟶ y) : f.fn.map p ≫ t y = t x ≫ g.fn.map p := by
    apply mor_ext
    intro i
    erw [(ev r i).map_comp, (ev r i).map_comp]
    exact natural_of_heq (a := a i) (e i) (d i) (fun x => (ev r i).map (t x)) (fun x => ht x i) p
  let b : f.fn ⟶ g.fn := ⟨t,fun _ _ p => nat p⟩
  exact ⟨b,fun i => arrow_heq (e i) (d i) fun x => ht x i⟩

lemma id_heq {x y : A ⟶ B} (e : x = y) : HEq (𝟙 x) (𝟙 y) := by subst y; rfl

lemma comp_heq {x y z x' y' z' : A ⟶ B} {f : x ⟶ y} {g : y ⟶ z}
    {f' : x' ⟶ y'} {g' : y' ⟶ z'} (a : x = x') (b : y = y') (c : z = z')
    (u : HEq f f') (v : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst x' y' z'
  rw [eq_of_heq u,eq_of_heq v]

variable (K A)

lemma initial_family : ∃ t : K ⥤ (A ⟶ Families.model (seed K A)),
    ∀ s : Index K A, t ⋙ postcomp A (project (seed K A) s) = diagram K A s := by
  have objects (k : K) : ∃ a : A ⟶ Families.model (seed K A),
      ∀ s : Index K A, a ≫ project (seed K A) s = (diagram K A s).obj k :=
    assemble (seed := seed K A) (S := A) (fun s => (diagram K A s).obj k)
      (fun {x y} f => Gen.leaf (seed := seed K A) (.inl ⟨k,x,y,f⟩))
  choose a ha using objects
  have cells {k l : K} (u : k ⟶ l) :
      ∃ b : a k ⟶ a l, ∀ s : Index K A,
        HEq (b ▷ project (seed K A) s) ((diagram K A s).map u) :=
    assemble_cell (r := seed K A) (a k) (a l)
      (fun s => (diagram K A s).obj k) (fun s => (diagram K A s).obj l)
      (fun s => (diagram K A s).map u) (ha k) (ha l)
      (fun x => Gen.leaf (seed := seed K A) (.inr ⟨k,l,u,x⟩))
  let b {k l : K} (u : k ⟶ l) := (cells u).choose
  have hb {k l : K} (u : k ⟶ l) := (cells u).choose_spec
  let t : K ⥤ (A ⟶ Families.model (seed K A)) := {
    obj := a
    map := b
    map_id k := by
      apply joint
      intro s
      rw [id_whiskerRight]
      exact eq_of_heq ((hb (𝟙 k) s).trans
        ((heq_of_eq ((diagram K A s).map_id k)).trans (id_heq (ha k s)).symm))
    map_comp {k l m} u v := by
      apply joint
      intro s
      rw [comp_whiskerRight]
      exact eq_of_heq ((hb (u ≫ v) s).trans
        ((heq_of_eq ((diagram K A s).map_comp u v)).trans
          (comp_heq (ha k s) (ha l s) (ha m s) (hb u s) (hb v s)).symm)) }
  exact ⟨t, fun s => CategoryTheory.Functor.hext (fun k => ha k s) (fun _ _ u => hb u s)⟩

lemma initial : HasInitial (Index K A) := by
  obtain ⟨t,h⟩ := initial_family K A
  let T : Index K A := ⟨Families.model (seed K A),t⟩
  exact hasInitial_of_weakly_initial_and_hasWideEqualizers (T := T)
    fun s => ⟨⟨project (seed K A) s,h s⟩⟩

def represent (T : Model.{u}) (t : K ⥤ (A ⟶ T)) (Y : Model.{u}) :
    (T ⟶ Y) ⥤ K ⥤ (A ⟶ Y) :=
  postcomposing A T Y ⋙ (CategoryTheory.Functor.whiskeringLeft K _ _).obj t

theorem ordinary : ∃ (T : Model.{u}) (t : K ⥤ (A ⟶ T)),
    ∀ Y, Function.Bijective (represent K A T t Y).obj := by
  have := initial K A
  let E := ⊥_ (Index K A)
  let c := CategoryTheory.Functor.Elements.corepresentableByOfIsInitial
    (F := diagrams K A) (E := E) initialIsInitial
  exact ⟨E.1,E.2, fun Y => (c.homEquiv (Y := Y)).bijective⟩

open CategoryTheory.Functor

def reverse : (K ⥤ (A ⟶ B)) ⥤ (A ⟶ Power.model K B) where
  obj := Power.uncurry
  map s := (flipFunctor K A.obj B.obj).map
    (CategoryTheory.Functor.whiskerRight s (Power.underlying A B))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma flip_bijective {L : Type u} [SmallCategory L] :
    Function.Bijective (fun d : K ⥤ (A ⟶ Power.model L B) =>
      (d ⋙ Power.curry L A B).flip) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun d => d.flip ⋙ reverse L A, fun _ => rfl, fun _ => rfl⟩

lemma fully {U V : Type u} [SmallCategory U] [SmallCategory V] (G : U ⥤ V)
    (h : ∀ (L : Type u) [SmallCategory L], Function.Bijective (fun d : L ⥤ U => d ⋙ G)) :
    G.Full ∧ G.Faithful := by
  obtain ⟨H,e⟩ := (h V).surjective (𝟭 V)
  change H ⋙ G = 𝟭 V at e
  have a : G ⋙ H = 𝟭 U := (h U).injective (congrArg (fun d => G ⋙ d) e)
  have : G.IsEquivalence :=
    CategoryTheory.Functor.IsEquivalence.mk' H (eqToIso a.symm) (eqToIso e)
  exact ⟨inferInstance,inferInstance⟩

theorem enriched (T : Model.{u}) (t : K ⥤ (A ⟶ T))
    (h : ∀ Y, Function.Bijective (represent K A T t Y).obj) (Y : Model.{u}) :
    (represent K A T t Y).Full ∧ (represent K A T t Y).Faithful := by
  apply fully
  intro L c
  have b := (flip_bijective (B := Y) K A (L := L)).comp (h (Power.model L Y))
  let g := fun d : L ⥤ (T ⟶ Y) => d ⋙ represent K A T t Y
  have e : Function.Bijective (g ∘ (Power.curry L T Y).obj) := b
  have p := Power.bijective L T Y
  constructor
  · intro d d' hd
    obtain ⟨x,rfl⟩ := p.surjective d
    obtain ⟨y,rfl⟩ := p.surjective d'
    exact congrArg _ (e.injective hd)
  · intro d
    obtain ⟨x,hx⟩ := e.surjective d
    exact ⟨_,hx⟩

end Tensor

theorem powers : CatPowers Model.{u} := by
  intro K X
  obtain ⟨T,t,h⟩ := Tensor.ordinary K X
  exact ⟨⟨T,t,fun Y => ⟨h Y,Tensor.enriched K X T t h Y⟩⟩,
    ⟨Power.model K X,Power.system K X,fun Y =>
      ⟨Power.bijective K Y X,Power.full K Y X,Power.faithful K Y X⟩⟩⟩

end LexModel

end

theorem OMA.solution : type_of% @OMA.S_mo_365536.main := by
  exact ⟨LexModel.Model, inferInstance, inferInstance, LexModel.Model.quillen,
    inferInstance, inferInstance, LexModel.Model.proper, LexModel.powers,
    LexModel.Model.compatible, LexModel.Model.models⟩
