import OMAStatements.S_mo_475990

open CategoryTheory CategoryTheory.Limits

namespace OMA.MO475990

universe u

open OMA.S_mo_475990

variable {B : Cat.{u,u}}

-- Split the objects and arrows of a category over B by their images in B.
structure Graded (B : Cat.{u,u}) where
  Obj : B → Type u
  Hom : {a b : B} → (a ⟶ b) → Obj a → Obj b → Type u
  id : ∀ {a} (x : Obj a), Hom (𝟙 a) x x
  comp : ∀ {a b c} {f : a ⟶ b} {g : b ⟶ c} {x : Obj a} {y : Obj b} {z : Obj c},
    Hom f x y → Hom g y z → Hom (f ≫ g) x z
  id_comp : ∀ {a b} {f : a ⟶ b} {x : Obj a} {y : Obj b} (k : Hom f x y),
    (Category.id_comp f) ▸ comp (id x) k = k
  comp_id : ∀ {a b} {f : a ⟶ b} {x : Obj a} {y : Obj b} (k : Hom f x y),
    (Category.comp_id f) ▸ comp k (id y) = k
  assoc : ∀ {a b c d} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {x : Obj a} {y : Obj b} {z : Obj c} {w : Obj d}
    (k : Hom f x y) (l : Hom g y z) (m : Hom h z w),
    (Category.assoc f g h) ▸ comp (comp k l) m = comp k (comp l m)

namespace Graded

def reindex (P : Graded B) {a b : B} {f g : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (e : f = g) (k : P.Hom f x y) : P.Hom g x y := e ▸ k

@[simp] theorem reindex_rfl (P : Graded B) {a b : B} {f : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (k : P.Hom f x y) : P.reindex rfl k = k := rfl

structure Map (P Q : Graded B) where
  obj : ∀ {b}, P.Obj b → Q.Obj b
  map : ∀ {a b} {f : a ⟶ b} {x : P.Obj a} {y : P.Obj b}, P.Hom f x y → Q.Hom f (obj x) (obj y)
  map_id : ∀ {a} (x : P.Obj a), map (P.id x) = Q.id (obj x)
  map_comp : ∀ {a b c} {f : a ⟶ b} {g : b ⟶ c} {x : P.Obj a} {y : P.Obj b} {z : P.Obj c}
    (k : P.Hom f x y) (l : P.Hom g y z), map (P.comp k l) = Q.comp (map k) (map l)

theorem Map.ext' {P Q : Graded B} {F G : Map P Q}
    (ho : @F.obj = @G.obj) (hm : HEq (@F.map) (@G.map)) : F = G := by
  cases F; cases G; cases ho; cases hm; rfl

instance : Category (Graded B) where
  Hom := Map
  id P := ⟨fun x => x, fun k => k, fun _ => rfl, fun _ _ => rfl⟩
  comp F G :=
    ⟨fun x => G.obj (F.obj x), fun k => G.map (F.map k),
      fun x => by rw [F.map_id, G.map_id],
      fun k l => by rw [F.map_comp, G.map_comp]⟩

theorem lift_reindex_val {B E : Cat.{u,u}} {p : E ⥤ B}
    {a b : B} {f g : a ⟶ b} {x : p.Fiber a} {y : p.Fiber b}
    (h : f = g) (k : Lift p f x y) :
    ((h ▸ k : Lift p g x y)).val = k.val := by cases h; rfl

abbrev ofProjection {E : Cat.{u,u}} (p : E ⥤ B) : Graded B where
  Obj := p.Fiber
  Hom f x y := Lift p f x y
  id x := ⟨𝟙 x.val, IsHomLift.id x.property⟩
  comp k l := ⟨k.val ≫ l.val, by have := k.property; have := l.property; infer_instance⟩
  id_comp k := Subtype.ext ((lift_reindex_val _ _).trans (Category.id_comp _))
  comp_id k := Subtype.ext ((lift_reindex_val _ _).trans (Category.comp_id _))
  assoc k l m := Subtype.ext ((lift_reindex_val _ _).trans (Category.assoc _ _ _))

abbrev ofSlice (X : Over B) : Graded B := ofProjection X.hom.toFunctor

theorem reindex_heq (P : Graded B) {a b : B} {f g : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (e : f = g) (k : P.Hom f x y) : HEq (P.reindex e k) k := by cases e; rfl

structure Total (P : Graded B) where
  grade : B
  value : P.Obj grade

instance (P : Graded B) : Category P.Total where
  Hom x y := Σ f : x.1 ⟶ y.1, P.Hom f x.2 y.2
  id x := ⟨𝟙 _, P.id x.2⟩
  comp k l := ⟨k.1 ≫ l.1, P.comp k.2 l.2⟩
  id_comp k := Sigma.ext (Category.id_comp _) ((P.reindex_heq (Category.id_comp _) _).symm.trans
    (heq_of_eq (P.id_comp k.2)))
  comp_id k := Sigma.ext (Category.comp_id _) ((P.reindex_heq (Category.comp_id _) _).symm.trans
    (heq_of_eq (P.comp_id k.2)))
  assoc k l m := Sigma.ext (Category.assoc _ _ _) ((P.reindex_heq (Category.assoc _ _ _) _).symm.trans
    (heq_of_eq (P.assoc k.2 l.2 m.2)))

abbrev proj (P : Graded B) : P.Total ⥤ B where
  obj x := x.1
  map k := k.1

def toSlice (P : Graded B) : Over B := Over.mk P.proj.toCatHom

abbrev Map.total {P Q : Graded B} (F : Map P Q) : P.Total ⥤ Q.Total where
  obj x := ⟨x.1, F.obj x.2⟩
  map k := ⟨k.1, F.map k.2⟩
  map_id x := congrArg (Sigma.mk (𝟙 x.1)) (F.map_id x.2)
  map_comp k l := congrArg (Sigma.mk (k.1 ≫ l.1)) (F.map_comp k.2 l.2)

abbrev toSliceFunctor : Graded B ⥤ Over B where
  obj := toSlice
  map F := Over.homMk (Map.total F).toCatHom (by rfl)
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl


theorem comp_lift {D E : Cat.{u,u}} (F : D ⥤ E) (q : E ⥤ B)
    {a b : B} {x y : D} {f : a ⟶ b} {k : x ⟶ y}
    (hk : (F ⋙ q).IsHomLift f k) : q.IsHomLift f (F.map k) := by
  cases hk
  exact .map _

def ofMap {D E : Cat.{u,u}} (F : D ⥤ E) (q : E ⥤ B) :
    ofProjection (F ⋙ q) ⟶ ofProjection q where
  obj x := ⟨F.obj x.val, x.property⟩
  map k := ⟨F.map k.val, comp_lift F q k.property⟩
  map_id _ := Subtype.ext (F.map_id _)
  map_comp k l := Subtype.ext (F.map_comp k.val l.val)

def ofMapEq {D E : Cat.{u,u}} (F : D ⥤ E) (p : D ⥤ B) (q : E ⥤ B)
    (h : F ⋙ q = p) : ofProjection p ⟶ ofProjection q := h ▸ ofMap F q

theorem ofMapEq_comp {C D E : Cat.{u,u}} (F : C ⥤ D) (G : D ⥤ E)
    (p : C ⥤ B) (q : D ⥤ B) (r : E ⥤ B) (hF : F ⋙ q = p) (hG : G ⋙ r = q) :
    ofMapEq (F ⋙ G) p r (by rw [Functor.assoc, hG, hF]) =
      ofMapEq F p q hF ≫ ofMapEq G q r hG := by
  subst q p
  rfl

abbrev fromSliceFunctor : Over B ⥤ Graded B where
  obj := ofSlice
  map F := ofMapEq F.left.toFunctor _ _ (congrArg Cat.Hom.toFunctor (Over.w F))
  map_id _ := rfl
  map_comp _ _ := ofMapEq_comp _ _ _ _ _ _ _

def pack (P : Graded B) : P ⟶ ofProjection (E := Cat.of P.Total) P.proj where
  obj x := ⟨⟨_, x⟩, rfl⟩
  map {a b f x y} k :=
    ⟨⟨f, k⟩, Functor.IsHomLift.map (p := P.proj) (⟨f, k⟩ : (⟨a, x⟩ : P.Total) ⟶ ⟨b, y⟩)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unpack (P : Graded B) : ofProjection (E := Cat.of P.Total) P.proj ⟶ P where
  obj x := x.property ▸ x.val.2
  map {a b f x y} k := by
    obtain ⟨⟨a', x⟩, ha⟩ := x
    obtain ⟨⟨b', y⟩, hb⟩ := y
    change a' = a at ha
    change b' = b at hb
    subst a' b'
    obtain ⟨⟨f', k⟩, h⟩ := k
    letI : P.proj.IsHomLift f (⟨f', k⟩ : (⟨a, x⟩ : P.Total) ⟶ ⟨b, y⟩) := h
    exact P.reindex (IsHomLift.eq_of_isHomLift P.proj (a := ⟨a, x⟩) (b := ⟨b, y⟩) f ⟨f', k⟩).symm k
  map_id := by rintro a ⟨⟨a', x⟩, ha⟩; change a' = a at ha; subst a'; rfl
  map_comp := by
    rintro a b c f g ⟨⟨a', x⟩, ha⟩ ⟨⟨b', y⟩, hb⟩ ⟨⟨c', z⟩, hc⟩ ⟨⟨f', k⟩, hk⟩ ⟨⟨g', l⟩, hl⟩
    change a' = a at ha
    change b' = b at hb
    change c' = c at hc
    subst a' b' c'
    let : P.proj.IsHomLift f (⟨f', k⟩ : (⟨a, x⟩ : P.Total) ⟶ ⟨b, y⟩) := hk
    obtain rfl : f = f' := IsHomLift.eq_of_isHomLift P.proj (a := ⟨a, x⟩) (b := ⟨b, y⟩) f ⟨f', k⟩
    let : P.proj.IsHomLift g (⟨g', l⟩ : (⟨b, y⟩ : P.Total) ⟶ ⟨c, z⟩) := hl
    obtain rfl : g = g' := IsHomLift.eq_of_isHomLift P.proj (a := ⟨b, y⟩) (b := ⟨c, z⟩) g ⟨g', l⟩
    rfl

theorem unpack_pack (P : Graded B) : pack P ≫ unpack P = 𝟙 _ := rfl

theorem pack_unpack (P : Graded B) : unpack P ≫ pack P = 𝟙 _ := by
  apply Map.ext'
  · funext a x
    obtain ⟨⟨a', x⟩, ha⟩ := x
    change a' = a at ha
    subst a'
    rfl
  · apply Function.hfunext rfl
    intro a a' h
    cases h
    apply Function.hfunext rfl
    intro b b' h
    cases h
    apply Function.hfunext rfl
    intro f f' h
    cases h
    apply Function.hfunext rfl
    intro x x' h
    cases h
    apply Function.hfunext rfl
    intro y y' h
    cases h
    apply Function.hfunext rfl
    intro k k' h
    cases h
    obtain ⟨⟨a', x⟩, ha⟩ := x
    obtain ⟨⟨b', y⟩, hb⟩ := y
    change a' = a at ha
    change b' = b at hb
    subst a' b'
    obtain ⟨⟨f', k⟩, hk⟩ := k
    let : P.proj.IsHomLift f (⟨f', k⟩ : (⟨a, x⟩ : P.Total) ⟶ ⟨b, y⟩) := hk
    obtain rfl : f = f' := IsHomLift.eq_of_isHomLift P.proj (a := ⟨a, x⟩) (b := ⟨b, y⟩) f ⟨f', k⟩
    rfl

def packIso (P : Graded B) : P ≅ ofProjection (E := Cat.of P.Total) P.proj :=
  ⟨pack P, unpack P, unpack_pack P, pack_unpack P⟩

def projectionForget {E : Cat.{u,u}} (p : E ⥤ B) : (ofProjection p).Total ⥤ E where
  obj x := x.2.val
  map k := k.2.val

def projectionEmbed {E : Cat.{u,u}} (p : E ⥤ B) : E ⥤ (ofProjection p).Total where
  obj x := ⟨p.obj x, ⟨x, rfl⟩⟩
  map k := ⟨p.map k, ⟨k, .map _⟩⟩
  map_id x := Sigma.ext (p.map_id x) (by
    have hh (f : p.obj x ⟶ p.obj x) (h : p.map (𝟙 x) = f) :
        HEq (⟨𝟙 x, .map _⟩ : Lift p (p.map (𝟙 x)) ⟨x, rfl⟩ ⟨x, rfl⟩)
          (h ▸ (⟨𝟙 x, .map _⟩ : Lift p (p.map (𝟙 x)) ⟨x, rfl⟩ ⟨x, rfl⟩) :
            Lift p f ⟨x, rfl⟩ ⟨x, rfl⟩) := by subst f; rfl
    exact (hh _ (p.map_id x)).trans (heq_of_eq (Subtype.ext (lift_reindex_val _ _))))
  map_comp {x y z} k l := Sigma.ext (p.map_comp k l) (by
    have hh (f : p.obj x ⟶ p.obj z) (h : p.map (k ≫ l) = f) :
        HEq (⟨k ≫ l, .map _⟩ : Lift p (p.map (k ≫ l)) ⟨x, rfl⟩ ⟨z, rfl⟩)
          (h ▸ (⟨k ≫ l, .map _⟩ : Lift p (p.map (k ≫ l)) ⟨x, rfl⟩ ⟨z, rfl⟩) :
            Lift p f ⟨x, rfl⟩ ⟨z, rfl⟩) := by subst f; rfl
    exact (hh _ (p.map_comp k l)).trans (heq_of_eq (Subtype.ext (lift_reindex_val _ _))))

def projectionIso {E : Cat.{u,u}} (p : E ⥤ B) : (Cat.of (ofProjection p).Total) ≅ E where
  hom := (projectionForget p).toCatHom
  inv := (projectionEmbed p).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (by rintro ⟨b, x, hx⟩; subst b; rfl) ?_
    rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ ⟨f, k, hk⟩
    subst a b
    have := hk
    obtain rfl : f = p.map k := IsHomLift.eq_of_isHomLift p f k
    let x' : (ofProjection p).Total := ⟨p.obj x, ⟨x, rfl⟩⟩
    let y' : (ofProjection p).Total := ⟨p.obj y, ⟨y, rfl⟩⟩
    let k' : x' ⟶ y' := ⟨p.map k, ⟨k, hk⟩⟩
    change k' = eqToHom (rfl : x' = x') ≫ k' ≫ eqToHom (rfl : y' = y')
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  inv_hom_id := rfl

theorem projectionForget_over {E : Cat.{u,u}} (p : E ⥤ B) :
    (projectionForget p).toCatHom ≫ p.toCatHom = (ofProjection p).proj.toCatHom := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => x.2.property) ?_
  rintro ⟨a, x, hx⟩ ⟨b, y, hy⟩ ⟨f, k, hk⟩
  subst a b
  have := hk
  obtain rfl : f = p.map k := IsHomLift.eq_of_isHomLift p f k
  change p.map k = eqToHom (rfl : p.obj x = p.obj x) ≫ p.map k ≫ eqToHom (rfl : p.obj y = p.obj y)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

def sliceIso (X : Over B) : (ofSlice X).toSlice ≅ X :=
  Over.isoMk (projectionIso _) (projectionForget_over _)

theorem ofMapEq_natural {D E : Cat.{u,u}} (F : D ⥤ E) (p : D ⥤ B) (q : E ⥤ B)
    (h : F ⋙ q = p) :
    (ofMapEq F p q h).total ⋙ projectionForget q = projectionForget p ⋙ F := by
  subst p
  rfl

theorem pack_natural {P Q : Graded B} (F : P ⟶ Q)
    (h : F.total ⋙ Q.proj = P.proj) :
    pack P ≫ ofMapEq F.total (E := Cat.of Q.Total) (D := Cat.of P.Total) P.proj Q.proj h
      = F ≫ pack Q := by
  have hh : h = (by rfl) := rfl
  cases hh
  rfl

def gradingEquivalence : Graded B ≌ Over B :=
  CategoryTheory.Equivalence.mk toSliceFunctor fromSliceFunctor
    (NatIso.ofComponents packIso (by intro P Q F; exact (pack_natural F (by rfl)).symm))
    (NatIso.ofComponents sliceIso (by
      intro X Y F
      apply Over.OverMorphism.ext
      apply Cat.Hom.ext
      exact ofMapEq_natural _ _ _ _))

abbrev prodGraded (P Q : Graded B) : Graded B where
  Obj b := P.Obj b × Q.Obj b
  Hom f x y := P.Hom f x.1 y.1 × Q.Hom f x.2 y.2
  id x := (P.id x.1, Q.id x.2)
  comp k l := (P.comp k.1 l.1, Q.comp k.2 l.2)
  id_comp k := by
    have eq {a b : B} {f g : a ⟶ b} (h : f = g)
        {x : P.Obj a × Q.Obj a} {y : P.Obj b × Q.Obj b}
        (k : P.Hom f x.1 y.1 × Q.Hom f x.2 y.2) :
        (h ▸ k : P.Hom g x.1 y.1 × Q.Hom g x.2 y.2) = (P.reindex h k.1, Q.reindex h k.2) := by
      cases h
      rfl
    rw [eq]
    exact Prod.ext (P.id_comp k.1) (Q.id_comp k.2)
  comp_id k := by
    have eq {a b : B} {f g : a ⟶ b} (h : f = g)
        {x : P.Obj a × Q.Obj a} {y : P.Obj b × Q.Obj b}
        (k : P.Hom f x.1 y.1 × Q.Hom f x.2 y.2) :
        (h ▸ k : P.Hom g x.1 y.1 × Q.Hom g x.2 y.2) = (P.reindex h k.1, Q.reindex h k.2) := by
      cases h
      rfl
    rw [eq]
    exact Prod.ext (P.comp_id k.1) (Q.comp_id k.2)
  assoc k l m := by
    have eq {a b : B} {f g : a ⟶ b} (h : f = g)
        {x : P.Obj a × Q.Obj a} {y : P.Obj b × Q.Obj b}
        (k : P.Hom f x.1 y.1 × Q.Hom f x.2 y.2) :
        (h ▸ k : P.Hom g x.1 y.1 × Q.Hom g x.2 y.2) = (P.reindex h k.1, Q.reindex h k.2) := by
      cases h
      rfl
    rw [eq]
    exact Prod.ext (P.assoc k.1 l.1 m.1) (Q.assoc k.2 l.2 m.2)

def fst (P Q : Graded B) : prodGraded P Q ⟶ P where
  obj x := x.1
  map k := k.1
  map_id _ := rfl
  map_comp _ _ := rfl

def snd (P Q : Graded B) : prodGraded P Q ⟶ Q where
  obj x := x.2
  map k := k.2
  map_id _ := rfl
  map_comp _ _ := rfl

def pair {P Q R : Graded B} (F : P ⟶ Q) (G : P ⟶ R) : P ⟶ prodGraded Q R where
  obj x := (F.obj x, G.obj x)
  map k := (F.map k, G.map k)
  map_id x := Prod.ext (F.map_id x) (G.map_id x)
  map_comp k l := Prod.ext (F.map_comp k l) (G.map_comp k l)

theorem pair_fst_snd {P Q R : Graded B} (F : P ⟶ prodGraded Q R) :
    pair (F ≫ fst Q R) (F ≫ snd Q R) = F := rfl

def productIsLimit (P Q : Graded B) : IsLimit (BinaryFan.mk (fst P Q) (snd P Q)) :=
  BinaryFan.isLimitMk (fun s => pair s.fst s.snd) (fun _ => rfl) (fun _ => rfl)
    (fun s m hm₁ hm₂ => by rw [← hm₁, ← hm₂, pair_fst_snd])

abbrev times (P : Graded B) : Graded B ⥤ Graded B where
  obj Q := prodGraded Q P
  map {Q _} F := pair (fst Q P ≫ F) (snd Q P)
  map_id _ := rfl
  map_comp _ _ := rfl

end Graded

namespace Graded

@[simp] theorem map_reindex {P Q : Graded B} (F : P ⟶ Q)
    {a b : B} {f g : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (e : f = g) (k : P.Hom f x y) :
    F.map (P.reindex e k) = Q.reindex e (F.map k) := by cases e; rfl

@[simp] theorem reindex_trans (P : Graded B) {a b : B} {f g h : a ⟶ b}
    {x : P.Obj a} {y : P.Obj b} (e : f = g) (d : g = h) (k : P.Hom f x y) :
    P.reindex d (P.reindex e k) = P.reindex (e.trans d) k := by cases e; cases d; rfl

@[simp] theorem comp_reindex_left (P : Graded B) {a b c : B} {f f' : a ⟶ b} {g : b ⟶ c}
    {x : P.Obj a} {y : P.Obj b} {z : P.Obj c}
    (e : f = f') (k : P.Hom f x y) (l : P.Hom g y z) :
    P.comp (P.reindex e k) l = P.reindex (congrArg (· ≫ g) e) (P.comp k l) := by cases e; rfl

@[simp] theorem comp_reindex_right (P : Graded B) {a b c : B} {f : a ⟶ b} {g g' : b ⟶ c}
    {x : P.Obj a} {y : P.Obj b} {z : P.Obj c}
    (e : g = g') (k : P.Hom f x y) (l : P.Hom g y z) :
    P.comp k (P.reindex e l) = P.reindex (congrArg (f ≫ ·) e) (P.comp k l) := by cases e; rfl

@[simp] theorem id_comp' (P : Graded B) {a b : B} {f : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (k : P.Hom f x y) : P.reindex (Category.id_comp f) (P.comp (P.id x) k) = k := P.id_comp k

@[simp] theorem comp_id' (P : Graded B) {a b : B} {f : a ⟶ b} {x : P.Obj a} {y : P.Obj b}
    (k : P.Hom f x y) : P.reindex (Category.comp_id f) (P.comp k (P.id y)) = k := P.comp_id k

theorem reassociate (P : Graded B) {a b c d : B} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {x : P.Obj a} {y : P.Obj b} {z : P.Obj c} {w : P.Obj d}
    (k : P.Hom f x y) (l : P.Hom g y z) (m : P.Hom h z w) :
    P.reindex (Category.assoc f g h) (P.comp (P.comp k l) m) = P.comp k (P.comp l m) :=
  P.assoc k l m

-- Pairs of composable lifts and the relations generated by vertical middle arrows.
structure Parts (P : Graded B) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : P.Obj a) (z : P.Obj c) where
  mid : P.Obj b
  left : P.Hom f x mid
  right : P.Hom g mid z

def Parts.join {P : Graded B} {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {x : P.Obj a} {z : P.Obj c}
    (t : Parts P f g x z) := P.comp t.left t.right

def Parts.Step {P : Graded B} {a b c : B} {f : a ⟶ b} {g : b ⟶ c} {x : P.Obj a} {z : P.Obj c}
    (A D : Parts P f g x z) : Prop :=
  ∃ t : P.Hom (𝟙 b) A.mid D.mid,
    P.reindex (Category.comp_id f) (P.comp A.left t) = D.left ∧
    P.reindex (Category.id_comp g) (P.comp t D.right) = A.right

theorem Parts.step_join {P : Graded B} {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {x : P.Obj a} {z : P.Obj c} {A D : Parts P f g x z} (hs : A.Step D) :
    A.join = D.join := by
  obtain ⟨t, hl, hr⟩ := hs
  change P.comp A.left A.right = P.comp D.left D.right
  rw [← hl, ← hr, comp_reindex_left, comp_reindex_right, ← P.reassociate, reindex_trans]

abbrev ConnectedLifts (P : Graded B) : Prop :=
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x : P.Obj a} {z : P.Obj c}
    (k : P.Hom (f ≫ g) x z),
    Nonempty {t : Parts P f g x z // t.join = k} ∧
    ∀ A D : {t : Parts P f g x z // t.join = k},
      Relation.EqvGen (fun a d => Parts.Step a.val d.val) A D

theorem map_eqv {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (F : α → β) (h : ∀ x y, r x y → s (F x) (F y))
    {x y : α} (p : Relation.EqvGen r x y) : Relation.EqvGen s (F x) (F y) := by
  induction p with
  | rel _ _ hr => exact .rel _ _ (h _ _ hr)
  | refl => exact .refl _
  | symm _ _ _ hi => exact .symm _ _ hi
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem connected_iff {E : Cat.{u,u}} (p : E ⥤ B) :
    ConnectedLifts (ofProjection p) ↔ IsConduche p := by
  let e (a b c : B) (f : a ⟶ b) (g : b ⟶ c) (x : p.Fiber a) (z : p.Fiber c)
      (k : Lift p (f ≫ g) x z) :
      {t : Parts (ofProjection p) f g x z // t.join = k} ≃ Factorization p f g k :=
    ⟨fun t => ⟨t.val.mid, t.val.left, t.val.right, congrArg Subtype.val t.property⟩,
      fun t => ⟨⟨t.mid, t.left, t.right⟩, Subtype.ext t.fac⟩,
      fun ⟨⟨_, _, _⟩, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
  have he (a b c : B) (f : a ⟶ b) (g : b ⟶ c) (x : p.Fiber a) (z : p.Fiber c)
      (k : Lift p (f ≫ g) x z) (t s : {t : Parts (ofProjection p) f g x z // t.join = k}) :
      t.val.Step s.val ↔ (e a b c f g x z k t).Step (e a b c f g x z k s) := by
    cases t with
    | mk tl hp =>
      cases s with
      | mk sl hq =>
        dsimp only [e, Equiv.coe_fn_mk]
        change tl.Step sl ↔ Factorization.Step
          (⟨tl.mid, tl.left, tl.right, congrArg Subtype.val hp⟩ : Factorization p f g k)
          ⟨sl.mid, sl.left, sl.right, congrArg Subtype.val hq⟩
        constructor
        · rintro ⟨m, hm, hm'⟩
          refine ⟨(show Lift p (𝟙 b) tl.mid sl.mid from m), ?_, ?_⟩
          · exact (lift_reindex_val _ _).symm.trans (congrArg Subtype.val hm)
          · exact (lift_reindex_val _ _).symm.trans (congrArg Subtype.val hm')
        · rintro ⟨m, hm, hm'⟩
          exact ⟨(show (ofProjection p).Hom (𝟙 b) tl.mid sl.mid from m),
            Subtype.ext ((lift_reindex_val _ _).trans hm),
            Subtype.ext ((lift_reindex_val _ _).trans hm')⟩
  constructor <;> intro hp a b c f g x z k <;> obtain ⟨hn, hc⟩ := hp f g k
  · refine ⟨hn.map (e a b c f g x z k), fun t s => ?_⟩
    let i := e a b c f g x z k
    have := hc (i.symm t) (i.symm s)
    simpa only [i.apply_symm_apply] using
      (map_eqv i (fun l r h => (he a b c f g x z k l r).mp h) this)
  · let i := e a b c f g x z k
    refine ⟨hn.map i.symm, fun t s => ?_⟩
    have := hc (i t) (i s)
    simpa only [i.symm_apply_apply] using
      (map_eqv i.symm (fun l r h => (he a b c f g x z k (i.symm l) (i.symm r)).mpr
        (by change (i (i.symm l)).Step (i (i.symm r)); simpa only [i.apply_symm_apply] using h)) this)

-- An object in the exponential over b is a functor between the fibers over b.
structure FiberMap (P Q : Graded B) (b : B) where
  obj : P.Obj b → Q.Obj b
  map : ∀ {x y : P.Obj b}, P.Hom (𝟙 b) x y → Q.Hom (𝟙 b) (obj x) (obj y)
  map_id : ∀ x, map (P.id x) = Q.id (obj x)
  map_comp : ∀ {x y z : P.Obj b} (k : P.Hom (𝟙 b) x y) (l : P.Hom (𝟙 b) y z),
    map (P.reindex (Category.comp_id (𝟙 b)) (P.comp k l)) =
    Q.reindex (Category.comp_id (𝟙 b)) (Q.comp (map k) (map l))

structure BimoduleMap {P Q : Graded B} {a b : B} (f : a ⟶ b)
    (A : FiberMap P Q a) (D : FiberMap P Q b) where
  atHom : ∀ {x : P.Obj a} {y : P.Obj b}, P.Hom f x y → Q.Hom f (A.obj x) (D.obj y)
  left_action : ∀ {x' x : P.Obj a} {y : P.Obj b} (l : P.Hom (𝟙 a) x' x) (k : P.Hom f x y),
    atHom (P.reindex (Category.id_comp f) (P.comp l k)) =
    Q.reindex (Category.id_comp f) (Q.comp (A.map l) (atHom k))
  right_action : ∀ {x : P.Obj a} {y y' : P.Obj b} (k : P.Hom f x y) (l : P.Hom (𝟙 b) y y'),
    atHom (P.reindex (Category.comp_id f) (P.comp k l)) =
    Q.reindex (Category.comp_id f) (Q.comp (atHom k) (D.map l))

theorem BimoduleMap.ext' {P Q : Graded B} {a b : B} {f : a ⟶ b}
    {A : FiberMap P Q a} {D : FiberMap P Q b} {r s : BimoduleMap f A D}
    (h : ∀ {x y} (k : P.Hom f x y), r.atHom k = s.atHom k) : r = s := by
  cases r
  cases s
  congr
  funext x y k
  exact h k

def BimoduleMap.id {P Q : Graded B} {a : B} (A : FiberMap P Q a) : BimoduleMap (𝟙 a) A A :=
  ⟨A.map, A.map_comp, A.map_comp⟩

theorem BimoduleMap.reindex_apply {P Q : Graded B} {a b : B} {f g : a ⟶ b}
    {A : FiberMap P Q a} {D : FiberMap P Q b}
    (e : f = g) (m : BimoduleMap f A D) {x : P.Obj a} {y : P.Obj b} (k : P.Hom f x y) :
    (e ▸ m : BimoduleMap g A D).atHom (P.reindex e k) = Q.reindex e (m.atHom k) := by
  cases e
  rfl

theorem BimoduleMap.comp_step {P Q : Graded B} {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {A : FiberMap P Q a} {D : FiberMap P Q b} {F : FiberMap P Q c}
    (m : BimoduleMap f A D) (n : BimoduleMap g D F) {x : P.Obj a} {z : P.Obj c}
    {l r : Parts P f g x z} (h : l.Step r) :
    Q.comp (m.atHom l.left) (n.atHom l.right) = Q.comp (m.atHom r.left) (n.atHom r.right) := by
  obtain ⟨t, hl, hr⟩ := h
  rw [← hl, ← hr, m.right_action, n.left_action, comp_reindex_left, comp_reindex_right,
    ← Q.reassociate, reindex_trans]

theorem eqv_map_eq {α β : Type*} {r : α → α → Prop} {a b : α} (F : α → β)
    (h : Relation.EqvGen r a b) (hr : ∀ x y, r x y → F x = F y) : F a = F b := by
  induction h with
  | rel _ _ h => exact hr _ _ h
  | refl => rfl
  | symm _ _ _ hi => exact hi.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

open Classical in
noncomputable def BimoduleMap.compFun {P Q : Graded B} (hp : ConnectedLifts P) {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {A : FiberMap P Q a} {D : FiberMap P Q b} {F : FiberMap P Q c}
    (m : BimoduleMap f A D) (n : BimoduleMap g D F)
    {x : P.Obj a} {z : P.Obj c} (k : P.Hom (f ≫ g) x z) :
    Q.Hom (f ≫ g) (A.obj x) (F.obj z) :=
  let s := (hp f g k).1.some
  Q.comp (m.atHom s.val.left) (n.atHom s.val.right)

theorem BimoduleMap.compFun_eq {P Q : Graded B} (hp : ConnectedLifts P) {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {A : FiberMap P Q a} {D : FiberMap P Q b} {F : FiberMap P Q c}
    (m : BimoduleMap f A D) (n : BimoduleMap g D F)
    {x : P.Obj a} {y : P.Obj b} {z : P.Obj c} (k : P.Hom f x y) (l : P.Hom g y z) :
    m.compFun hp n (P.comp k l) = Q.comp (m.atHom k) (n.atHom l) :=
  eqv_map_eq (fun t : {t : Parts P f g x z // t.join = P.comp k l} =>
    Q.comp (m.atHom t.val.left) (n.atHom t.val.right))
    ((hp f g (P.comp k l)).2 _ ⟨⟨y, k, l⟩, rfl⟩) (fun _ _ h => m.comp_step n h)

theorem left_action_assoc (P : Graded B) {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {x' x : P.Obj a} {y : P.Obj b} {z : P.Obj c}
    (t : P.Hom (𝟙 a) x' x) (k : P.Hom f x y) (l : P.Hom g y z) :
    P.reindex (Category.id_comp (f ≫ g)) (P.comp t (P.comp k l)) =
    P.comp (P.reindex (Category.id_comp f) (P.comp t k)) l := by
  rw [comp_reindex_left, ← P.reassociate, reindex_trans]

theorem right_action_assoc (P : Graded B) {a b c : B} {f : a ⟶ b} {g : b ⟶ c}
    {x : P.Obj a} {y : P.Obj b} {z z' : P.Obj c}
    (k : P.Hom f x y) (l : P.Hom g y z) (t : P.Hom (𝟙 c) z z') :
    P.reindex (Category.comp_id (f ≫ g)) (P.comp (P.comp k l) t) =
    P.comp k (P.reindex (Category.comp_id g) (P.comp l t)) := by
  rw [comp_reindex_right, ← P.reassociate, reindex_trans]

noncomputable def BimoduleMap.comp {P Q : Graded B} (hp : ConnectedLifts P) {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {A : FiberMap P Q a} {D : FiberMap P Q b} {F : FiberMap P Q c}
    (m : BimoduleMap f A D) (n : BimoduleMap g D F) : BimoduleMap (f ≫ g) A F where
  atHom := m.compFun hp n
  left_action t k := by
    obtain ⟨⟨⟨_, l, r⟩, h⟩⟩ := (hp f g k).1
    change P.comp l r = k at h
    subst k
    rw [P.left_action_assoc, m.compFun_eq, m.compFun_eq, m.left_action, Q.left_action_assoc]
  right_action k t := by
    obtain ⟨⟨⟨_, l, r⟩, h⟩⟩ := (hp f g k).1
    change P.comp l r = k at h
    subst k
    rw [P.right_action_assoc, m.compFun_eq, m.compFun_eq, n.right_action, Q.right_action_assoc]

theorem BimoduleMap.comp_apply {P Q : Graded B} (hp : ConnectedLifts P) {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {A : FiberMap P Q a} {D : FiberMap P Q b} {F : FiberMap P Q c}
    (m : BimoduleMap f A D) (n : BimoduleMap g D F)
    {x : P.Obj a} {y : P.Obj b} {z : P.Obj c} (k : P.Hom f x y) (l : P.Hom g y z) :
    (m.comp hp n).atHom (P.comp k l) = Q.comp (m.atHom k) (n.atHom l) :=
  m.compFun_eq hp n k l

noncomputable def exponential (P Q : Graded B) (hp : ConnectedLifts P) : Graded B where
  Obj := FiberMap P Q
  Hom := BimoduleMap
  id := BimoduleMap.id
  comp := BimoduleMap.comp hp
  id_comp {a b f A D} m := by
    apply BimoduleMap.ext'
    intro x y k
    nth_rw 1 [← P.id_comp' k]
    rw [BimoduleMap.reindex_apply, BimoduleMap.comp_apply]
    change Q.reindex (Category.id_comp f) (Q.comp (A.map (P.id x)) (m.atHom k)) = m.atHom k
    rw [A.map_id, Q.id_comp']
  comp_id {a b f A D} m := by
    apply BimoduleMap.ext'
    intro x y k
    nth_rw 1 [← P.comp_id' k]
    rw [BimoduleMap.reindex_apply, BimoduleMap.comp_apply]
    change Q.reindex (Category.comp_id f) (Q.comp (m.atHom k) (D.map (P.id y))) = m.atHom k
    rw [D.map_id, Q.comp_id']
  assoc {a b c d f g h A D F H} m n r := by
    apply BimoduleMap.ext'
    intro x w k
    obtain ⟨⟨⟨_, l, t⟩, hk⟩⟩ := (hp f (g ≫ h) k).1
    change P.comp l t = k at hk
    subst k
    obtain ⟨⟨⟨_, s, q⟩, ht⟩⟩ := (hp g h t).1
    change P.comp s q = t at ht
    subst t
    nth_rw 1 [← P.reassociate l s q]
    rw [BimoduleMap.reindex_apply, BimoduleMap.comp_apply, BimoduleMap.comp_apply,
      BimoduleMap.comp_apply, BimoduleMap.comp_apply, Q.reassociate]


@[simp] theorem prod_reindex (P Q : Graded B) {a b : B} {f g : a ⟶ b}
    {x : (prodGraded P Q).Obj a} {y : (prodGraded P Q).Obj b}
    (e : f = g) (k : (prodGraded P Q).Hom f x y) :
    (prodGraded P Q).reindex e k = (P.reindex e k.1, Q.reindex e k.2) := by cases e; rfl

def fiberCurry {P Q R : Graded B} (F : prodGraded R P ⟶ Q) {a : B} (x : R.Obj a) :
    FiberMap P Q a where
  obj y := F.obj (x, y)
  map k := F.map (R.id x, k)
  map_id y := F.map_id (x, y)
  map_comp k l := by
    rw [← F.map_comp, ← map_reindex, prod_reindex, R.comp_id']

def homCurry {P Q R : Graded B} (F : prodGraded R P ⟶ Q) {a b : B} {f : a ⟶ b}
    {x : R.Obj a} {y : R.Obj b} (k : R.Hom f x y) :
    BimoduleMap f (fiberCurry F x) (fiberCurry F y) where
  atHom l := F.map (k, l)
  left_action {a' a₀ b₀} l m := by
    change F.map (k, P.reindex _ (P.comp l m)) =
      Q.reindex _ (Q.comp (F.map (x := (x, a')) (y := (x, a₀)) (R.id x, l))
        (F.map (x := (x, a₀)) (y := (y, b₀)) (k, m)))
    rw [← F.map_comp, ← map_reindex, prod_reindex, R.id_comp']
  right_action {a₀ b₀ b'} m l := by
    change F.map (k, P.reindex _ (P.comp m l)) =
      Q.reindex _ (Q.comp (F.map (x := (x, a₀)) (y := (y, b₀)) (k, m))
        (F.map (x := (y, b₀)) (y := (y, b')) (R.id y, l)))
    rw [← F.map_comp, ← map_reindex, prod_reindex, R.comp_id']

noncomputable def curry {P Q R : Graded B} (hp : ConnectedLifts P)
    (F : prodGraded R P ⟶ Q) : R ⟶ exponential P Q hp where
  obj := fiberCurry F
  map := homCurry F
  map_id _ := by
    apply BimoduleMap.ext'
    intros
    rfl
  map_comp {a b c f g x y z} k l := by
    apply BimoduleMap.ext'
    intro u w m
    obtain ⟨⟨⟨_, m₁, m₂⟩, hm⟩⟩ := (hp f g m).1
    change P.comp m₁ m₂ = m at hm
    subst m
    change F.map (R.comp k l, P.comp m₁ m₂) =
      ((homCurry F k).comp hp (homCurry F l)).atHom (P.comp m₁ m₂)
    rw [BimoduleMap.comp_apply]
    exact F.map_comp (x := (x, u)) (y := (y, _)) (z := (z, w)) (k, m₁) (l, m₂)

noncomputable def eval (P Q : Graded B) (hp : ConnectedLifts P) :
    prodGraded (exponential P Q hp) P ⟶ Q where
  obj x := x.1.obj x.2
  map k := k.1.atHom k.2
  map_id x := x.1.map_id x.2
  map_comp k l := BimoduleMap.comp_apply hp k.1 l.1 k.2 l.2

theorem curry_eval {P Q R : Graded B} (hp : ConnectedLifts P) (F : prodGraded R P ⟶ Q) :
    (times P).map (curry hp F) ≫ eval P Q hp = F := rfl

theorem Map.extPoint {P Q : Graded B} {F G : P ⟶ Q}
    (h₀ : ∀ {a} (x : P.Obj a), F.obj x = G.obj x)
    (h₁ : ∀ {a b} {f : a ⟶ b} {x : P.Obj a} {y : P.Obj b} (k : P.Hom f x y),
      HEq (F.map k) (G.map k)) : F = G := by
  refine Map.ext' (funext fun a => funext fun x => h₀ x) ?_
  apply Function.hfunext rfl
  intro a a' ha
  cases ha
  apply Function.hfunext rfl
  intro b b' hb
  cases hb
  apply Function.hfunext rfl
  intro f f' hf
  cases hf
  apply Function.hfunext rfl
  intro x x' hx
  cases hx
  apply Function.hfunext rfl
  intro y y' hy
  cases hy
  apply Function.hfunext rfl
  intro k k' hk
  cases hk
  exact h₁ k

theorem eval_curry_obj {P Q R : Graded B} (hp : ConnectedLifts P) (F : R ⟶ exponential P Q hp)
    {a : B} (x : R.Obj a) : (curry hp ((times P).map F ≫ eval P Q hp)).obj x = F.obj x := by
  have hi : F.map (R.id x) = BimoduleMap.id (F.obj x) := F.map_id x
  change fiberCurry ((times P).map F ≫ eval P Q hp) x = F.obj x
  have h (m : BimoduleMap (𝟙 a) (F.obj x) (F.obj x)) (hm : m = BimoduleMap.id (F.obj x)) :
      (⟨(F.obj x).obj, m.atHom, by rw [hm]; exact (F.obj x).map_id,
        by rw [hm]; exact (F.obj x).map_comp⟩ : FiberMap P Q a) = F.obj x := by
    subst m
    rfl
  exact h _ hi

theorem BimoduleMap.heq_of_atHom {P Q : Graded B} {a b : B} {f : a ⟶ b}
    {A A' : FiberMap P Q a} {D D' : FiberMap P Q b}
    {r : BimoduleMap f A D} {s : BimoduleMap f A' D'}
    (hA : A = A') (hD : D = D') (h : HEq (@r.atHom) (@s.atHom)) : HEq r s := by
  subst A' D'
  apply heq_of_eq
  apply BimoduleMap.ext'
  intro x y k
  exact congrFun (congrFun (congrFun (eq_of_heq h) x) y) k

theorem eval_curry {P Q R : Graded B} (hp : ConnectedLifts P) (F : R ⟶ exponential P Q hp) :
    curry hp ((times P).map F ≫ eval P Q hp) = F := by
  apply Map.extPoint (eval_curry_obj hp F)
  intro a b f x y k
  exact BimoduleMap.heq_of_atHom (r := homCurry ((times P).map F ≫ eval P Q hp) k)
    (s := F.map k) (eval_curry_obj hp F x) (eval_curry_obj hp F y) (by rfl)

noncomputable def curryEquiv {P Q R : Graded B} (hp : ConnectedLifts P) :
    (prodGraded R P ⟶ Q) ≃ (R ⟶ exponential P Q hp) :=
  ⟨curry hp, fun F => (times P).map F ≫ eval P Q hp, curry_eval hp, eval_curry hp⟩

theorem times_isLeftAdjoint {P : Graded B} (hp : ConnectedLifts P) : (times P).IsLeftAdjoint := by
  let h (R Q : Graded B) : ((times P).obj R ⟶ Q) ≃ (R ⟶ exponential P Q hp) := curryEquiv hp
  have nat (R S Q : Graded B) (f : R ⟶ S) (g : (times P).obj S ⟶ Q) :
      h R Q ((times P).map f ≫ g) = f ≫ h S Q g := by
    apply (h R Q).symm.injective
    rw [Equiv.symm_apply_apply]
    change (times P).map f ≫ g =
      (times P).map (f ≫ curry hp g) ≫ eval P Q hp
    rw [Functor.map_comp]
    exact ((Category.assoc ((times P).map f) ((times P).map (curry hp g)) (eval P Q hp)).trans
      (congrArg (fun m => (times P).map f ≫ m) (curry_eval hp g))).symm
  exact (Adjunction.adjunctionOfEquivRight h nat).isLeftAdjoint


noncomputable def productComparisonLimit (P Q : Graded B) :
    IsLimit (BinaryFan.mk (toSliceFunctor.map (fst Q P)) (toSliceFunctor.map (snd Q P))) := by
  letI : (toSliceFunctor (B := B)).IsEquivalence := gradingEquivalence.isEquivalence_functor
  exact mapIsLimitOfPreservesOfIsLimit toSliceFunctor _ _ (productIsLimit Q P)

noncomputable def productComparison (P Q : Graded B) :
    toSlice (prodGraded Q P) ≅ (toSlice Q ⨯ toSlice P) :=
  IsLimit.conePointUniqueUpToIso (productComparisonLimit P Q)
    (limit.isLimit (Limits.pair (toSlice Q) (toSlice P)))

@[simp] theorem productComparison_hom_fst (P Q : Graded B) :
    (productComparison P Q).hom ≫ prod.fst = toSliceFunctor.map (fst Q P) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productComparisonLimit P Q) (limit.isLimit _) ⟨.left⟩

@[simp] theorem productComparison_hom_snd (P Q : Graded B) :
    (productComparison P Q).hom ≫ prod.snd = toSliceFunctor.map (snd Q P) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (productComparisonLimit P Q) (limit.isLimit _) ⟨.right⟩

noncomputable def timesComparison (P : Graded B) : (times P) ⋙ toSliceFunctor ≅
    toSliceFunctor ⋙ (prod.functor.flip.obj (toSlice P)) :=
  NatIso.ofComponents (productComparison P) (by
    intro X Y F
    apply prod.hom_ext
    · change (toSliceFunctor.map ((times P).map F) ≫ (productComparison P Y).hom) ≫ prod.fst =
        ((productComparison P X).hom ≫ prod.map (toSliceFunctor.map F) (𝟙 (toSlice P))) ≫ prod.fst
      rw [Category.assoc, Category.assoc, productComparison_hom_fst, prod.map_fst,
        ← Category.assoc, productComparison_hom_fst, ← Functor.map_comp, ← Functor.map_comp]
      rfl
    · change (toSliceFunctor.map ((times P).map F) ≫ (productComparison P Y).hom) ≫ prod.snd =
        ((productComparison P X).hom ≫ prod.map (toSliceFunctor.map F) (𝟙 (toSlice P))) ≫ prod.snd
      rw [Category.assoc, Category.assoc, productComparison_hom_snd, prod.map_snd, Category.comp_id,
        productComparison_hom_snd, ← Functor.map_comp]
      rfl)

theorem adjoint_iff_iso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G) :
    F.IsLeftAdjoint ↔ G.IsLeftAdjoint :=
  ⟨fun _ => CategoryTheory.Functor.isLeftAdjoint_of_iso e,
    fun _ => CategoryTheory.Functor.isLeftAdjoint_of_iso e.symm⟩

theorem times_iff (X : Over B) :
    (times (ofSlice X)).IsLeftAdjoint ↔ (prod.functor.flip.obj X).IsLeftAdjoint := by
  let P := ofSlice X
  let U := toSliceFunctor (B := B)
  let : U.IsEquivalence := gradingEquivalence.isEquivalence_functor
  have eqv : (times P).IsLeftAdjoint ↔ (prod.functor.flip.obj (toSlice P)).IsLeftAdjoint :=
    (CategoryTheory.Functor.isLeftAdjoint_comp_iff_left (times P) U).symm.trans
      ((adjoint_iff_iso (timesComparison P)).trans
        (CategoryTheory.Functor.isLeftAdjoint_comp_iff_right U _))
  exact eqv.trans (adjoint_iff_iso (prod.functor.flip.mapIso (sliceIso X)))

end Graded

-- The walking composable pair is a pushout of its two edges, glued at the middle vertex.
namespace Walk

inductive Stage : Type u
  | first
  | middle
  | last
  deriving DecidableEq

inductive Way : Stage.{u} → Stage.{u} → Type u
  | stay (i) : Way i i
  | left : Way .first .middle
  | right : Way .middle .last
  | long : Way .first .last

def Way.join : Way i j → Way j k → Way i k
  | .stay _, t => t
  | .left, .stay _ => .left
  | .left, .right => .long
  | .right, .stay _ => .right
  | .long, .stay _ => .long

instance : Category.{u} Stage.{u} where
  Hom := Way
  id := Way.stay
  comp := Way.join
  id_comp _ := rfl
  comp_id t := by cases t <;> rfl
  assoc t s r := by cases t <;> cases s <;> cases r <;> rfl

def before : ObjectProperty Stage.{u} := fun i => i ≠ .last
def after : ObjectProperty Stage.{u} := fun i => i ≠ .first
def center : ObjectProperty Stage.{u} := fun i => i = .middle

theorem center_before : center.{u} ≤ before.{u} := by rintro i (rfl : i = .middle); exact nofun
theorem center_after : center.{u} ≤ after.{u} := by rintro i (rfl : i = .middle); exact nofun

def restriction {C : Type u} [Category.{u} C] (L : Stage.{u} ⥤ C)
    (v : ObjectProperty Stage.{u}) : v.FullSubcategory ⥤ C := v.ι ⋙ L

def diagramObj {C : Type u} (a b c : C) : Stage.{u} → C
  | .first => a
  | .middle => b
  | .last => c

def diagramMap {C : Type u} [Category.{u} C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    {i j : Stage.{u}} (w : Way i j) : diagramObj a b c i ⟶ diagramObj a b c j :=
  match w with
  | .stay t => 𝟙 (diagramObj a b c t)
  | .left => f
  | .right => g
  | .long => f ≫ g

@[simp] theorem diagramMap_stay {C : Type u} [Category.{u} C] {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (i : Stage.{u}) :
    diagramMap f g (Way.stay i) = 𝟙 (diagramObj a b c i) := rfl

def diagram {C : Type u} [Category.{u} C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) :
    Stage.{u} ⥤ C where
  obj := diagramObj a b c
  map := diagramMap f g
  map_id _ := rfl
  map_comp {i j k} t s := by
    change Way i j at t
    change Way j k at s
    change diagramMap f g (Way.join t s) = diagramMap f g t ≫ diagramMap f g s
    cases t <;> cases s <;> simp [diagramMap, Way.join, diagramObj]

abbrev firstBefore : before.{u}.FullSubcategory := ⟨.first, nofun⟩
abbrev middleBefore : before.{u}.FullSubcategory := ⟨.middle, nofun⟩
abbrev middleAfter : after.{u}.FullSubcategory := ⟨.middle, nofun⟩
abbrev lastAfter : after.{u}.FullSubcategory := ⟨.last, nofun⟩
abbrev middleCenter : center.{u}.FullSubcategory := ⟨.middle, rfl⟩

def glued {C : Type u} [Category.{u} C]
    (F : before.{u}.FullSubcategory ⥤ C) (G : after.{u}.FullSubcategory ⥤ C)
    (h : F.obj middleBefore = G.obj middleAfter) : Stage.{u} ⥤ C :=
  diagram (F.map (X := firstBefore) (Y := middleBefore) ⟨Way.left⟩)
    (eqToHom h ≫ G.map (X := middleAfter) (Y := lastAfter) ⟨Way.right⟩)

theorem glued_before {C : Type u} [Category.{u} C]
    (F : before.{u}.FullSubcategory ⥤ C) (G : after.{u}.FullSubcategory ⥤ C)
    (h : F.obj middleBefore = G.obj middleAfter) : restriction (glued F G h) before = F := by
  refine CategoryTheory.Functor.ext (fun ⟨i, hi⟩ => ?_) ?_
  · cases i
    · rfl
    · rfl
    · exact (hi rfl).elim
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨t⟩
    change Way i j at t
    cases t
    · rw [show (⟨Way.stay i⟩ : (⟨i, hi⟩ : before.FullSubcategory) ⟶ ⟨i, hj⟩) = 𝟙 (⟨i, hi⟩ : before.FullSubcategory) from rfl]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      simp
    · change F.map (X := firstBefore) (Y := middleBefore) ⟨Way.left⟩ =
        eqToHom rfl ≫ F.map ⟨Way.left⟩ ≫ eqToHom rfl
      simp
    · exact (hj rfl).elim
    · exact (hj rfl).elim

theorem glued_after {C : Type u} [Category.{u} C]
    (F : before.{u}.FullSubcategory ⥤ C) (G : after.{u}.FullSubcategory ⥤ C)
    (h : F.obj middleBefore = G.obj middleAfter) : restriction (glued F G h) after = G := by
  refine CategoryTheory.Functor.ext (fun ⟨i, hi⟩ => ?_) ?_
  · cases i
    · exact (hi rfl).elim
    · exact h
    · rfl
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨t⟩
    change Way i j at t
    cases t
    · rw [show (⟨Way.stay i⟩ : (⟨i, hi⟩ : after.FullSubcategory) ⟶ ⟨i, hj⟩) = 𝟙 (⟨i, hi⟩ : after.FullSubcategory) from rfl]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      simp
    · exact (hi rfl).elim
    · change eqToHom h ≫ G.map (X := middleAfter) (Y := lastAfter) ⟨Way.right⟩ =
        eqToHom h ≫ G.map ⟨Way.right⟩ ≫ eqToHom rfl
      simp
    · exact (hi rfl).elim

theorem cover_ext {C : Type u} [Category.{u} C] {F G : Stage.{u} ⥤ C}
    (hl : restriction F before = restriction G before)
    (hr : restriction F after = restriction G after) : F = G := by
  have ho (i : Stage.{u}) : F.obj i = G.obj i := by
    cases i
    · exact CategoryTheory.Functor.congr_obj hl firstBefore
    · exact CategoryTheory.Functor.congr_obj hl middleBefore
    · exact CategoryTheory.Functor.congr_obj hr lastAfter
  have hl' : F.map (show Stage.first ⟶ Stage.middle from Way.left) =
      eqToHom (ho .first) ≫ G.map (show Stage.first ⟶ Stage.middle from Way.left) ≫ eqToHom (ho .middle).symm :=
    CategoryTheory.Functor.congr_hom hl (X := firstBefore) (Y := middleBefore) ⟨Way.left⟩
  have hr' : F.map (show Stage.middle ⟶ Stage.last from Way.right) =
      eqToHom (ho .middle) ≫ G.map (show Stage.middle ⟶ Stage.last from Way.right) ≫ eqToHom (ho .last).symm :=
    CategoryTheory.Functor.congr_hom hr (X := middleAfter) (Y := lastAfter) ⟨Way.right⟩
  refine CategoryTheory.Functor.ext ho ?_
  intro i j t
  change Way i j at t
  cases t
  · change F.map (𝟙 i) = eqToHom (ho i) ≫ G.map (𝟙 i) ≫ eqToHom (ho i).symm
    simp
  · exact hl'
  · exact hr'
  · change F.map ((show Stage.first ⟶ Stage.middle from Way.left) ≫
      (show Stage.middle ⟶ Stage.last from Way.right)) = _
    change _ = eqToHom _ ≫ G.map ((show Stage.first ⟶ Stage.middle from Way.left) ≫
      (show Stage.middle ⟶ Stage.last from Way.right)) ≫ eqToHom _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hl', hr']
    simp [Category.assoc]

abbrev slice {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) : Over B := Over.mk L.toCatHom

abbrev face {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) (v : ObjectProperty Stage.{u}) : Over B :=
  Over.mk (restriction L v).toCatHom

def incl {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) (v : ObjectProperty Stage.{u}) :
    face L v ⟶ slice L := Over.homMk v.ι.toCatHom rfl

def inclOfLE {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) {v w : ObjectProperty Stage.{u}} (h : v ≤ w) :
    face L v ⟶ face L w := Over.homMk (ObjectProperty.ιOfLE h).toCatHom rfl

def walkingCocone {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) :
    PushoutCocone (inclOfLE L center_before) (inclOfLE L center_after) :=
  PushoutCocone.mk (incl L before) (incl L after) rfl

def walkingIsColimit {B : Cat.{u,u}} (L : Stage.{u} ⥤ B) :
    IsColimit (walkingCocone L) := by
  let d (s : PushoutCocone (inclOfLE L center_before) (inclOfLE L center_after)) : slice L ⟶ s.pt := by
    let F : before.{u}.FullSubcategory ⥤ s.pt.left := s.inl.left.toFunctor
    let G : after.{u}.FullSubcategory ⥤ s.pt.left := s.inr.left.toFunctor
    have h : F.obj middleBefore = G.obj middleAfter :=
      congrArg (fun m => m.left.toFunctor.obj middleCenter) s.condition
    refine Over.homMk (glued F G h).toCatHom ?_
    apply Cat.Hom.ext
    apply cover_ext
    · change restriction (glued F G h) before ⋙ s.pt.hom.toFunctor = restriction L before
      rw [glued_before]
      exact congrArg Cat.Hom.toFunctor (Over.w s.inl)
    · change restriction (glued F G h) after ⋙ s.pt.hom.toFunctor = restriction L after
      rw [glued_after]
      exact congrArg Cat.Hom.toFunctor (Over.w s.inr)
  refine PushoutCocone.isColimitAux _ d ?_ ?_ ?_
  · intro s
    apply Over.OverMorphism.ext
    exact Cat.Hom.ext (glued_before _ _ _)
  · intro s
    apply Over.OverMorphism.ext
    exact Cat.Hom.ext (glued_after _ _ _)
  · intro s m hm
    apply Over.OverMorphism.ext
    apply Cat.Hom.ext
    apply cover_ext
    · exact (congrArg (fun m => m.left.toFunctor) (hm .left)).trans (glued_before _ _ _).symm
    · exact (congrArg (fun m => m.left.toFunctor) (hm .right)).trans (glued_after _ _ _).symm

end Walk


-- Until the last vertex, record ordinary arrows from a fixed source. At the last vertex,
-- record pairs of arrows through the middle, modulo sliding an arrow at the middle vertex.
namespace Probe

open Walk

variable {Z : Type u} [Category.{u} Z] (tier : Z ⥤ Stage.{u}) (X : Z)

structure Pair (Y : Z) where
  mid : Z
  hmid : tier.obj mid = .middle
  left : X ⟶ mid
  right : mid ⟶ Y

def Pair.Step {Y : Z} (p q : Pair tier X Y) : Prop :=
  ∃ t : p.mid ⟶ q.mid, p.left ≫ t = q.left ∧ t ≫ q.right = p.right

abbrev Paths (Y : Z) := Quot (Pair.Step (tier := tier) (X := X) (Y := Y))

def pathEval (Y : Z) : Paths tier X Y → (X ⟶ Y) :=
  Quot.lift (fun p => p.left ≫ p.right) (by
    intro p q h
    obtain ⟨k, hl, hr⟩ := h
    rw [← hl, Category.assoc, hr])

def pathMap {Y W : Z} (k : Y ⟶ W) : Paths tier X Y → Paths tier X W :=
  Quot.map (fun p => ⟨p.mid, p.hmid, p.left, p.right ≫ k⟩) (by
    intro p q h
    obtain ⟨t, hl, hr⟩ := h
    exact ⟨t, hl, by dsimp; rw [← Category.assoc, hr]⟩)

def Values (Y : Z) : Type u :=
  if tier.obj Y = .last then Paths tier X Y else X ⟶ Y

def lastEquiv {Y : Z} (h : tier.obj Y = .last) : Values tier X Y ≃ Paths tier X Y :=
  Equiv.cast (if_pos h)

def beforeEquiv {Y : Z} (h : tier.obj Y ≠ .last) : Values tier X Y ≃ (X ⟶ Y) :=
  Equiv.cast (if_neg h)

@[simp] theorem lastEquiv_symm_apply {Y : Z} (h : tier.obj Y = .last) (v : Paths tier X Y) :
    lastEquiv tier X h ((lastEquiv tier X h).symm v) = v := Equiv.apply_symm_apply _ _
@[simp] theorem beforeEquiv_symm_apply {Y : Z} (h : tier.obj Y ≠ .last) (v : X ⟶ Y) :
    beforeEquiv tier X h ((beforeEquiv tier X h).symm v) = v := Equiv.apply_symm_apply _ _

def valueEval {Y : Z} (v : Values tier X Y) : X ⟶ Y :=
  if h : tier.obj Y = .last then pathEval tier X Y (lastEquiv tier X h v)
  else beforeEquiv tier X h v

theorem valueEval_last {Y : Z} (h : tier.obj Y = .last) (v : Values tier X Y) :
    valueEval tier X v = pathEval tier X Y (lastEquiv tier X h v) := dif_pos h

theorem valueEval_before {Y : Z} (h : tier.obj Y ≠ .last) (v : Values tier X Y) :
    valueEval tier X v = beforeEquiv tier X h v := dif_neg h

theorem last_stays {Y W : Z} (k : Y ⟶ W) (h : tier.obj Y = .last) : tier.obj W = .last := by
  have step (i j : Stage.{u}) (t : Way i j) (hi : i = .last) : j = .last := by
    subst i
    cases t
    rfl
  exact step _ _ (tier.map k) h

abbrev Allowed (Y W : Z) : Prop := tier.obj Y ≠ .first ∨ tier.obj W ≠ .last

theorem middle_of_allowed {Y W : Z} (h : Allowed tier Y W) (hy : tier.obj Y ≠ .last)
    (hw : tier.obj W = .last) : tier.obj Y = .middle := by
  obtain h | h := h
  · cases ht : tier.obj Y
    · exact (h ht).elim
    · rfl
    · exact (hy ht).elim
  · exact (h hw).elim

def act {Y W : Z} (k : Y ⟶ W) (hk : Allowed tier Y W) (v : Values tier X Y) :
    Values tier X W :=
  if hw : tier.obj W = .last then
    if hy : tier.obj Y = .last then
      (lastEquiv tier X hw).symm (pathMap tier X k (lastEquiv tier X hy v))
    else
      (lastEquiv tier X hw).symm (Quot.mk _ ⟨Y, middle_of_allowed tier hk hy hw,
        beforeEquiv tier X hy v, k⟩)
  else
    let hy := fun h => hw (last_stays tier k h)
    (beforeEquiv tier X hw).symm (beforeEquiv tier X hy v ≫ k)

theorem act_eval {Y W : Z} (k : Y ⟶ W) (hk : Allowed tier Y W) (v : Values tier X Y) :
    valueEval tier X (act tier X k hk v) = valueEval tier X v ≫ k := by
  by_cases hw : tier.obj W = .last
  · by_cases hy : tier.obj Y = .last
    · simp only [act, valueEval, dif_pos hw, dif_pos hy, lastEquiv_symm_apply]
      induction lastEquiv tier X hy v using Quot.ind with
      | mk p => exact (Category.assoc p.left p.right k).symm
    · simp only [act, valueEval, dif_pos hw, dif_neg hy, lastEquiv_symm_apply]
      rfl
  · have hy : tier.obj Y ≠ .last := fun h => hw (last_stays tier k h)
    simp only [act, valueEval, dif_neg hw, dif_neg hy, beforeEquiv_symm_apply]

theorem act_id {Y : Z} (hk : Allowed tier Y Y) (v : Values tier X Y) :
    act tier X (𝟙 Y) hk v = v := by
  by_cases hy : tier.obj Y = .last
  · apply (lastEquiv tier X hy).injective
    simp only [act, dif_pos hy, lastEquiv_symm_apply]
    induction lastEquiv tier X hy v using Quot.ind with
    | mk p =>
      change Quot.mk _ ⟨p.mid, p.hmid, p.left, p.right ≫ 𝟙 Y⟩ = Quot.mk _ p
      cases p
      simp
  · apply (beforeEquiv tier X hy).injective
    simp [act, hy]

theorem act_comp {Y W V : Z} (k : Y ⟶ W) (l : W ⟶ V)
    (hk : Allowed tier Y W) (hl : Allowed tier W V) (hkl : Allowed tier Y V)
    (v : Values tier X Y) :
    act tier X (k ≫ l) hkl v = act tier X l hl (act tier X k hk v) := by
  by_cases hv : tier.obj V = .last
  · apply (lastEquiv tier X hv).injective
    by_cases hw : tier.obj W = .last
    · by_cases hy : tier.obj Y = .last
      · simp only [act, dif_pos hv, dif_pos hw, dif_pos hy, lastEquiv_symm_apply]
        induction lastEquiv tier X hy v using Quot.ind with
        | mk p =>
          change (Quot.mk _ (⟨p.mid, p.hmid, p.left, p.right ≫ (k ≫ l)⟩ : Pair tier X V) :
              Paths tier X V) = Quot.mk _ ⟨p.mid, p.hmid, p.left, (p.right ≫ k) ≫ l⟩
          rw [Category.assoc]
      · simp only [act, dif_pos hv, dif_pos hw, dif_neg hy, lastEquiv_symm_apply]
        rfl
    · have hy : tier.obj Y ≠ .last := fun h => hw (last_stays tier k h)
      simp only [act, dif_pos hv, dif_neg hw, dif_neg hy, lastEquiv_symm_apply, beforeEquiv_symm_apply]
      exact Quot.sound ⟨k, rfl, rfl⟩
  · have hw : tier.obj W ≠ .last := fun h => hv (last_stays tier l h)
    have hy : tier.obj Y ≠ .last := fun h => hw (last_stays tier k h)
    apply (beforeEquiv tier X hv).injective
    simp only [act, dif_neg hv, dif_neg hw, dif_neg hy, beforeEquiv_symm_apply, Category.assoc]

theorem act_pair {Y W : Z} (hY : tier.obj Y = .middle)
    (hW : tier.obj W = .last) (k : X ⟶ Y) (l : Y ⟶ W)
    (hk : Allowed tier X Y) (hl : Allowed tier Y W)
    (hn : tier.obj X ≠ .last) :
    lastEquiv tier X hW (act tier X l hl
      (act tier X k hk ((beforeEquiv tier X hn).symm (𝟙 X)))) =
      Quot.mk _ (⟨Y, hY, k, l⟩ : Pair tier X W) := by
  have hy : tier.obj Y ≠ .last := by rw [hY]; exact nofun
  simp only [act, dif_neg hy, dif_pos hW, lastEquiv_symm_apply, beforeEquiv_symm_apply,
    Category.id_comp]

end Probe

namespace Graded

variable {T : Graded B} {X : T.Total}

abbrev DecoratedHom (A : T.Total → Type u) (v : ∀ Y, A Y → (X ⟶ Y))
    {a b : B} (f : a ⟶ b) (x : T.Obj a) (y : T.Obj b) :=
  { k : T.Hom f x y × (A ⟨a,x⟩ → A ⟨b,y⟩) //
    ∀ s, v ⟨b,y⟩ (k.2 s) = v ⟨a,x⟩ s ≫ (⟨f,k.1⟩ : (⟨a,x⟩ : T.Total) ⟶ ⟨b,y⟩) }

theorem decorated_reindex (A : T.Total → Type u) (v : ∀ Y, A Y → (X ⟶ Y))
    {a b : B} {f g : a ⟶ b} {x : T.Obj a} {y : T.Obj b}
    (e : f = g) (k : DecoratedHom A v f x y) :
    (show DecoratedHom A v g x y from e ▸ k).val = (T.reindex e k.val.1, k.val.2) := by
  cases e
  rfl

abbrev decorate (T : Graded B) (A : T.Total → Type u) (X : T.Total)
    (v : ∀ Y, A Y → (X ⟶ Y)) : Graded B where
  Obj := T.Obj
  Hom := DecoratedHom A v
  id x := ⟨(T.id x, fun s => s), fun _ => (Category.comp_id _).symm⟩
  comp k l := ⟨(T.comp k.val.1 l.val.1, l.val.2 ∘ k.val.2), by
    intro s
    exact (l.property _).trans (by rw [k.property, Category.assoc]; rfl)⟩
  id_comp k := Subtype.ext ((decorated_reindex A v _ _).trans (Prod.ext (T.id_comp _) rfl))
  comp_id k := Subtype.ext ((decorated_reindex A v _ _).trans (Prod.ext (T.comp_id _) rfl))
  assoc k l m := Subtype.ext ((decorated_reindex A v _ _).trans (Prod.ext (T.assoc _ _ _) rfl))

abbrev forgetDecorate (T : Graded B) (A : T.Total → Type u) (X : T.Total)
    (v : ∀ Y, A Y → (X ⟶ Y)) : decorate T A X v ⟶ T where
  obj x := x
  map k := k.val.1
  map_id _ := rfl
  map_comp _ _ := rfl

structure Decoration {S T : Graded B} (K : S ⟶ T) (X : T.Total) (A : T.Total → Type u)
    (v : ∀ Y, A Y → (X ⟶ Y)) where
  act : ∀ {Y W : S.Total}, (Y ⟶ W) → A (K.total.obj Y) → A (K.total.obj W)
  eval : ∀ {Y W : S.Total} (k : Y ⟶ W) (s : A (K.total.obj Y)),
    v _ (act k s) = v _ s ≫ K.total.map k
  map_id : ∀ Y (s : A (K.total.obj Y)), act (𝟙 Y) s = s
  map_comp : ∀ {Y W V : S.Total} (k : Y ⟶ W) (l : W ⟶ V) (s : A (K.total.obj Y)),
    act (k ≫ l) s = act l (act k s)

def Decoration.toMap {S T : Graded B} {K : S ⟶ T} {X : T.Total} {A : T.Total → Type u}
    {v : ∀ Y, A Y → (X ⟶ Y)} (D : Decoration K X A v) : S ⟶ decorate T A X v where
  obj := K.obj
  map {a b f x y} k := ⟨(K.map k, D.act (⟨f,k⟩ : (⟨a,x⟩ : S.Total) ⟶ ⟨b,y⟩)),
    fun s => D.eval (⟨f,k⟩ : (⟨a,x⟩ : S.Total) ⟶ ⟨b,y⟩) s⟩
  map_id x := Subtype.ext (Prod.ext (K.map_id x) (funext (D.map_id ⟨_,x⟩)))
  map_comp {a b c f g x y z} k l := Subtype.ext
    (Prod.ext (K.map_comp k l) (funext (D.map_comp (⟨f,k⟩ : (⟨a,x⟩ : S.Total) ⟶ ⟨b,y⟩)
      (⟨g,l⟩ : (⟨b,y⟩ : S.Total) ⟶ ⟨c,z⟩))))

def Map.decoration {S T : Graded B} {X : T.Total} {A : T.Total → Type u}
    {v : ∀ Y, A Y → (X ⟶ Y)} (F : S ⟶ decorate T A X v) :
    Decoration (F ≫ forgetDecorate T A X v) X A v where
  act k := (F.map k.2).val.2
  eval k s := (F.map k.2).property s
  map_id Y s := congrArg (fun m => m.val.2 s) (F.map_id Y.2)
  map_comp k l s := congrArg (fun m => m.val.2 s) (F.map_comp k.2 l.2)

def Decoration.precomp {R S T : Graded B} {K : S ⟶ T} {X : T.Total} {A : T.Total → Type u}
    {v : ∀ Y, A Y → (X ⟶ Y)} (D : Decoration K X A v) (F : R ⟶ S) :
    Decoration (F ≫ K) X A v where
  act k := D.act (F.total.map k)
  eval k s := D.eval (F.total.map k) s
  map_id Y s := by
    exact (congrArg (fun (k : F.total.obj Y ⟶ F.total.obj Y) => D.act k s)
      (F.total.map_id Y)).trans (D.map_id _ _)
  map_comp {Y W V} k l s := by
    exact (congrArg (fun (m : F.total.obj Y ⟶ F.total.obj V) => D.act m s)
      (F.total.map_comp k l)).trans (D.map_comp _ _ _)

theorem Decoration.act_congr {S T : Graded B} {K : S ⟶ T} {X : T.Total} {A : T.Total → Type u}
    {v : ∀ Y, A Y → (X ⟶ Y)} {D E : Decoration K X A v} (h : D.toMap = E.toMap)
    {Y W : S.Total} (k : Y ⟶ W) (s : A (K.total.obj Y)) : D.act k s = E.act k s := by
  have h' : D.toMap.decoration = E.toMap.decoration := by
    have hfix (F G : S ⟶ decorate T A X v) (hfg : F = G) : HEq F.decoration G.decoration := by
      subst G
      rfl
    exact eq_of_heq (hfix _ _ h)
  exact congrArg (fun (D : Decoration K X A v) => D.act k s) h'

end Graded


namespace Walk

open OMA.MO475990.Graded

variable (P : Graded B) (L : Stage.{u} ⥤ B)

abbrev Pull := prodGraded (ofSlice (slice L)) P
abbrev FacePull (v : ObjectProperty Stage.{u}) := prodGraded (ofSlice (face L v)) P

abbrev pullIncl (v : ObjectProperty Stage.{u}) : FacePull P L v ⟶ Pull P L :=
  ((fromSliceFunctor (B := B)) ⋙ times P).map (incl L v)

abbrev pullInclOfLE {v w : ObjectProperty Stage.{u}} (h : v ≤ w) :
    FacePull P L v ⟶ FacePull P L w :=
  ((fromSliceFunctor (B := B)) ⋙ times P).map (inclOfLE L h)

abbrev tier : (Pull P L).Total ⥤ Stage.{u} :=
  (fst (ofSlice (slice L)) P).total ⋙ projectionForget (E := Cat.of Stage.{u}) L

theorem pulledPushout (hp : (times P).IsLeftAdjoint) :
    IsPushout (pullInclOfLE P L center_before) (pullInclOfLE P L center_after)
      (pullIncl P L before) (pullIncl P L after) := by
  let : (fromSliceFunctor (B := B)).IsEquivalence := gradingEquivalence.isEquivalence_inverse
  let U := (fromSliceFunctor (B := B)) ⋙ times P
  have hc : IsPushout (inclOfLE L center_before) (inclOfLE L center_after)
      (incl L before) (incl L after) := IsPushout.of_isColimit (walkingIsColimit L)
  exact U.map_isPushout hc

def FaceRule (v : ObjectProperty Stage.{u}) : Prop :=
  ∀ {i j}, v i → v j → i ≠ .first ∨ j ≠ .last

theorem before_rule : FaceRule before.{u} := fun _ hj => Or.inr hj
theorem after_rule : FaceRule after.{u} := fun hi _ => Or.inl hi

theorem faceAllowed {v : ObjectProperty Stage.{u}} (hv : FaceRule v)
    (Y W : (FacePull P L v).Total) :
    Probe.Allowed (tier P L) ((pullIncl P L v).total.obj Y) ((pullIncl P L v).total.obj W) :=
  hv Y.2.1.val.property W.2.1.val.property

def faceDecoration (X : (Pull P L).Total) {v : ObjectProperty Stage.{u}} (hv : FaceRule v) :
    Decoration (pullIncl P L v) X (Probe.Values (tier P L) X)
      (fun _ => Probe.valueEval (tier P L) X) where
  act {Y W} k s := Probe.act (tier P L) X ((pullIncl P L v).total.map k) (faceAllowed P L hv Y W) s
  eval k s := Probe.act_eval _ _ _ _ _
  map_id Y s := by
    exact (congrArg (fun k => Probe.act (tier P L) X k (faceAllowed P L hv Y Y) s)
      ((pullIncl P L v).total.map_id Y)).trans (Probe.act_id _ _ _ _)
  map_comp {Y W V} k l s := by
    exact (congrArg (fun m => Probe.act (tier P L) X m (faceAllowed P L hv Y V) s)
      ((pullIncl P L v).total.map_comp k l)).trans (Probe.act_comp _ _ _ _ _ _ _ _)

-- Pushout preservation extends the actions on the two edges. The two edges jointly
-- determine the extension after forgetting the actions, so it lies over the identity.
theorem extendDecoration (hp : (times P).IsLeftAdjoint) (X : (Pull P L).Total) :
    ∃ D : Decoration (𝟙 (Pull P L)) X (Probe.Values (tier P L) X)
        (fun _ => Probe.valueEval (tier P L) X),
      (D.precomp (pullIncl P L before)).toMap = (faceDecoration P L X before_rule).toMap ∧
      (D.precomp (pullIncl P L after)).toMap = (faceDecoration P L X after_rule).toMap := by
  let h := pulledPushout P L hp
  let d₁ := faceDecoration P L X before_rule
  let d₂ := faceDecoration P L X after_rule
  have he : pullInclOfLE P L center_before ≫ d₁.toMap =
      pullInclOfLE P L center_after ≫ d₂.toMap := rfl
  obtain ⟨F, hl, hr⟩ := h.exists_desc d₁.toMap d₂.toMap he
  let forget := forgetDecorate (Pull P L) (Probe.Values (tier P L) X) X
    (fun _ => Probe.valueEval (tier P L) X)
  have hf : F ≫ forget = 𝟙 (Pull P L) := by
    apply h.hom_ext
    · rw [Category.comp_id, ← Category.assoc, hl]
      rfl
    · rw [Category.comp_id, ← Category.assoc, hr]
      rfl
  have hex (K : Pull P L ⟶ Pull P L) (hK : F ≫ forget = K) :
      ∃ D : Decoration K X (Probe.Values (tier P L) X) (fun _ => Probe.valueEval (tier P L) X),
        pullIncl P L before ≫ D.toMap = d₁.toMap ∧ pullIncl P L after ≫ D.toMap = d₂.toMap := by
    subst K
    exact ⟨F.decoration, hl, hr⟩
  obtain ⟨D, hl', hr'⟩ := hex (𝟙 _) hf
  exact ⟨D, hl', hr'⟩

def faceObj {v : ObjectProperty Stage.{u}} (Y : (Pull P L).Total)
    (hy : v ((tier P L).obj Y)) : (FacePull P L v).Total :=
  ⟨Y.grade, (⟨⟨Y.value.1.val, hy⟩, Y.value.1.property⟩, Y.value.2)⟩

theorem restrict_lift {v : ObjectProperty Stage.{u}} {a b : B} {f : a ⟶ b}
    {s t : v.FullSubcategory} (k : s ⟶ t) (h : L.IsHomLift f (v.ι.map k)) :
    (restriction L v).IsHomLift f k := by
  let _ := h
  exact IsHomLift.of_fac (restriction L v) f k
    (IsHomLift.domain_eq L f (v.ι.map k)) (IsHomLift.codomain_eq L f (v.ι.map k))
    (IsHomLift.fac L f (v.ι.map k))

def faceHom {v : ObjectProperty Stage.{u}} {Y W : (Pull P L).Total}
    (k : Y ⟶ W) (hy : v ((tier P L).obj Y)) (hw : v ((tier P L).obj W)) :
    faceObj P L Y hy ⟶ faceObj P L W hw :=
  ⟨k.1, (⟨⟨k.2.1.val⟩, restrict_lift L _ k.2.1.property⟩, k.2.2)⟩

-- Act on the identity at the source. The result is a class of lifted pairs whose
-- composite is the given arrow. Every lifted pair for that arrow has this class.
theorem decodePaths (hp : (times P).IsLeftAdjoint) {X Y : (Pull P L).Total}
    (hx : (tier P L).obj X = .first) (hy : (tier P L).obj Y = .last) :
    ∃ d : (X ⟶ Y) → Probe.Paths (tier P L) X Y,
      (∀ k, Probe.pathEval (tier P L) X Y (d k) = k) ∧
      ∀ p : Probe.Pair (tier P L) X Y, d (p.left ≫ p.right) = Quot.mk _ p := by
  let τ := tier P L
  obtain ⟨D, hD₁, hD₂⟩ := extendDecoration P L hp X
  have hn : τ.obj X ≠ .last := by rw [show τ.obj X = .first from hx]; exact nofun
  let i := (Probe.beforeEquiv τ X hn).symm (𝟙 X)
  let q := Probe.lastEquiv τ X hy
  let H (k : X ⟶ Y) := q (D.act k i)
  refine ⟨H, fun k => ?_, fun p => ?_⟩
  · change Probe.pathEval τ X Y (q (D.act k i)) = k
    calc
      _ = Probe.valueEval τ X (D.act k i) := (Probe.valueEval_last τ X hy _).symm
      _ = Probe.valueEval τ X i ≫ k := D.eval k i
      _ = k := by
        unfold i
        rw [Probe.valueEval_before τ X hn, Probe.beforeEquiv_symm_apply, Category.id_comp]
  · have hb {U V : (Pull P L).Total} (k : U ⟶ V) (hu : before (τ.obj U)) (hv : before (τ.obj V))
        (s : Probe.Values τ X U) :
        D.act k s = Probe.act τ X k (Or.inr hv) s := by
      have he := Decoration.act_congr hD₁ (faceHom P L k hu hv) s
      exact he
    have ha {U V : (Pull P L).Total} (k : U ⟶ V) (hu : after (τ.obj U)) (hv : after (τ.obj V))
        (s : Probe.Values τ X U) :
        D.act k s = Probe.act τ X k (Or.inl hu) s := by
      have he := Decoration.act_congr hD₂ (faceHom P L k hu hv) s
      exact he
    have hb₀ : before (τ.obj X) := by
      change τ.obj X ≠ .last
      exact hn
    have hb₁ : before (τ.obj p.mid) := by
      change τ.obj p.mid ≠ .last
      rw [show τ.obj p.mid = .middle from p.hmid]
      exact nofun
    have ha₁ : after (τ.obj p.mid) := by
      change τ.obj p.mid ≠ .first
      rw [show τ.obj p.mid = .middle from p.hmid]
      exact nofun
    have ha₂ : after (τ.obj Y) := by
      change τ.obj Y ≠ .first
      rw [show τ.obj Y = .last from hy]
      exact nofun
    change q (D.act (p.left ≫ p.right) i) = _
    calc
      _ = q (D.act p.right (D.act p.left i)) := congrArg q (D.map_comp p.left p.right i)
      _ = q (Probe.act τ X p.right (Or.inl ha₁) (Probe.act τ X p.left (Or.inr hb₁) i)) := by
        erw [hb p.left hb₀ hb₁, ha p.right ha₁ ha₂]
      _ = _ := Probe.act_pair τ X p.hmid hy p.left p.right _ _ hn

def point (i : Stage.{u}) (x : P.Obj (L.obj i)) : (Pull P L).Total :=
  ⟨L.obj i, (⟨i, rfl⟩, x)⟩

def arrow {i j : Stage.{u}} {x : P.Obj (L.obj i)} {y : P.Obj (L.obj j)}
    (w : i ⟶ j) (k : P.Hom (L.map w) x y) : point P L i x ⟶ point P L j y :=
  ⟨L.map w, (⟨w, .map w⟩, k)⟩

def pointCases {R : (Pull P L).Total → Sort*}
    (h : ∀ i x, R (point P L i x)) (t : (Pull P L).Total) : R t := by
  obtain ⟨b, ⟨⟨i, hi⟩, x⟩⟩ := t
  change L.obj i = b at hi
  subst b
  exact h i x

def arrowCases {i j : Stage.{u}} {x : P.Obj (L.obj i)} {y : P.Obj (L.obj j)}
    {R : (point P L i x ⟶ point P L j y) → Sort*}
    (h : ∀ (w : i ⟶ j) (k : P.Hom (L.map w) x y), R (arrow P L w k))
    (t : point P L i x ⟶ point P L j y) : R t := by
  obtain ⟨f, ⟨⟨w, hw⟩, k⟩⟩ := t
  have he : f = L.map w := @IsHomLift.eq_of_isHomLift _ _ _ _ L i j f w hw
  subst f
  exact h w k

abbrev edge {C : Type u} [Category.{u} C] {a b c : C} (f : a ⟶ b) (g : b ⟶ c) : Stage.{u} ⥤ C :=
  diagram f g

abbrev leftWay : (Stage.first : Stage.{u}) ⟶ Stage.middle := Way.left
abbrev rightWay : (Stage.middle : Stage.{u}) ⟶ Stage.last := Way.right
abbrev longWay : (Stage.first : Stage.{u}) ⟶ Stage.last := Way.long

variable {P} {L}
variable {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x : P.Obj a} {z : P.Obj c}

def partsToPair (t : Parts P f g x z) :
    Probe.Pair (tier P (edge f g))
      (point P (edge f g) .first x) (point P (edge f g) .last z) :=
  ⟨point P (edge f g) .middle t.mid, by rfl,
    arrow P (edge f g) leftWay t.left, arrow P (edge f g) rightWay t.right⟩

def pairCases
    {R : Probe.Pair (tier P (edge f g))
        (point P (edge f g) .first x) (point P (edge f g) .last z) → Sort*}
    (h : ∀ t : Parts P f g x z, R (partsToPair f g t))
    (p : Probe.Pair (tier P (edge f g)) (point P (edge f g) .first x) (point P (edge f g) .last z)) :
    R p := by
  obtain ⟨m, hm, l, r⟩ := p
  induction m using pointCases with
  | h i y =>
    change i = .middle at hm
    subst i
    induction l using arrowCases with
    | h w k =>
      change Way .first .middle at w
      cases w
      induction r using arrowCases with
      | h w' k' =>
        change Way .middle .last at w'
        cases w'
        exact h ⟨y, k, k'⟩

def pairToParts
    (p : Probe.Pair (tier P (edge f g)) (point P (edge f g) .first x) (point P (edge f g) .last z)) :
    Parts P f g x z := pairCases f g (R := fun _ => Parts P f g x z) (fun t => t) p

@[simp] theorem pairToParts_partsToPair (t : Parts P f g x z) :
    pairToParts f g (partsToPair f g t) = t := rfl

theorem grade_eq_of_arrow_eq {P : Graded B} {L : Stage.{u} ⥤ B} {i j : Stage.{u}}
    {x : P.Obj (L.obj i)} {y : P.Obj (L.obj j)}
    {k l : point P L i x ⟶ point P L j y} (h : k = l) (e : k.1 = l.1) :
    P.reindex e k.2.2 = l.2.2 := by cases h; rfl

theorem pairToParts_step {m n : Probe.Pair (tier P (edge f g))
      (point P (edge f g) .first x) (point P (edge f g) .last z)}
    (hm : Probe.Pair.Step _ _ m n) : (pairToParts f g m).Step (pairToParts f g n) := by
  induction m using pairCases with
  | h m =>
    induction n using pairCases with
    | h n =>
      obtain ⟨k, hl, hr⟩ := hm
      induction k using arrowCases with
      | h w t =>
        change Way .middle .middle at w
        cases w
        refine ⟨t, ?_, ?_⟩
        · exact grade_eq_of_arrow_eq hl (Category.comp_id f)
        · exact grade_eq_of_arrow_eq hr (Category.id_comp g)

theorem eqv_restrict {α β : Type*} {r : α → α → Prop} {F : α → β}
    (hr : ∀ x y, r x y → F x = F y) (k : β) {x y : α} (h : Relation.EqvGen r x y)
    (hx : F x = k) (hy : F y = k) :
    Relation.EqvGen (fun a b : { t : α // F t = k } => r a.val b.val) ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | rel _ _ h => exact .rel _ _ h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ (ih hy hx)
  | trans a b c hab _ ih₁ ih₂ =>
    have hb : F b = k := (eqv_map_eq F hab hr).symm.trans hx
    exact .trans _ ⟨b,hb⟩ _ (ih₁ hx hb) (ih₂ hb hy)

theorem connected_of_adjoint (P : Graded B) (hp : (times P).IsLeftAdjoint) : ConnectedLifts P := by
  intro a b c f g x z k
  let L := edge f g
  let X := point P L .first x
  let Y := point P L .last z
  obtain ⟨d, hd, hd'⟩ := decodePaths P L hp (X := X) (Y := Y) rfl rfl
  have hk : ∃ t : Parts P f g x z, arrow P L longWay t.join = arrow P L longWay k := by
    have hex := hd (arrow P L longWay k)
    generalize d (arrow P L longWay k) = s at hex
    induction s using Quot.ind with
    | mk p =>
      induction p using pairCases with
      | h t =>
        exact ⟨t, hex⟩
  obtain ⟨t, ht⟩ := hk
  refine ⟨⟨⟨t, grade_eq_of_arrow_eq ht rfl⟩⟩, ?_⟩
  intro l r
  let s := Probe.Pair.Step (tier P L) X (Y := Y)
  have hquot : Quot.mk s (partsToPair f g l.val) = Quot.mk s (partsToPair f g r.val) := by
    calc
      _ = d (arrow P L longWay l.val.join) := (hd' (partsToPair f g l.val)).symm
      _ = d (arrow P L longWay r.val.join) :=
        congrArg (fun v => d (arrow P L longWay v)) (l.property.trans r.property.symm)
      _ = _ := hd' (partsToPair f g r.val)
  have h := map_eqv (pairToParts f g) (fun _ _ h => pairToParts_step f g h) (Quot.eqvGen_exact hquot)
  have hc : Relation.EqvGen Parts.Step l.val r.val := by
    simpa only [pairToParts_partsToPair] using h
  exact eqv_restrict (F := Parts.join) (r := Parts.Step) (x := l.val) (y := r.val)
    (fun _ _ h => Parts.step_join h) k hc l.property r.property

end Walk

end OMA.MO475990

open OMA.MO475990 OMA.S_mo_475990 in
theorem OMA.solution : type_of% @OMA.S_mo_475990.main := by
  intro E B p
  let X : Over B := Over.mk p.toCatHom
  change (prod.functor.flip.obj X).IsLeftAdjoint ↔ IsConduche p
  rw [← Graded.times_iff X, ← Graded.connected_iff p]
  exact ⟨Walk.connected_of_adjoint _, Graded.times_isLeftAdjoint⟩
