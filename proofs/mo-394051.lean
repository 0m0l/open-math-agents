import OMAStatements.S_mo_394051

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace OMA.P_mo_394051

universe w u

section Sub

variable {E : Type u} [Category.{w} E] {X : Type w} (g : X → E)

/-- The objects of the small full subcategory of `E` on the range of `g`. -/
abbrev SubObj : Type w := Shrink.{w} (Set.range g)

/-- The inclusion of these objects into `E`. -/
def subIncl : SubObj g → E := fun t => ((equivShrink (Set.range g)).symm t).1

/-- The small full subcategory of `E` on the range of `g`. -/
abbrev Sub : Type w := InducedCategory E (subIncl g)

omit [Category.{w} E] in
lemma subIncl_equivShrink (x : E) (hx : x ∈ Set.range g) :
    subIncl g (equivShrink (Set.range g) ⟨x, hx⟩) = x := by
  simp [subIncl]

variable {A : Type*} [Category A]

/-- Factor a functor whose objects lie in the range of `g` through the small subcategory. -/
def factorThru (F : A ⥤ E) (h : ∀ a, F.obj a ∈ Set.range g) : A ⥤ Sub g where
  obj a := equivShrink (Set.range g) ⟨F.obj a, h a⟩
  map {a b} f := InducedCategory.homMk
    (eqToHom (subIncl_equivShrink g _ (h a)) ≫ F.map f ≫
      eqToHom (subIncl_equivShrink g _ (h b)).symm)
  map_id a := by
    apply InducedCategory.hom_ext
    change eqToHom _ ≫ F.map (𝟙 a) ≫ eqToHom _ = 𝟙 _
    simp
  map_comp f f' := by
    apply InducedCategory.hom_ext
    change eqToHom _ ≫ F.map (f ≫ f') ≫ eqToHom _ =
      (eqToHom _ ≫ F.map f ≫ eqToHom _) ≫ (eqToHom _ ≫ F.map f' ≫ eqToHom _)
    simp

lemma factorThru_comp (F : A ⥤ E) (h : ∀ a, F.obj a ∈ Set.range g) :
    factorThru g F h ⋙ inducedFunctor (subIncl g) = F := by
  fapply CategoryTheory.Functor.ext
  · intro a
    exact subIncl_equivShrink g _ (h a)
  · intro a b f
    rfl

lemma factorThru_congr {F F' : A ⥤ E} (e : F = F') (h : ∀ a, F.obj a ∈ Set.range g)
    (h' : ∀ a, F'.obj a ∈ Set.range g) : factorThru g F h = factorThru g F' h' := by
  subst e
  rfl

lemma comp_factorThru {A' : Type*} [Category A'] (K : A' ⥤ A) (F : A ⥤ E)
    (h : ∀ a, F.obj a ∈ Set.range g) :
    K ⋙ factorThru g F h = factorThru g (K ⋙ F) (fun a => h (K.obj a)) := rfl

end Sub

section Big

variable {J : Type w} [SmallCategory J] {D : J ⥤ Cat.{w, w}} {c : Cocone D}

variable {E : Type u} [Category.{w} E]

/-- A colimit of small categories is also a colimit against large targets: uniqueness. -/
lemma bigUniq (hc : IsColimit c) (L L' : (c.pt : Type w) ⥤ E)
    (h : ∀ j, (c.ι.app j).toFunctor ⋙ L = (c.ι.app j).toFunctor ⋙ L') : L = L' := by
  let g : ((c.pt : Type w) ⊕ (c.pt : Type w)) → E := Sum.elim L.obj L'.obj
  have hL : ∀ a, L.obj a ∈ Set.range g := fun a => ⟨Sum.inl a, rfl⟩
  have hL' : ∀ a, L'.obj a ∈ Set.range g := fun a => ⟨Sum.inr a, rfl⟩
  have key : (Cat.Hom.ofFunctor (factorThru g L hL) : c.pt ⟶ Cat.of (Sub g)) =
      Cat.Hom.ofFunctor (factorThru g L' hL') := by
    refine hc.hom_ext (fun j => ?_)
    apply Cat.Hom.ext
    change (c.ι.app j).toFunctor ⋙ factorThru g L hL =
      (c.ι.app j).toFunctor ⋙ factorThru g L' hL'
    rw [comp_factorThru, comp_factorThru]
    exact factorThru_congr g (h j) _ _
  have key' : factorThru g L hL = factorThru g L' hL' := congrArg Cat.Hom.toFunctor key
  rw [← factorThru_comp g L hL, ← factorThru_comp g L' hL', key']

lemma memRange (F : ∀ j, (D.obj j : Type w) ⥤ E) (j : J) (a : (D.obj j : Type w)) :
    (F j).obj a ∈ Set.range (fun p : (Σ j, (D.obj j : Type w)) => (F p.1).obj p.2) :=
  ⟨⟨j, a⟩, rfl⟩

/-- The cocone used to construct the descended functor. -/
def bigCocone (F : ∀ j, (D.obj j : Type w) ⥤ E)
    (hF : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), (D.map f).toFunctor ⋙ F j' = F j) : Cocone D where
  pt := Cat.of (Sub (fun p : (Σ j, (D.obj j : Type w)) => (F p.1).obj p.2))
  ι :=
    { app := fun j => Cat.Hom.ofFunctor (factorThru _ (F j) (memRange F j))
      naturality := by
        intro j j' f
        apply Cat.Hom.ext
        change (D.map f).toFunctor ⋙ factorThru _ (F j') _ = factorThru _ (F j) _ ⋙ 𝟭 _
        rw [comp_factorThru, Functor.comp_id]
        exact factorThru_congr _ (hF f) _ _ }

/-- A colimit of small categories is also a colimit against large targets: existence. -/
def bigDesc (hc : IsColimit c) (F : ∀ j, (D.obj j : Type w) ⥤ E)
    (hF : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), (D.map f).toFunctor ⋙ F j' = F j) :
    (c.pt : Type w) ⥤ E :=
  (hc.desc (bigCocone F hF)).toFunctor ⋙ inducedFunctor (subIncl _)

lemma bigDesc_fac (hc : IsColimit c) (F : ∀ j, (D.obj j : Type w) ⥤ E)
    (hF : ∀ ⦃j j' : J⦄ (f : j ⟶ j'), (D.map f).toFunctor ⋙ F j' = F j) (j : J) :
    (c.ι.app j).toFunctor ⋙ bigDesc hc F hF = F j := by
  have h1 := congrArg Cat.Hom.toFunctor (hc.fac (bigCocone F hF) j)
  have h2 : (c.ι.app j).toFunctor ⋙ (hc.desc (bigCocone F hF)).toFunctor =
      factorThru _ (F j) (memRange F j) := h1
  exact (congrArg (fun G => G ⋙ inducedFunctor (subIncl _)) h2).trans (factorThru_comp _ _ _)

end Big

section ArrowOf

variable {A : Type*} [Category A] {T : Type*} [Category T]

/-- A natural transformation as a functor to the arrow category. -/
def arrowOf {G H : A ⥤ T} (α : G ⟶ H) : A ⥤ Arrow T where
  obj a := Arrow.mk (α.app a)
  map f := Arrow.homMk (G.map f) (H.map f) (α.naturality f)
  map_id a := by ext <;> simp
  map_comp f f' := by ext <;> simp

end ArrowOf

section NatExt

variable {J : Type w} [SmallCategory J] {D : J ⥤ Cat.{w, w}} {c : Cocone D}

variable {T : Type u} [Category.{w} T]

lemma natTrans_ext (hc : IsColimit c) {G H : (c.pt : Type w) ⥤ T} (α β : G ⟶ H)
    (h : ∀ j a, α.app ((c.ι.app j).toFunctor.obj a) = β.app ((c.ι.app j).toFunctor.obj a)) :
    α = β := by
  have key : arrowOf α = arrowOf β := by
    refine bigUniq hc _ _ (fun j => ?_)
    have e : Functor.whiskerLeft (c.ι.app j).toFunctor α =
        Functor.whiskerLeft (c.ι.app j).toFunctor β := by
      ext a
      exact h j a
    change arrowOf (Functor.whiskerLeft (c.ι.app j).toFunctor α) =
      arrowOf (Functor.whiskerLeft (c.ι.app j).toFunctor β)
    rw [e]
  ext x
  have := congrArg (fun F => F.obj x) key
  exact (Arrow.mk_inj _ _).1 this

end NatExt


section ArrowLemmas

variable {A : Type*} [Category A] {T : Type*} [Category T]

lemma arrowOf_left {G H : A ⥤ T} (α : G ⟶ H) : arrowOf α ⋙ Arrow.leftFunc = G := rfl

lemma arrowOf_right {G H : A ⥤ T} (α : G ⟶ H) : arrowOf α ⋙ Arrow.rightFunc = H := rfl

lemma eqToHom_sandwich {X X' X'' Y Y' Y'' : T} (p : X = X') (q : X' = X'') (f : X'' ⟶ Y'')
    (r : Y'' = Y') (t : Y' = Y) (p' : X = X'') (t' : Y'' = Y) :
    eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom r) ≫ eqToHom t = eqToHom p' ≫ f ≫ eqToHom t' := by
  subst p q r t
  simp

lemma eqToHom_id_sandwich {X Y : T} (p : X = Y) (q : Y = X) :
    eqToHom p ≫ 𝟙 Y ≫ eqToHom q = 𝟙 X := by
  subst p
  simp

lemma eqToHom_comp_sandwich {X X' Y Y' Z Z' : T} (p : X' = X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (q : Z = Z') (r : Y = Y') (r' : Y' = Y) :
    eqToHom p ≫ (f ≫ g) ≫ eqToHom q = (eqToHom p ≫ f ≫ eqToHom r) ≫ (eqToHom r' ≫ g ≫ eqToHom q) := by
  subst p q r
  simp

lemma eqToHom_id_sandwich' {X Y : T} (p : X = Y) (q : Y = X) (f : Y ⟶ Y) (hf : f = 𝟙 Y) :
    eqToHom p ≫ f ≫ eqToHom q = 𝟙 X := by
  subst hf
  exact eqToHom_id_sandwich p q

lemma eqToHom_comp_sandwich' {X X' Y Y' Z Z' : T} (p : X' = X) (f : X ⟶ Y) (g : Y ⟶ Z)
    (q : Z = Z') (r : Y = Y') (r' : Y' = Y) (k : X ⟶ Z) (hk : k = f ≫ g) :
    eqToHom p ≫ k ≫ eqToHom q = (eqToHom p ≫ f ≫ eqToHom r) ≫ (eqToHom r' ≫ g ≫ eqToHom q) := by
  subst hk
  exact eqToHom_comp_sandwich p f g q r r'

lemma arrow_hom_of_eq {X Y : Arrow T} (h : X = Y) :
    X.hom = eqToHom (congrArg Comma.left h) ≫ Y.hom ≫ eqToHom (congrArg Comma.right h).symm := by
  subst h
  simp

end ArrowLemmas

section Main

open OMA.S_mo_394051

variable {J : Type w} [SmallCategory J] {D : J ⥤ Cat.{w, w}} {c : Cocone D}
  (hc' : IsColimit (Cat.opFunctor.mapCocone c))

/-- The legs of a cone over the presheaf diagram, as functors. -/
abbrev S (s : Cone (D.op ⋙ psh)) (j : J) :
    (s.pt : Type (w + 1)) ⥤ (((D ⋙ Cat.opFunctor).obj j : Type w) ⥤ Type w) :=
  (s.π.app (op j)).toFunctor

/-- The leg of the opposite colimit cocone, as a functor. -/
abbrev ιo (c : Cocone D) (j : J) :
    ((D ⋙ Cat.opFunctor).obj j : Type w) ⥤ ((Cat.opFunctor.mapCocone c).pt : Type w) :=
  ((Cat.opFunctor.mapCocone c).ι.app j).toFunctor

lemma S_w (s : Cone (D.op ⋙ psh)) {j j' : J} (f : j ⟶ j') :
    S s j' ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj ((D ⋙ Cat.opFunctor).map f).toFunctor =
      S s j :=
  congrArg Cat.Hom.toFunctor (s.w f.op)

lemma hobj (s : Cone (D.op ⋙ psh)) (b : (s.pt : Type (w + 1))) :
    ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
      ((D ⋙ Cat.opFunctor).map f).toFunctor ⋙ (S s j').obj b = (S s j).obj b :=
  fun _ _ f => Functor.congr_obj (S_w s f) b

/-- The object part of the lift. -/
def objL (s : Cone (D.op ⋙ psh)) (b : (s.pt : Type (w + 1))) :
    ((Cat.opFunctor.mapCocone c).pt : Type w) ⥤ Type w :=
  bigDesc hc' (fun j => (S s j).obj b) (hobj s b)

lemma objL_fac (s : Cone (D.op ⋙ psh)) (b : (s.pt : Type (w + 1))) (j : J) :
    ιo c j ⋙ objL hc' s b = (S s j).obj b :=
  bigDesc_fac hc' _ _ j

lemma harr (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') :
    ∀ ⦃j j' : J⦄ (f : j ⟶ j'),
      ((D ⋙ Cat.opFunctor).map f).toFunctor ⋙ arrowOf ((S s j').map β) =
        arrowOf ((S s j).map β) := by
  intro j j' f
  exact congrArg
    (fun (P : (s.pt : Type (w + 1)) ⥤ (((D ⋙ Cat.opFunctor).obj j : Type w) ⥤ Type w)) =>
      arrowOf (P.map β)) (S_w s f)

/-- The arrow-valued functor attached to a morphism of the cone vertex. -/
def M (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') :
    ((Cat.opFunctor.mapCocone c).pt : Type w) ⥤ Arrow (Type w) :=
  bigDesc hc' (fun j => arrowOf ((S s j).map β)) (harr s β)

lemma M_fac (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') (j : J) :
    ιo c j ⋙ M hc' s β = arrowOf ((S s j).map β) :=
  bigDesc_fac hc' _ _ j

lemma hleft (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') :
    M hc' s β ⋙ Arrow.leftFunc = objL hc' s b := by
  refine bigUniq hc' _ _ (fun j => ?_)
  change (ιo c j ⋙ M hc' s β) ⋙ Arrow.leftFunc = ιo c j ⋙ objL hc' s b
  rw [M_fac, objL_fac, arrowOf_left]

lemma hright (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') :
    M hc' s β ⋙ Arrow.rightFunc = objL hc' s b' := by
  refine bigUniq hc' _ _ (fun j => ?_)
  change (ιo c j ⋙ M hc' s β) ⋙ Arrow.rightFunc = ιo c j ⋙ objL hc' s b'
  rw [M_fac, objL_fac, arrowOf_right]

/-- The morphism part of the lift. -/
def γ (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') :
    objL hc' s b ⟶ objL hc' s b' :=
  eqToHom (hleft hc' s β).symm ≫ Functor.whiskerLeft (M hc' s β) Arrow.leftToRight ≫
    eqToHom (hright hc' s β)

lemma objL_obj (s : Cone (D.op ⋙ psh)) (b : (s.pt : Type (w + 1))) (j : J)
    (a : ((D ⋙ Cat.opFunctor).obj j : Type w)) :
    (objL hc' s b).obj ((ιo c j).obj a) = ((S s j).obj b).obj a :=
  Functor.congr_obj (objL_fac hc' s b j) a

lemma γ_app (s : Cone (D.op ⋙ psh)) {b b' : (s.pt : Type (w + 1))} (β : b ⟶ b') (j : J)
    (a : ((D ⋙ Cat.opFunctor).obj j : Type w)) :
    (γ hc' s β).app ((ιo c j).obj a) =
      eqToHom (objL_obj hc' s b j a) ≫ ((S s j).map β).app a ≫
        eqToHom (objL_obj hc' s b' j a).symm := by
  have e : (M hc' s β).obj ((ιo c j).obj a) = Arrow.mk (((S s j).map β).app a) :=
    Functor.congr_obj (M_fac hc' s β j) a
  simp only [γ, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app, Arrow.leftToRight_app]
  rw [arrow_hom_of_eq e]
  exact eqToHom_sandwich _ _ _ _ _ _ _

/-- The lift of a cone over the presheaf diagram. -/
def liftF (s : Cone (D.op ⋙ psh)) :
    (s.pt : Type (w + 1)) ⥤ (((Cat.opFunctor.mapCocone c).pt : Type w) ⥤ Type w) where
  obj b := objL hc' s b
  map β := γ hc' s β
  map_id b := by
    refine natTrans_ext hc' _ _ (fun j a => ?_)
    change (γ hc' s (𝟙 b)).app ((ιo c j).obj a) = 𝟙 _
    rw [γ_app]
    exact eqToHom_id_sandwich' _ _ _ (by rw [CategoryTheory.Functor.map_id, NatTrans.id_app])
  map_comp {b b' b''} β β' := by
    refine natTrans_ext hc' _ _ (fun j a => ?_)
    change (γ hc' s (β ≫ β')).app ((ιo c j).obj a) =
      (γ hc' s β).app ((ιo c j).obj a) ≫ (γ hc' s β').app ((ιo c j).obj a)
    rw [γ_app, γ_app, γ_app]
    exact eqToHom_comp_sandwich' _ _ _ _ _ _ _ (by rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app])

lemma uniqF (s : Cone (D.op ⋙ psh))
    (m : (s.pt : Type (w + 1)) ⥤ (((Cat.opFunctor.mapCocone c).pt : Type w) ⥤ Type w))
    (hm' : ∀ j : J, m ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj (ιo c j) = S s j) :
    m = liftF hc' s := by
  have hobjm : ∀ b, m.obj b = objL hc' s b := fun b =>
    bigUniq hc' _ _ (fun j => (Functor.congr_obj (hm' j) b).trans (objL_fac hc' s b j).symm)
  fapply CategoryTheory.Functor.ext
  · exact hobjm
  · intro b b' β
    refine natTrans_ext hc' _ _ (fun j a => ?_)
    have h1 := NatTrans.congr_app (Functor.congr_hom (hm' j) β) a
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app] at h1
    change (m.map β).app ((ιo c j).obj a) =
      (eqToHom (hobjm b) ≫ γ hc' s β ≫ eqToHom (hobjm b').symm).app ((ιo c j).obj a)
    rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app, γ_app]
    refine h1.trans ?_
    exact (eqToHom_sandwich _ _ _ _ _ _ _).symm

/-- The presheaf cone on the colimit is a limit cone. -/
def isLimit : IsLimit (psh.mapCone c.op) where
  lift s := Cat.Hom.ofFunctor (liftF hc' s)
  fac s j := by
    apply Cat.Hom.ext
    change liftF hc' s ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj (ιo c (unop j)) = S s (unop j)
    fapply CategoryTheory.Functor.ext
    · intro b
      exact objL_fac hc' s b (unop j)
    · intro b b' β
      refine NatTrans.ext (funext fun a => ?_)
      change (γ hc' s β).app ((ιo c (unop j)).obj a) =
        (eqToHom (objL_fac hc' s b (unop j)) ≫ (S s (unop j)).map β ≫
          eqToHom (objL_fac hc' s b' (unop j)).symm).app a
      rw [γ_app, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  uniq s m hm :=
    Cat.Hom.ext (uniqF hc' s m.toFunctor (fun j => congrArg Cat.Hom.toFunctor (hm (op j))))

end Main

end OMA.P_mo_394051

end

theorem OMA.solution : type_of% @OMA.S_mo_394051.main := by
  intro J _ D c hc
  exact ⟨OMA.P_mo_394051.isLimit (isColimitOfPreserves Cat.opEquivalence.functor hc)⟩
