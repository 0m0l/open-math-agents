import OMAStatements.S_mo_404481

open CategoryTheory Limits AlgebraicGeometry OMA.S_mo_404481

universe u

namespace PicTransport

noncomputable section

variable {X Y Z W : Scheme.{u}}

def square (a : X ⟶ Y) (b : Y ⟶ W) (c : X ⟶ Z) (d : Z ⟶ W)
    (h : a ≫ b = c ≫ d) (L : W.Modules) :
    pb a (pb b L) ≅ pb c (pb d L) :=
  (Scheme.Modules.pullbackComp a b).app L ≪≫
    (Scheme.Modules.pullbackCongr h).app L ≪≫
    ((Scheme.Modules.pullbackComp c d).app L).symm

def unitIso {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final] :
    (SheafOfModules.pullback.{u} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

lemma triv (a : X ⟶ Y) {L : Y.Modules} (h : Trivial L) : Trivial (pb a L) := by
  let : (SheafOfModules.pushforward.{u} a.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction a).isRightAdjoint
  let : (TopologicalSpace.Opens.map a.base).Final := by
    constructor
    intro V
    let B : StructuredArrow V (TopologicalSpace.Opens.map a.base) :=
      StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (show V ≤ ⊤ from le_top))
    apply isConnected_of_isTerminal (x := B)
    refine IsTerminal.ofUniqueHom (fun J => StructuredArrow.homMk
      (homOfLE (show J.right ≤ (⊤ : Y.Opens) from le_top)) (by apply Subsingleton.elim)) ?_
    intro J f
    ext
    apply Subsingleton.elim
  exact ⟨(Scheme.Modules.pullback a).mapIso h.some ≪≫
    unitIso a.toRingCatSheafHom⟩

lemma line (a : X ⟶ Y) {L : Y.Modules} (h : IsLineBundle L) : IsLineBundle (pb a L) := by
  intro x
  obtain ⟨U, hx, ht⟩ := h (a x)
  exact ⟨a ⁻¹ᵁ U, hx, ⟨square _ _ (a ∣_ U) U.ι (morphismRestrict_ι a U).symm L ≪≫
    (triv (a ∣_ U) ht).some⟩⟩

variable {T U : Scheme.{u}} {F : PointedFamily T} {G : PointedFamily U}

def liftAt (g : T ⟶ U) (a : F.total ⟶ G.total) (ha : a ≫ G.proj = F.proj ≫ g) (t : X ⟶ T) (w : X ⟶ U) (hw : t ≫ g = w) :
    pullback F.proj t ⟶ pullback G.proj w :=
  pullback.map _ _ _ _ a (𝟙 _) g (by simp [ha]) (by simp [hw])

lemma natural (g : T ⟶ U) (a : F.total ⟶ G.total) (ha : a ≫ G.proj = F.proj ≫ g)
    (t : X ⟶ T) (v : Y ⟶ T) (w : Y ⟶ U) (hw : v ≫ g = w) (x : X ⟶ Y) (hx : x ≫ v = t) :
    along F.proj t v x hx ≫ liftAt g a ha v w hw =
    liftAt g a ha t (t ≫ g) rfl ≫ along G.proj (t ≫ g) w x (by rw [← hw, ← Category.assoc, hx]) := by
  apply pullback.hom_ext <;> simp [along, liftAt, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

lemma good (g : T ⟶ U) (a : F.total ⟶ G.total) (ha : a ≫ G.proj = F.proj ≫ g)
    (hz : F.zero ≫ a = g ≫ G.zero) {L : G.total.Modules} (h : IsPicZero G L) :
    IsPicZero F (pb a L) := by
  refine ⟨line a h.1, ⟨(Scheme.Modules.pullbackComp F.zero a).app L ≪≫
    (Scheme.Modules.pullbackCongr hz).app L ≪≫
    ((Scheme.Modules.pullbackComp g G.zero).app L).symm ≪≫ (triv g h.2.1).some⟩, ?_⟩
  intro k _ _ t
  obtain ⟨C,c,hc,hq,hi,x,y,hx,hy,M,hl,he,ht⟩ := h.2.2 k (t ≫ g)
  refine ⟨C,c,hc,hq,hi,x,y,hx,hy,pb (liftAt g a ha (c ≫ t) _ (Category.assoc c t g)) M,line _ hl,?_,?_⟩
  · exact ⟨square _ _ _ _ (natural g a ha t (c ≫ t) _ (Category.assoc c t g) x (by simp [← Category.assoc, hx])) M ≪≫
      (Scheme.Modules.pullback (liftAt g a ha t (t ≫ g) rfl)).mapIso he.some ≪≫
      square _ _ _ _ (by simp [liftAt, pullback.map, pullback.lift_fst]) L⟩
  · exact ⟨square _ _ _ _ (natural g a ha t (c ≫ t) _ (Category.assoc c t g) y (by simp [← Category.assoc, hy])) M ≪≫
      (triv (liftAt g a ha t (t ≫ g) rfl) ht).some⟩

variable {S R : Scheme.{u}} (f : S ⟶ R) (A D : AbelianScheme R)

lemma zeroBase :
    (A.baseChange f).zero ≫ pullback.fst A.obj.hom f = f ≫ A.zero := by
  let e := Functor.LaxMonoidal.ε (Over.pullback f)
  have he : e.left ≫ pullback.snd (𝟙 R) f = 𝟙 S := Over.w e
  have hf : e.left ≫ pullback.fst (𝟙 R) f = f := by
    have h := congrArg (fun k => e.left ≫ k) (pullback.condition (f := 𝟙 R) (g := f))
    simpa [← Category.assoc, he] using h
  change (e ≫ (Over.pullback f).map (MonObj.one (X := A.obj))).left ≫ _ = _
  rw [Over.comp_left, Category.assoc]
  have h : ((Over.pullback f).map (MonObj.one (X := A.obj))).left ≫
      pullback.fst A.obj.hom f = pullback.fst (𝟙 R) f ≫ A.zero :=
    pullback.lift_fst _ _ _
  rw [h, ← Category.assoc, hf]

lemma zeroMap {B : AbelianScheme R} (m : A.group ⟶ B.group) :
    A.zero ≫ (underlying m).left = B.zero := by
  exact congrArg (fun k => Over.Hom.left k) (IsMonHom.one_hom m.hom.hom.hom)

lemma familyGood {B : AbelianScheme S} {t : T ⟶ S} {v : U ⟶ R}
    (m : B.obj.left ⟶ A.obj.left) (g : T ⟶ U)
    (hm : m ≫ A.obj.hom = B.obj.hom ≫ f) (hg : g ≫ v = t ≫ f)
    (hz : B.zero ≫ m = f ≫ A.zero) {L : (A.family v).total.Modules}
    (h : IsPicZero (A.family v) L) :
    IsPicZero (B.family t) (pb (familyMap (A := B) (B := A) f m g hm hg) L) := by
  apply good g _ _ _ h
  · simp [familyMap, AbelianScheme.family, pullback.map, pullback.lift_snd]
  · apply pullback.hom_ext <;>
      simp [familyMap, AbelianScheme.family, pullback.map, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, hz, Category.assoc]
    rw [← Category.assoc g, hg, Category.assoc]

def inner (t : T ⟶ S) : (A.family (t ≫ f)).total ⟶ (A.baseChange f).obj.left :=
  pullback.lift (f := A.obj.hom) (g := f) (pullback.fst A.obj.hom (t ≫ f))
    (pullback.snd _ _ ≫ t) (by rw [Category.assoc, pullback.condition])

def up (t : T ⟶ S) : (A.family (t ≫ f)).total ⟶ ((A.baseChange f).family t).total :=
  pullback.lift (inner f A t) (pullback.snd _ _) (pullback.lift_snd _ _ _)

def pr : (A.baseChange f).obj.left ⟶ A.obj.left := pullback.fst A.obj.hom f

lemma prCond : pr f A ≫ A.obj.hom = (A.baseChange f).obj.hom ≫ f := pullback.condition

lemma zeroPr : (A.baseChange f).zero ≫ pr f A = f ≫ A.zero := zeroBase f A

lemma prExt {x y : T ⟶ (A.baseChange f).obj.left} (h : x ≫ pr f A = y ≫ pr f A)
    (k : x ≫ (A.baseChange f).obj.hom = y ≫ (A.baseChange f).obj.hom) : x = y :=
  pullback.hom_ext h k

lemma upF (t : T ⟶ S) : up f A t ≫ pullback.fst (A.baseChange f).obj.hom t =
    inner f A t := pullback.lift_fst _ _ _

lemma upS (t : T ⟶ S) : up f A t ≫ pullback.snd (A.baseChange f).obj.hom t =
    pullback.snd A.obj.hom (t ≫ f) := pullback.lift_snd _ _ _

lemma innerF (t : T ⟶ S) : inner f A t ≫ pr f A =
    pullback.fst A.obj.hom (t ≫ f) := pullback.lift_fst _ _ _

lemma innerS (t : T ⟶ S) : inner f A t ≫ (A.baseChange f).obj.hom =
    pullback.snd A.obj.hom (t ≫ f) ≫ t := pullback.lift_snd _ _ _

def down (t : T ⟶ S) : ((A.baseChange f).family t).total ⟶ (A.family (t ≫ f)).total :=
  familyMap f (pr f A) (𝟙 T) (prCond f A) (by simp)

lemma upGood (t : T ⟶ S) (L : ((A.baseChange f).family t).total.Modules)
    (h : IsPicZero ((A.baseChange f).family t) L) :
    IsPicZero (A.family (t ≫ f)) (pb (up f A t) L) := by
  apply good (𝟙 T) _ _ _ h
  · simp [upS, AbelianScheme.family]
  · simp only [Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, upF, pullback.lift_fst]
      apply prExt f A <;>
        simp [innerF, innerS, pullback.lift_fst, pullback.lift_snd_assoc, zeroPr, AbelianScheme.zero_comp]
    · simp [upS, pullback.lift_snd]

lemma downUp (t : T ⟶ S) : down f A t ≫ up f A t = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, upF, Category.id_comp]
    apply prExt f A <;>
      simp [down, familyMap, innerF, innerS, pullback.map, pullback.lift_fst, pullback.lift_snd_assoc, pullback.condition]
  · simp [down, familyMap, upS, pullback.map, pullback.lift_snd]

lemma upDown (t : T ⟶ S) : up f A t ≫ down f A t = 𝟙 _ := by
  apply pullback.hom_ext <;>
    simp [down, familyMap, upS, pullback.map, pullback.lift_fst, pullback.lift_snd]
  rw [← Category.assoc, upF, innerF]

def project {t : T ⟶ S} (d : Over.mk t ⟶ (D.baseChange f).obj) :
    Over.mk (t ≫ f) ⟶ D.obj :=
  Over.homMk (d.left ≫ pr f D) (by
    have h : d.left ≫ (D.baseChange f).obj.hom = t := Over.w d
    rw [Category.assoc, prCond, ← Category.assoc, h]
    rfl)

lemma points {t : T ⟶ S} (d : Over.mk t ⟶ (D.baseChange f).obj) :
    pointMap (A.baseChange f) d ≫ bothProjections f A D =
    down f A t ≫ pointMap A (project f D d) := by
  change pointMap (A.baseChange f) d ≫
    familyMap (A := A.baseChange f) (B := A) (v := D.obj.hom) (t := (D.baseChange f).obj.hom)
      f (pr f A) (pr f D) (prCond f A) (prCond f D) = _
  apply pullback.hom_ext <;>
    simp [pointMap, familyMap, down, project, pullback.map,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]

def roundTrip (a : X ⟶ Y) (b : Y ⟶ X) (h : a ≫ b = 𝟙 _) (L : X.Modules) :
    pb a (pb b L) ≅ L :=
  (Scheme.Modules.pullbackComp a b).app L ≪≫
    (Scheme.Modules.pullbackCongr h).app L ≪≫ (Scheme.Modules.pullbackId X).app L

lemma transfer (P : PicZeroPresentation A D) (t : T ⟶ S)
    (L : ((A.baseChange f).family t).total.Modules) (d : Over.mk t ⟶ (D.baseChange f).obj) :
    Nonempty (L ≅ pb (pointMap (A.baseChange f) d) (pb (bothProjections f A D) P.universal)) ↔
    Nonempty (pb (up f A t) L ≅ pb (pointMap A (project f D d)) P.universal) := by
  let e := square _ _ _ _ (points f A D d) P.universal
  constructor
  · rintro ⟨i⟩
    exact ⟨(Scheme.Modules.pullback (up f A t)).mapIso (i ≪≫ e) ≪≫
      roundTrip _ _ (upDown f A t) _⟩
  · rintro ⟨i⟩
    exact ⟨(roundTrip _ _ (downUp f A t) L).symm ≪≫
      (Scheme.Modules.pullback (down f A t)).mapIso i ≪≫ e.symm⟩

def changed (P : PicZeroPresentation A D) :
    PicZeroPresentation (A.baseChange f) (D.baseChange f) where
  universal := pb (bothProjections f A D) P.universal
  good := familyGood f A (B := A.baseChange f) (t := (D.baseChange f).obj.hom)
    (pr f A) (pr f D) (prCond f A) (prCond f D) (zeroPr f A) P.good
  classifies := by
    intro T t L h
    obtain ⟨d,hd,hu⟩ := P.classifies _ _ (upGood f A t L h)
    have w : d.left ≫ D.obj.hom = t ≫ f := Over.w d
    let l : Over.mk t ⟶ (D.baseChange f).obj :=
      Over.homMk (pullback.lift d.left t w) (pullback.lift_snd _ _ _)
    have hl : project f D l = d := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst _ _ _
    refine ⟨l, (transfer f A D P t L l).mpr (by rw [hl]; exact hd), ?_⟩
    intro y hy
    have e := (hu _ ((transfer f A D P t L y).mp hy)).trans hl.symm
    apply Over.OverMorphism.ext
    apply prExt f D
    · exact congrArg (fun k => Over.Hom.left k) e
    · exact (Over.w y).trans (Over.w l).symm

variable {B E : AbelianScheme R}

lemma classify (P : PicZeroPresentation A D) (V : Over R)
    (L : (A.family V.hom).total.Modules) (h : IsPicZero (A.family V.hom) L) :
    ∃! d : V ⟶ D.obj, Nonempty (L ≅ pb (pointMap A (Over.homMk d.left (Over.w d))) P.universal) := by
  obtain ⟨d,hd,hu⟩ := P.classifies _ _ h
  refine ⟨Over.homMk d.left (Over.w d), hd, ?_⟩
  intro y hy
  apply Over.OverMorphism.ext
  exact congrArg (fun k => Over.Hom.left k) (hu (Over.homMk y.left (Over.w y)) hy)

lemma result (P : PicZeroPresentation A D) (Q : PicZeroPresentation B E)
    (m : A.group ⟶ B.group) (l : B.obj ⟶ E.obj) :
    ∃! d : E.obj ⟶ D.obj, IsTranspose P Q (underlying m) d ∧
      ∀ p : A.obj ⟶ D.obj, RepresentsPolarizationPullback P Q (underlying m) l p ↔
        p = underlying m ≫ l ≫ d := by
  let a := underlying m
  let g := a ≫ l
  have H (V : Over R) (k : V ⟶ E.obj) :
      IsPicZero (A.family V.hom) (pb (pairMap (A := A) (B := B) a k) Q.universal) :=
    familyGood (𝟙 R) B (B := A) (t := V.hom) a.left k.left
      (by simp) (by simp) (by rw [Category.id_comp]; exact zeroMap A m) Q.good
  obtain ⟨d,hd,hu⟩ := classify A D P _ _ (H E.obj (𝟙 _))
  refine ⟨d, ⟨hd, ?_⟩, fun y hy => hu y hy.1⟩
  intro p
  let b := pointMap A (Over.homMk g.left (Over.w g))
  have h₁ : b ≫ pairMap (A := A) (B := B) a (𝟙 E.obj) =
      pairMap (A := A) (B := B) a g := by
    apply pullback.hom_ext <;>
      simp [b, pointMap, pairMap, familyMap, pullback.map, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have h₂ : b ≫ pointMap A (Over.homMk d.left (Over.w d)) =
      pointMap A (Over.homMk (a ≫ l ≫ d).left (Over.w (a ≫ l ≫ d))) := by
    apply pullback.hom_ext <;>
      simp [b, g, pointMap, familyMap, pullback.map, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have hr : RepresentsPolarizationPullback P Q a l (a ≫ l ≫ d) := by
    exact ⟨((Scheme.Modules.pullbackCongr h₁).app Q.universal).symm ≪≫
      ((Scheme.Modules.pullbackComp b _).app Q.universal).symm ≪≫
      (Scheme.Modules.pullback b).mapIso hd.some ≪≫
      (Scheme.Modules.pullbackComp b _).app P.universal ≪≫
      (Scheme.Modules.pullbackCongr h₂).app P.universal⟩
  constructor
  · intro hp
    exact (classify A D P _ _ (H A.obj g)).unique hp hr
  · rintro rfl
    exact hr

end
end PicTransport

open PicTransport

theorem OMA.solution : type_of% @OMA.S_mo_404481.main := by
  intro S R f A D B E P Q pol m
  let a := underlying m
  have h : (a.left ≫ pr f B) ≫ B.obj.hom = A.obj.hom ≫ f := by
    rw [Category.assoc, prCond, ← Category.assoc, Over.w]
  refine ⟨?_, ⟨a, rfl, ?_⟩, changed f B E Q, ⟨Iso.refl _⟩,
    result A D P (changed f B E Q) m ((Over.pullback f).map (underlying pol.hom))⟩
  · intro g
    constructor
    · intro hg
      have e := congrArg (fun k => A.zero ≫ k) (hg.symm.trans h)
      simpa only [← Category.assoc, A.zero_comp, Category.id_comp] using e
    · rintro rfl
      exact h
  · intro y hy
    apply Over.OverMorphism.ext
    exact prExt f B hy ((Over.w y).trans (Over.w a).symm)
