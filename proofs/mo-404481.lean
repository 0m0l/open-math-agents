import OMAStatements.S_mo_404481

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open OMA.S_mo_404481

namespace OMA.P_mo_404481

universe u

noncomputable section


def pbIso {X Y : Scheme.{u}} (g : X ⟶ Y) {L M : Y.Modules} (e : L ≅ M) :
    pb g L ≅ pb g M :=
  (Scheme.Modules.pullback g).mapIso e

def pbComp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (L : Z.Modules) :
    pb g (pb h L) ≅ pb (g ≫ h) L :=
  (Scheme.Modules.pullbackComp g h).app L

def pbEq {X Y : Scheme.{u}} {g h : X ⟶ Y} (w : g = h) (L : Y.Modules) :
    pb g L ≅ pb h L :=
  (Scheme.Modules.pullbackCongr w).app L

def pbSquare {X Y Z W : Scheme.{u}} {g : X ⟶ Y} {h : Y ⟶ W}
    {i : X ⟶ Z} {j : Z ⟶ W} (w : g ≫ h = i ≫ j) (L : W.Modules) :
    pb g (pb h L) ≅ pb i (pb j L) :=
  pbComp g h L ≪≫ pbEq w L ≪≫ (pbComp i j L).symm

def pbCancel {X Y : Scheme.{u}} (e : X ≅ Y) (L : X.Modules) :
    pb e.hom (pb e.inv L) ≅ L :=
  pbComp e.hom e.inv L ≪≫ pbEq e.hom_inv_id L ≪≫ (Scheme.Modules.pullbackId X).app L

def unitPull {X Y : Scheme.{u}} (g : X ⟶ Y) :
    pb g (SheafOfModules.unit Y.ringCatSheaf) ≅ SheafOfModules.unit X.ringCatSheaf := by
  let F := Opens.map g.base
  letI : PreservesLimit (Functor.empty.{0} (Opens (Y : TopCat))) F :=
    preservesTerminal_of_iso F
      (F.mapIso (terminalIsoIsTerminal isTerminalTop) ≪≫
        (terminalIsoIsTerminal (C := Opens (X : TopCat)) isTerminalTop).symm)
  letI : (Opens.map g.base).Final := by
    change F.Final
    infer_instance
  letI : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward g).IsRightAdjoint
  let q := SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom
  have hq : IsIso q :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (F := Opens.map g.base)
      g.toRingCatSheafHom
  exact @asIso (SheafOfModules.{u} X.ringCatSheaf) _ _ _ q hq

lemma trivial_pull {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules}
    (h : Trivial L) : Trivial (pb g L) := by
  obtain ⟨e⟩ := h
  exact ⟨pbIso g e ≪≫ unitPull g⟩

lemma line_pull {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules}
    (h : IsLineBundle L) : IsLineBundle (pb g L) := by
  intro x
  obtain ⟨U, hx, ht⟩ := h (g x)
  obtain ⟨e⟩ := trivial_pull (g ∣_ U) ht
  exact ⟨g ⁻¹ᵁ U, hx, ⟨pbSquare (morphismRestrict_ι g U).symm L ≪≫ e⟩⟩

def onFiber {X Y T U V : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} (h : X ⟶ Y)
    (hp : h ≫ q = p ≫ g) (ht : b = a ≫ g) : pullback p a ⟶ pullback q b :=
  pullback.map p a q b h (𝟙 V) g hp.symm (by simpa using ht.symm)

@[simp]
lemma onFiber_fst {X Y T U V : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} (h : X ⟶ Y)
    (hp : h ≫ q = p ≫ g) (ht : b = a ≫ g) :
    onFiber h hp ht ≫ pullback.fst q b = pullback.fst p a ≫ h :=
  pullback.lift_fst _ _ _

@[simp]
lemma onFiber_fst_assoc {X Y T U V : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} (h : X ⟶ Y)
    (hp : h ≫ q = p ≫ g) (ht : b = a ≫ g) {Z : Scheme.{u}} (k : Y ⟶ Z) :
    onFiber h hp ht ≫ pullback.fst q b ≫ k = pullback.fst p a ≫ h ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (onFiber_fst h hp ht)

@[simp]
lemma onFiber_snd {X Y T U V : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} (h : X ⟶ Y)
    (hp : h ≫ q = p ≫ g) (ht : b = a ≫ g) :
    onFiber h hp ht ≫ pullback.snd q b = pullback.snd p a := by
  simp [onFiber, pullback.map, pullback.lift_snd]

@[simp]
lemma onFiber_snd_assoc {X Y T U V : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} (h : X ⟶ Y)
    (hp : h ≫ q = p ≫ g) (ht : b = a ≫ g) {Z : Scheme.{u}} (k : V ⟶ Z) :
    onFiber h hp ht ≫ pullback.snd q b ≫ k = pullback.snd p a ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (onFiber_snd h hp ht)

@[simp]
lemma along_fst {X T V W : Scheme.{u}} (p : X ⟶ T) {a : V ⟶ T} {b : W ⟶ T}
    (x : V ⟶ W) (hx : x ≫ b = a) :
    along p a b x hx ≫ pullback.fst p b = pullback.fst p a := by
  simp [along, pullback.map, pullback.lift_fst]

@[simp]
lemma along_fst_assoc {X T V W : Scheme.{u}} (p : X ⟶ T) {a : V ⟶ T} {b : W ⟶ T}
    (x : V ⟶ W) (hx : x ≫ b = a) {Z : Scheme.{u}} (k : X ⟶ Z) :
    along p a b x hx ≫ pullback.fst p b ≫ k = pullback.fst p a ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (along_fst p x hx)

@[simp]
lemma along_snd {X T V W : Scheme.{u}} (p : X ⟶ T) {a : V ⟶ T} {b : W ⟶ T}
    (x : V ⟶ W) (hx : x ≫ b = a) :
    along p a b x hx ≫ pullback.snd p b = pullback.snd p a ≫ x :=
  pullback.lift_snd _ _ _

@[simp]
lemma along_snd_assoc {X T V W : Scheme.{u}} (p : X ⟶ T) {a : V ⟶ T} {b : W ⟶ T}
    (x : V ⟶ W) (hx : x ≫ b = a) {Z : Scheme.{u}} (k : W ⟶ Z) :
    along p a b x hx ≫ pullback.snd p b ≫ k = pullback.snd p a ≫ x ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (along_snd p x hx)

lemma onFiber_along {X Y T U V W : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ U}
    {g : T ⟶ U} {a : V ⟶ T} {b : V ⟶ U} {c : W ⟶ T} {d : W ⟶ U}
    {h : X ⟶ Y} (hp : h ≫ q = p ≫ g) (ha : b = a ≫ g) (hc : d = c ≫ g)
    {x : V ⟶ W} (hx : x ≫ c = a) (hy : x ≫ d = b) :
    along p a c x hx ≫ onFiber h hp hc = onFiber h hp ha ≫ along q b d x hy := by
  apply pullback.hom_ext <;> simp

lemma picZero_pull {T U : Scheme.{u}} {F : PointedFamily T} {G : PointedFamily U}
    {g : T ⟶ U} (h : F.total ⟶ G.total)
    (hp : h ≫ G.proj = F.proj ≫ g) (hz : F.zero ≫ h = g ≫ G.zero)
    {L : G.total.Modules} (hL : IsPicZero G L) : IsPicZero F (pb h L) := by
  refine ⟨line_pull h hL.1, ?_, ?_⟩
  · obtain ⟨e⟩ := trivial_pull g hL.2.1
    exact ⟨pbSquare hz L ≪≫ e⟩
  · intro k _ _ t
    obtain ⟨C, c, hC, hQc, hI, x, y, hx, hy, M, hM, ⟨ex⟩, ⟨ey⟩⟩ := hL.2.2 k (t ≫ g)
    let hCmap := onFiber (a := c ≫ t) (b := c ≫ t ≫ g) h hp (Category.assoc _ _ _).symm
    let htmap := onFiber (a := t) (b := t ≫ g) h hp rfl
    have hx' : x ≫ c ≫ t = t := by rw [← Category.assoc, hx, Category.id_comp]
    have hy' : y ≫ c ≫ t = t := by rw [← Category.assoc, hy, Category.id_comp]
    have hx'' : x ≫ c ≫ t ≫ g = t ≫ g := by rw [← Category.assoc, hx, Category.id_comp]
    have hy'' : y ≫ c ≫ t ≫ g = t ≫ g := by rw [← Category.assoc, hy, Category.id_comp]
    refine ⟨C, c, hC, hQc, hI, x, y, hx, hy, pb hCmap M, line_pull hCmap hM, ?_, ?_⟩
    · exact ⟨pbSquare (onFiber_along hp rfl (Category.assoc _ _ _).symm hx' hx'') M ≪≫
        pbIso htmap ex ≪≫ pbSquare (onFiber_fst h hp rfl) L⟩
    · exact ⟨pbSquare (onFiber_along hp rfl (Category.assoc _ _ _).symm hy' hy'') M ≪≫
        pbIso htmap ey ≪≫ unitPull htmap⟩

@[simp]
lemma familyMap_fst {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} {f : S ⟶ R} {m : A.obj.left ⟶ B.obj.left}
    {g : T ⟶ U} (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f) :
    familyMap (A := A) (B := B) f m g hm hg ≫ pullback.fst B.obj.hom v =
      pullback.fst A.obj.hom t ≫ m :=
  pullback.lift_fst _ _ _

@[simp]
lemma familyMap_fst_assoc {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} {f : S ⟶ R} {m : A.obj.left ⟶ B.obj.left}
    {g : T ⟶ U} (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f) {Z : Scheme.{u}} (k : B.obj.left ⟶ Z) :
    familyMap (A := A) (B := B) f m g hm hg ≫ pullback.fst B.obj.hom v ≫ k = pullback.fst A.obj.hom t ≫ m ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (familyMap_fst hm hg)

@[simp]
lemma familyMap_snd {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} {f : S ⟶ R} {m : A.obj.left ⟶ B.obj.left}
    {g : T ⟶ U} (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f) :
    familyMap (A := A) (B := B) f m g hm hg ≫ pullback.snd B.obj.hom v =
      pullback.snd A.obj.hom t ≫ g :=
  pullback.lift_snd _ _ _

@[simp]
lemma familyMap_snd_assoc {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} {f : S ⟶ R} {m : A.obj.left ⟶ B.obj.left}
    {g : T ⟶ U} (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f) {Z : Scheme.{u}} (k : U ⟶ Z) :
    familyMap (A := A) (B := B) f m g hm hg ≫ pullback.snd B.obj.hom v ≫ k = pullback.snd A.obj.hom t ≫ g ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (familyMap_snd hm hg)

lemma familyMap_zero {S R T U : Scheme.{u}} {A : AbelianScheme S} {B : AbelianScheme R}
    {t : T ⟶ S} {v : U ⟶ R} {f : S ⟶ R} {m : A.obj.left ⟶ B.obj.left}
    {g : T ⟶ U} (hm : m ≫ B.obj.hom = A.obj.hom ≫ f) (hg : g ≫ v = t ≫ f)
    (hz : A.zero ≫ m = f ≫ B.zero) :
    (A.family t).zero ≫ familyMap (A := A) (B := B) f m g hm hg =
      g ≫ (B.family v).zero := by
  apply pullback.hom_ext
  · simp only [Category.assoc, familyMap_fst, pullback.lift_fst_assoc, pullback.lift_fst, hz]
    rw [← Category.assoc g v, hg, Category.assoc]
  · simp [Category.assoc, pullback.lift_snd_assoc, pullback.lift_snd]

lemma baseChange_zero_fst {S R : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) :
    (A.baseChange f).zero ≫ pullback.fst A.obj.hom f = f ≫ A.zero := by
  change ((Functor.LaxMonoidal.ε (Over.pullback f) ≫
    (Over.pullback f).map (η[A.obj] : 𝟙_ (Over R) ⟶ A.obj)).left) ≫
      pullback.fst A.obj.hom f = f ≫ A.zero
  rw [Over.comp_left, Category.assoc, Over.ε_pullback_left]
  have he : ((Over.pullback f).map (η[A.obj] : 𝟙_ (Over R) ⟶ A.obj)).left ≫
      pullback.fst A.obj.hom f = pullback.fst (𝟙 R) f ≫ A.zero :=
    pullback.lift_fst _ _ _
  rw [he, ← Category.assoc]
  have h : pullback.fst (𝟙 R) f = pullback.snd (𝟙 R) f ≫ f := by
    simpa using (pullback.condition (f := 𝟙 R) (g := f))
  simp [h, AbelianScheme.zero]

def familyBC {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) :
    ((A.baseChange f).family t).total ≅ (A.family (t ≫ f)).total :=
  pullbackLeftPullbackSndIso A.obj.hom f t

@[simp]
lemma familyBC_fst {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) :
    (familyBC f A t).hom ≫ pullback.fst A.obj.hom (t ≫ f) =
      pullback.fst (A.baseChange f).obj.hom t ≫ pullback.fst A.obj.hom f :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _

@[simp]
lemma familyBC_fst_assoc {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) {Z : Scheme.{u}} (k : A.obj.left ⟶ Z) :
    (familyBC f A t).hom ≫ pullback.fst A.obj.hom (t ≫ f) ≫ k = pullback.fst (A.baseChange f).obj.hom t ≫ pullback.fst A.obj.hom f ≫ k := by
  exact pullbackLeftPullbackSndIso_hom_fst_assoc _ _ _ _

@[simp]
lemma familyBC_snd {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) :
    (familyBC f A t).hom ≫ pullback.snd A.obj.hom (t ≫ f) =
      pullback.snd (A.baseChange f).obj.hom t :=
  pullbackLeftPullbackSndIso_hom_snd _ _ _

@[simp]
lemma familyBC_snd_assoc {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) {Z : Scheme.{u}} (k : T ⟶ Z) :
    (familyBC f A t).hom ≫ pullback.snd A.obj.hom (t ≫ f) ≫ k = pullback.snd (A.baseChange f).obj.hom t ≫ k := by
  simpa only [Category.assoc] using congrArg (fun j => j ≫ k) (familyBC_snd f A t)

lemma familyBC_zero {S R T : Scheme.{u}} (f : S ⟶ R) (A : AbelianScheme R) (t : T ⟶ S) :
    ((A.baseChange f).family t).zero ≫ (familyBC f A t).hom =
      (A.family (t ≫ f)).zero := by
  apply pullback.hom_ext
  · rw [Category.assoc, familyBC_fst]
    dsimp only [AbelianScheme.family]
    erw [pullback.lift_fst_assoc, pullback.lift_fst]
    exact (Category.assoc _ _ _).trans
      (congrArg (fun h => t ≫ h) (baseChange_zero_fst f A))
  · rw [Category.assoc, familyBC_snd]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

def pointBC {S R T : Scheme.{u}} (f : S ⟶ R) (D : AbelianScheme R) (t : T ⟶ S) :
    (Over.mk t ⟶ (D.baseChange f).obj) ≃ (Over.mk (t ≫ f) ⟶ D.obj) :=
  ((Over.mapPullbackAdj f).homEquiv (Over.mk t) D.obj).symm

@[simp]
lemma pointBC_left {S R T : Scheme.{u}} (f : S ⟶ R) (D : AbelianScheme R) (t : T ⟶ S)
    (d : Over.mk t ⟶ (D.baseChange f).obj) :
    (pointBC f D t d).left = d.left ≫ pullback.fst D.obj.hom f :=
  rfl

lemma baseChange_natural {S R T : Scheme.{u}} (f : S ⟶ R) (A D : AbelianScheme R)
    (t : T ⟶ S) (d : Over.mk t ⟶ (D.baseChange f).obj) :
    pointMap (A.baseChange f) d ≫ bothProjections f A D =
      (familyBC f A t).hom ≫ pointMap A (pointBC f D t d) := by
  apply pullback.hom_ext
  · simp only [pointMap, bothProjections, familyMap, pullback.map, Category.assoc,
      pullback.lift_fst, Category.comp_id, familyBC_fst]
    erw [pullback.lift_fst_assoc]
  · simp only [pointMap, bothProjections, familyMap, pullback.map, Category.assoc,
      pullback.lift_snd, pointBC_left, familyBC_snd_assoc]
    erw [pullback.lift_snd_assoc]
    exact Category.assoc _ _ _

def baseChangePresentation {S R : Scheme.{u}} (f : S ⟶ R) {A D : AbelianScheme R}
    (P : PicZeroPresentation A D) : PicZeroPresentation (A.baseChange f) (D.baseChange f) where
  universal := pb (bothProjections f A D) P.universal
  good := by
    apply picZero_pull (g := pullback.fst D.obj.hom f)
    · exact familyMap_snd _ _
    · exact familyMap_zero _ _ (baseChange_zero_fst f A)
    · exact P.good
  classifies := by
    intro T t L hL
    let e := familyBC f A t
    let N := pb e.inv L
    have hN : IsPicZero (A.family (t ≫ f)) N := by
      apply picZero_pull (g := 𝟙 T) e.inv
      · simp only [Category.comp_id]
        apply (Iso.inv_comp_eq e).mpr
        exact (familyBC_snd f A t).symm
      · simp only [Category.id_comp]
        apply (Iso.comp_inv_eq e).mpr
        exact (familyBC_zero f A t).symm
      · exact hL
    have transfer (d : Over.mk t ⟶ (D.baseChange f).obj) :
        Nonempty (L ≅ pb (pointMap (A.baseChange f) d)
          (pb (bothProjections f A D) P.universal)) ↔
        Nonempty (N ≅ pb (pointMap A (pointBC f D t d)) P.universal) := by
      let i := pbSquare (baseChange_natural f A D t d) P.universal
      constructor
      · rintro ⟨h⟩
        exact ⟨pbIso e.inv (h ≪≫ i) ≪≫ pbCancel e.symm _⟩
      · rintro ⟨h⟩
        exact ⟨(pbCancel e L).symm ≪≫ pbIso e.hom h ≪≫ i.symm⟩
    obtain ⟨d, hd, hu⟩ := P.classifies (t ≫ f) N hN
    refine ⟨(pointBC f D t).symm d, (transfer _).mpr (by simpa using hd), ?_⟩
    intro d' hd'
    apply (pointBC f D t).injective
    exact (hu _ ((transfer _).mp hd')).trans (Equiv.apply_symm_apply _ _).symm

lemma one_preserved {S : Scheme.{u}} {A B : AbelianScheme S} (m : A.group ⟶ B.group) :
    A.zero ≫ (underlying (A := A) (B := B) m).left = B.zero := by
  have e := IsMonHom.one_hom m.hom.hom.hom
  exact congrArg (fun h : 𝟙_ (Over S) ⟶ B.obj => h.left) e

lemma pairMap_picZero {S : Scheme.{u}} {A B : AbelianScheme S} {T U : Over S}
    (m : A.group ⟶ B.group) (g : T ⟶ U)
    {L : (B.family U.hom).total.Modules} (hL : IsPicZero (B.family U.hom) L) :
    IsPicZero (A.family T.hom)
      (pb (pairMap (A := A) (B := B) (underlying m) g) L) := by
  apply picZero_pull (g := g.left)
  · exact familyMap_snd _ _
  · apply familyMap_zero
    simpa using one_preserved m
  · exact hL

lemma pairMap_factor {S : Scheme.{u}} {A B : AbelianScheme S} {U : Over S}
    (m : A.obj ⟶ B.obj) (v : A.obj ⟶ U) :
    pairMap (A := A) (B := B) m v =
      pointMap A (Over.homMk v.left (Over.w v)) ≫
        pairMap (A := A) (B := B) m (𝟙 U) := by
  apply pullback.hom_ext <;> simp [pairMap, pointMap, familyMap, pullback.map, Category.assoc,
    pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]

lemma pointMap_factor {S : Scheme.{u}} (A : AbelianScheme S) {U V W : Over S}
    (v : U ⟶ V) (d : V ⟶ W) :
    pointMap A (Over.homMk v.left (Over.w v)) ≫
      pointMap A (Over.homMk d.left (Over.w d)) =
        pointMap A (Over.homMk (v ≫ d).left (Over.w (v ≫ d))) := by
  apply pullback.hom_ext <;> simp [pointMap, familyMap, pullback.map, Category.assoc,
    pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc]

lemma pullback_formula {S : Scheme.{u}} {A B D E : AbelianScheme S}
    (P : PicZeroPresentation A D) (Q : PicZeroPresentation B E)
    (m : A.group ⟶ B.group) (polarization : B.obj ⟶ E.obj) (d : E.obj ⟶ D.obj)
    (hd : IsTranspose P Q (underlying m) d) (p : A.obj ⟶ D.obj) :
    RepresentsPolarizationPullback P Q (underlying m) polarization p ↔
      p = underlying m ≫ polarization ≫ d := by
  let n := underlying (A := A) (B := B) m
  let v := n ≫ polarization
  let J := pointMap A (Over.homMk v.left (Over.w v))
  let L := pb (pairMap (A := A) (B := B) n v) Q.universal
  obtain ⟨e⟩ := hd
  have he : Nonempty (L ≅
      pb (pointMap A (Over.homMk (v ≫ d).left (Over.w (v ≫ d)))) P.universal) := by
    exact ⟨pbEq (pairMap_factor n v) Q.universal ≪≫
      (pbComp J (pairMap (A := A) (B := B) n (𝟙 E.obj)) Q.universal).symm ≪≫
      pbIso J e ≪≫ pbComp J (pointMap A (Over.homMk d.left (Over.w d))) P.universal ≪≫
      pbEq (pointMap_factor A v d) P.universal⟩
  obtain ⟨r, _, hu⟩ := P.classifies A.obj.hom L (pairMap_picZero m v Q.good)
  change Nonempty (L ≅ pb (pointMap A (Over.homMk p.left (Over.w p))) P.universal)
    ↔ p = n ≫ polarization ≫ d
  rw [← Category.assoc]
  constructor
  · intro hp
    exact (hu p hp).trans (hu (v ≫ d) he).symm
  · rintro rfl
    exact he

end

end OMA.P_mo_404481

open OMA.P_mo_404481 in
theorem OMA.solution : type_of% @OMA.S_mo_404481.main := by
  intro S₁ S₂ f A₁ D₁ A₂ D₂ P₁ P₂ pol₂ m
  let n := underlying (A := A₁) (B := A₂.baseChange f) m
  have hbase :
      (n.left ≫ pullback.fst A₂.obj.hom f) ≫ A₂.obj.hom = A₁.obj.hom ≫ f := by
    calc
      _ = n.left ≫ (pullback.fst A₂.obj.hom f ≫ A₂.obj.hom) := Category.assoc _ _ _
      _ = n.left ≫ (pullback.snd A₂.obj.hom f ≫ f) :=
        congrArg (fun h => n.left ≫ h) pullback.condition
      _ = (n.left ≫ pullback.snd A₂.obj.hom f) ≫ f := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun h => h ≫ f) (Over.w n)
  refine ⟨?_, ?_, ?_⟩
  · intro g
    constructor
    · intro h
      have h' := h.symm.trans hbase
      have hg := congrArg (fun h => A₁.zero ≫ h) h'
      simpa only [← Category.assoc, A₁.zero_comp, Category.id_comp] using hg
    · rintro rfl
      exact hbase
  · refine ⟨n, rfl, ?_⟩
    intro n' hn'
    apply Over.OverMorphism.ext
    exact pullback.hom_ext hn' ((Over.w n').trans (Over.w n).symm)
  let Q := baseChangePresentation f P₂
  have hgood := pairMap_picZero m (𝟙 (D₂.baseChange f).obj) Q.good
  obtain ⟨d, hd, hu⟩ := P₁.classifies _ _ hgood
  exact ⟨Q, ⟨Iso.refl _⟩, d, ⟨hd, pullback_formula P₁ Q m _ d hd⟩,
    fun d' hd' => hu d' hd'.1⟩
