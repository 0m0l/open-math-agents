import OMAStatements.S_mo_145545

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite MonoidalCategory CartesianMonoidalCategory
open OMA.S_mo_145545

namespace OMA.GraphWitness

universe a b c d

-- The two categories are finite directed multigraphs and their full subcategory
-- of graphs with at most one edge for each ordered pair of vertices.
abbrev I := WalkingParallelPair
abbrev A := Iᵒᵖ ⥤ Type
abbrev K := Iᵒᵖ ⥤ FintypeCat.Skeleton
abbrev Lift (Z : Type) := ULiftHom.{b} (ULift.{a,0} Z)
noncomputable def warp : K ⥤ A := (Functor.whiskeringRight _ _ _).obj (FintypeCat.Skeleton.equivalence.functor ⋙ FintypeCat.incl)
instance : warp.Full := by unfold warp; infer_instance
instance : warp.Faithful := by unfold warp; infer_instance
abbrev V : Iᵒᵖ := op WalkingParallelPair.zero
abbrev E : Iᵒᵖ := op WalkingParallelPair.one
abbrev src : E ⟶ V := Quiver.Hom.op WalkingParallelPairHom.left
abbrev dst : E ⟶ V := Quiver.Hom.op WalkingParallelPairHom.right

def Simple (G : A) : Prop := Function.Injective (fun e : G.obj E => (G.map src e, G.map dst e))
abbrev Triv : ObjectProperty A := fun _ => True
abbrev Cat (P : ObjectProperty A) := Lift.{a,b} (ObjectProperty.FullSubcategory (P ∘ warp.obj))
noncomputable def embed (P : ObjectProperty A) : Cat.{a,b} P ⥤ A :=
  (ULiftHomULiftCategory.equiv _).inverse ⋙ (ObjectProperty.ι (P ∘ warp.obj)) ⋙ warp
instance (P : ObjectProperty A) : (embed.{a,b} P).Full := by unfold embed; infer_instance
instance (P : ObjectProperty A) : (embed.{a,b} P).Faithful := by unfold embed; infer_instance

lemma embedFinite (P : ObjectProperty A) (X : Cat.{a,b} P) (j : Iᵒᵖ) : Finite (((embed P).obj X).obj j) := by
  exact (FintypeCat.Skeleton.equivalence.functor.obj _).property

lemma embedProp (P : ObjectProperty A) (X : Cat.{a,b} P) : P ((embed P).obj X) := by
  exact (ULiftHom.objDown X).down.property

lemma warpEss {G : A} (h : ∀ j, Finite (G.obj j)) : warp.essImage G := by
  let F : Iᵒᵖ ⥤ FintypeCat := ObjectProperty.lift (Finite : ObjectProperty (Type 0)) G h
  let e := FintypeCat.Skeleton.equivalence
  refine ⟨F ⋙ e.inverse, ⟨?_⟩⟩
  change ((F ⋙ e.inverse) ⋙ e.functor) ⋙ FintypeCat.incl ≅ G
  exact isoWhiskerRight ((Functor.associator _ _ _) ≪≫ isoWhiskerLeft F e.counitIso ≪≫ F.rightUnitor) FintypeCat.incl

lemma embedEss (P : ObjectProperty A) (hp : ∀ {G H}, (G ≅ H) → P H → P G) {G : A} (h : ∀ j, Finite (G.obj j)) (p : P G) : (embed.{a,b} P).essImage G := by
  obtain ⟨H, ⟨e⟩⟩ := warpEss h
  exact ⟨ULiftHom.objUp ⟨⟨H, hp e p⟩⟩, ⟨e⟩⟩

lemma simpleOfMono {X Y : A} (m : X ⟶ Y) [Mono m] (h : Simple Y) : Simple X := by
  intro x y hxy
  apply (mono_iff_injective (m.app E)).mp inferInstance
  apply h
  apply Prod.ext <;> dsimp only
  · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact congrArg (m.app V) (congrArg Prod.fst hxy)
  · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact congrArg (m.app V) (congrArg Prod.snd hxy)

lemma cEss {X : A} (hf : ∀ j, Finite (X.obj j)) (hs : Simple X) : (embed.{a,b} Simple).essImage X :=
  embedEss Simple (fun e h => simpleOfMono e.hom h) hf hs

lemma dEss {X : A} (hf : ∀ j, Finite (X.obj j)) : (embed.{a,b} Triv).essImage X :=
  embedEss Triv (fun _ _ => trivial) hf trivial

lemma finLim {J : Type} [SmallCategory J] [FinCategory J] {F : J ⥤ A} {c : Cone F} (hc : IsLimit c)
    (h : ∀ j k, Finite ((F.obj j).obj k)) (k : Iᵒᵖ) : Finite (c.pt.obj k) := by
  let ev := (evaluation Iᵒᵖ (Type 0)).obj k
  have (j : J) : Finite ((F ⋙ ev).obj j) := h j k
  let e := (isLimitOfPreserves ev hc).conePointUniqueUpToIso (limit.isLimit (F ⋙ ev))
  have : Finite (limit.cone (F ⋙ ev)).pt := @Finite.of_fintype _ (Limits.FintypeCat.finiteLimitOfFiniteDiagram (F ⋙ ev))
  exact Finite.of_injective e.hom (mono_iff_injective e.hom |>.mp inferInstance)

lemma simpleLim {J : Type} [SmallCategory J] {F : J ⥤ A} {c : Cone F} (hc : IsLimit c)
    (h : ∀ j, Simple (F.obj j)) : Simple c.pt := by
  intro x y hxy
  let ev := (evaluation Iᵒᵖ (Type 0)).obj E
  have eq : TypeCat.ofHom (fun _ : Unit => x) = TypeCat.ofHom (fun _ : Unit => y) := by
    apply (isLimitOfPreserves ev hc).hom_ext
    intro j
    apply ConcreteCategory.hom_ext
    intro u
    change (c.π.app j).app E x = (c.π.app j).app E y
    apply h j
    apply Prod.ext <;> dsimp only
    · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      exact congrArg ((c.π.app j).app V) (congrArg Prod.fst hxy)
    · rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      exact congrArg ((c.π.app j).app V) (congrArg Prod.snd hxy)
  exact ConcreteCategory.congr_hom eq ()

lemma finLimitsFromImage {B : Type*} [Category B] (f : B ⥤ A) [f.Full] [f.Faithful]
    (h : ∀ (J : Type) [SmallCategory J] [FinCategory J] (F : J ⥤ B), f.essImage (limit (F ⋙ f))) :
    HasFiniteLimits B ∧ PreservesFiniteLimits f := by
  have (J : Type) [SmallCategory J] [FinCategory J] : CreatesLimitsOfShape J f := by
    constructor
    intro F
    exact createsLimitOfFullyFaithfulOfIso (h J F).choose (h J F).choose_spec.some
  exact ⟨⟨fun J _ _ => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape f⟩, ⟨fun J _ _ => inferInstance⟩⟩

lemma cLimits : HasFiniteLimits (Cat.{a,b} Simple) ∧ PreservesFiniteLimits (embed.{a,b} Simple) := by
  apply finLimitsFromImage
  intro J _ _ F
  exact cEss (finLim (limit.isLimit _) (fun j k => embedFinite Simple (F.obj j) k))
    (simpleLim (limit.isLimit _) (fun j => embedProp Simple (F.obj j)))

lemma dLimits : HasFiniteLimits (Cat.{a,b} Triv) ∧ PreservesFiniteLimits (embed.{a,b} Triv) := by
  apply finLimitsFromImage
  intro J _ _ F
  exact dEss (finLim (limit.isLimit _) (fun j k => embedFinite Triv (F.obj j) k))

lemma cSub {X : Cat.{a,b} Simple} {Y : A} (m : Y ⟶ (embed Simple).obj X) [Mono m] : (embed.{a,b} Simple).essImage Y := by
  exact cEss (fun j => have := embedFinite Simple X j; Finite.of_injective (m.app j) (injective_of_mono _)) (simpleOfMono m (embedProp Simple X))

noncomputable def inclusion : Cat.{a,b} Simple ⥤ Cat.{c,d} Triv :=
  Functor.essImage.liftFunctor (embed Simple) (embed Triv) (fun X => dEss (embedFinite Simple X))
noncomputable def inclusionIso : inclusion.{a,b,c,d} ⋙ embed Triv ≅ embed Simple :=
  Functor.essImage.liftFunctorCompIso (embed Simple) (embed Triv) (fun X => dEss (embedFinite Simple X))

lemma inclusionFF : inclusion.{a,b,c,d}.Full ∧ inclusion.{a,b,c,d}.Faithful := by
  have : (inclusion.{a,b,c,d} ⋙ embed Triv).Full := Functor.Full.of_iso inclusionIso.symm
  have : (inclusion.{a,b,c,d} ⋙ embed Triv).Faithful := Functor.Faithful.of_iso inclusionIso.symm
  exact ⟨Functor.Full.of_comp_faithful _ (embed Triv), Functor.Faithful.of_comp _ (embed Triv)⟩

lemma inclusionLimits : PreservesFiniteLimits inclusion.{a,b,c,d} := by
  have := cLimits.{a,b}.1
  have := cLimits.{a,b}.2
  have := dLimits.{c,d}.2
  have : PreservesFiniteLimits (inclusion.{a,b,c,d} ⋙ embed Triv) := preservesFiniteLimits_of_natIso inclusionIso.symm
  exact preservesFiniteLimits_of_reflects_of_preserves inclusion (embed Triv)

-- Factor through the pointwise image, which is still simple when the target is simple.
lemma reflectEff {B Z : Type*} [Category B] [Category Z] [HasPullbacks B]
    (i : B ⥤ Z) [i.Full] [i.Faithful] [PreservesLimitsOfShape WalkingCospan i]
    {X Y : B} (f : X ⟶ Y) (h : EffectiveEpi (i.map f)) : EffectiveEpi f := by
  let p := (IsPullback.of_hasPullback f f).map i
  refine ⟨⟨{ desc := fun e he => i.preimage (EffectiveEpi.desc (i.map f) (i.map e) (fun g₁ g₂ hg => ?_))
             fac := ?_
             uniq := ?_ }⟩⟩
  · let k := p.lift g₁ g₂ hg
    have hk := he (pullback.fst f f) (pullback.snd f f) pullback.condition
    have := congrArg (fun u => k ≫ i.map u) hk
    simpa [← Category.assoc, k] using this
  · intros
    apply i.map_injective
    simp [EffectiveEpi.fac]
  · intro W e he m hm
    apply i.map_injective
    simp only [Functor.map_preimage]
    apply EffectiveEpi.uniq
    simpa using congrArg i.map hm

lemma ambientEffective {X Y : A} (f : X ⟶ Y) (h : ∀ j, Function.Surjective (f.app j)) : EffectiveEpi f := by
  have (j : Iᵒᵖ) : Epi (f.app j) := (epi_iff_surjective _).mpr (h j)
  have : Epi f := NatTrans.epi_of_epi_app f
  exact (isRegularEpi_iff_effectiveEpi f).mp (IsRegularEpiCategory.regularEpiOfEpi f)

lemma monoFactor {B : Type*} [Category B] (i : B ⥤ A) [i.Full] [i.Faithful]
    (hi : ∀ {X : B} {Y : A} (m : Y ⟶ i.obj X), Mono m → i.essImage Y)
    {X Y : B} (f : X ⟶ Y) : ∃ (Z : B) (e : X ⟶ Z) (m : Z ⟶ Y), EffectiveEpi (i.map e) ∧ Mono (i.map m) ∧ e ≫ m = f := by
  let g := i.map f
  let S := Subfunctor.range g
  obtain ⟨Z, ⟨iso⟩⟩ := hi S.ι inferInstance
  refine ⟨Z, i.preimage (Subfunctor.toRange g ≫ iso.inv), i.preimage (iso.hom ≫ S.ι), ?_, ?_, ?_⟩
  · rw [i.map_preimage]
    apply ambientEffective
    intro j
    change Function.Surjective ((Subfunctor.toRange g).app j ≫ iso.inv.app j)
    exact (surjective_of_epi (iso.inv.app j)).comp (surjective_of_epi ((Subfunctor.toRange g).app j))
  · rw [i.map_preimage]
    infer_instance
  · apply i.map_injective
    simp [g, S]

lemma preserveEff {B : Type*} [Category B]
    (i : B ⥤ A) [i.Full] [i.Faithful]
    (hi : ∀ {X : B} {Y : A} (m : Y ⟶ i.obj X), Mono m → i.essImage Y)
    {X Y : B} (f : X ⟶ Y) (h : EffectiveEpi f) : EffectiveEpi (i.map f) := by
  obtain ⟨Z, e, m, he, hm, hfac⟩ := monoFactor i (fun m h => hi m h) f
  subst f
  have : Mono m := i.mono_of_mono_map hm
  have : StrongEpi (e ≫ m) := inferInstance
  have : StrongEpi m := strongEpi_of_strongEpi e m
  have : IsIso m := isIso_of_mono_of_strongEpi m
  rw [i.map_comp]
  infer_instance

lemma ambientStable {P X Y Z : A} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (p : IsPullback a b f g) (h : EffectiveEpi f) : EffectiveEpi b := by
  apply ambientEffective
  intro j y
  obtain ⟨x, hx⟩ := surjective_of_epi (f.app j) (g.app j y)
  obtain ⟨z, _, hz⟩ := (Types.isPullback_iff _ _ _ _).mp ((IsPullback.iff_app.mp p) j) |>.2.2 x y hx
  exact ⟨z, hz⟩

lemma regular : IsRegularCategoryHere (Cat.{a,b} Simple) := by
  have := cLimits.{a,b}.1
  have := cLimits.{a,b}.2
  unfold IsRegularCategoryHere
  refine ⟨inferInstance, ?_, ?_⟩
  · intro X Y f
    obtain ⟨Z, e, m, he, hm, hfac⟩ := monoFactor (embed Simple) (fun m h => cSub m) f
    exact ⟨Z, e, m, reflectEff (embed Simple) e he, (embed Simple).mono_of_mono_map hm, hfac⟩
  · intro P X Y Z p q f g hpb hf
    exact reflectEff (embed Simple) q (ambientStable (hpb.map (embed Simple)) (preserveEff (embed Simple) (fun m h => cSub m) f hf))

-- Restrict slice exponentiation from the ambient presheaf category.
lemma vertexExt {X Y : A} (hy : Simple Y) {f g : X ⟶ Y} (h : f.app V = g.app V) : f = g := by
  ext ⟨j⟩ x
  cases j
  · exact ConcreteCategory.congr_hom h x
  · change f.app E x = g.app E x
    apply hy
    apply Prod.ext <;> dsimp only <;> rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h]

noncomputable abbrev sliceClosed (X : A) : @MonoidalClosed (Over X) _ (Over.cartesianMonoidalCategory X).toMonoidalCategory := by
  letI := Over.cartesianMonoidalCategory X
  exact cartesianClosedOfEquiv (overEquivPresheafCostructuredArrow X).symm

noncomputable def atElt {X : A} {j : I} (x : X.obj (op j)) : Over X := Over.mk (yonedaEquiv.symm x)

noncomputable def ofElt {X : A} (R : Over X) {j : I} (x : X.obj (op j))
    (r : R.left.obj (op j)) (h : R.hom.app (op j) r = x) : atElt x ⟶ R :=
  Over.homMk (yonedaEquiv.symm r) (by
    change yonedaEquiv.symm r ≫ R.hom = yonedaEquiv.symm x
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply, h])

lemma ofElt_eval {X : A} (R : Over X) {j : I} (x : X.obj (op j)) (r : R.left.obj (op j)) (h) :
    (ofElt R x r h).left.app (op j) (𝟙 j) = r := by
  change yonedaEquiv (yonedaEquiv.symm r) = r
  exact Equiv.apply_symm_apply _ _

lemma simpleExp {X : A} (P Q : Over X) (hx : Simple X) (hy : Simple Q.left) :
    letI := Over.cartesianMonoidalCategory X
    letI := sliceClosed X
    Simple ((ihom P).obj Q).left := by
  let cart := Over.cartesianMonoidalCategory X
  let closed := sliceClosed X
  let R := (ihom P).obj Q
  change Simple R.left
  intro x y hxy
  have hs : R.left.map src x = R.left.map src y := congrArg Prod.fst hxy
  have ht : R.left.map dst x = R.left.map dst y := congrArg Prod.snd hxy
  have hbase : R.hom.app E x = R.hom.app E y := by
    apply hx
    apply Prod.ext <;> dsimp only <;> rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    · exact congrArg (R.hom.app V) hs
    · exact congrArg (R.hom.app V) ht
  let i := ofElt R (R.hom.app E y) x hbase
  let j := ofElt R (R.hom.app E y) y rfl
  have hv : i.left.app V = j.left.app V := by
    apply ConcreteCategory.hom_ext
    intro f
    change WalkingParallelPairHom .zero .one at f
    cases f
    · exact hs
    · exact ht
  have hv' : (P ◁ i).left.app V = (P ◁ j).left.app V := by
    have hpb := (IsPullback.of_hasPullback P.hom R.hom).map ((evaluation Iᵒᵖ (Type 0)).obj V)
    apply hpb.hom_ext
    · have hi := NatTrans.congr_app (Over.whiskerLeft_left_fst (R := P) i) V
      have hj := NatTrans.congr_app (Over.whiskerLeft_left_fst (R := P) j) V
      exact hi.trans hj.symm
    · have hi := NatTrans.congr_app (Over.whiskerLeft_left_snd (R := P) i) V
      have hj := NatTrans.congr_app (Over.whiskerLeft_left_snd (R := P) j) V
      exact hi.trans ((congrArg (fun f => (pullback.snd P.hom (atElt (R.hom.app E y)).hom).app V ≫ f) hv).trans hj.symm)
  have huv : MonoidalClosed.uncurry i = MonoidalClosed.uncurry j := by
    apply Over.OverMorphism.ext
    apply vertexExt hy
    simp only [MonoidalClosed.uncurry_eq, Over.comp_left, NatTrans.comp_app, hv']
  have hii : i = j := MonoidalClosed.uncurry_injective huv
  exact (ofElt_eval R _ x hbase).symm.trans ((congrArg (fun f => f.left.app E (𝟙 WalkingParallelPair.one)) hii).trans (ofElt_eval R _ y rfl))

lemma finOverHom {X : A} (P Q : Over X) (hp : ∀ j, Finite (P.left.obj j)) (hq : ∀ j, Finite (Q.left.obj j)) : Finite (P ⟶ Q) := by
  have (j : Iᵒᵖ) := hp j
  have (j : Iᵒᵖ) := hq j
  apply Finite.of_injective (fun f : P ⟶ Q => fun j : Iᵒᵖ => (f.left.app j : P.left.obj j → Q.left.obj j))
  intro f g h
  apply Over.OverMorphism.ext
  ext j x
  exact congrFun (congrFun h j) x

lemma finiteExp {X : A} (P Q : Over X) (hx : ∀ j, Finite (X.obj j))
    (hp : ∀ j, Finite (P.left.obj j)) (hq : ∀ j, Finite (Q.left.obj j)) (j : Iᵒᵖ) :
    letI := Over.cartesianMonoidalCategory X
    letI := sliceClosed X
    Finite (((ihom P).obj Q).left.obj j) := by
  let cart := Over.cartesianMonoidalCategory X
  let closed := sliceClosed X
  let R := (ihom P).obj Q
  change Finite (R.left.obj j)
  obtain ⟨j⟩ := j
  have : Finite (X.obj (op j)) := hx _
  have (x : X.obj (op j)) : Finite ((P ⊗ atElt x) ⟶ Q) := by
    refine finOverHom _ _ (fun k => ?_) hq
    have : Finite (P.left.obj k) := hp k
    have : Finite ((atElt x).left.obj k) := (inferInstance : Finite (k.unop ⟶ j))
    have pb := (IsPullback.of_hasPullback P.hom (atElt x).hom).map ((evaluation Iᵒᵖ (Type 0)).obj k)
    have hinj := (Types.isPullback_iff _ _ _ _).mp pb |>.2.1
    exact Finite.of_injective (fun p : (P ⊗ atElt x).left.obj k => ((pullback.fst P.hom (atElt x).hom).app k p, (pullback.snd P.hom (atElt x).hom).app k p))
      (fun _ _ h => hinj _ _ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  let Fiber (x : X.obj (op j)) := {r : R.left.obj (op j) // R.hom.app (op j) r = x}
  have (x : X.obj (op j)) : Finite (Fiber x) := by
    apply Finite.of_injective (fun r : Fiber x => MonoidalClosed.uncurry (ofElt R x r.1 r.2))
    intro r t h
    apply Subtype.ext
    have e := MonoidalClosed.uncurry_injective h
    exact (ofElt_eval R _ r.1 r.2).symm.trans ((congrArg (fun f => f.left.app (op j) (𝟙 j)) e).trans (ofElt_eval R _ t.1 t.2))
  exact Finite.of_injective (fun r : R.left.obj (op j) => (⟨R.hom.app (op j) r, ⟨r,rfl⟩⟩ : Σ x, Fiber x))
    (fun _ _ h => congrArg (fun y : Σ x, Fiber x => y.2.1) h)

lemma restrictCC {B Z : Type*} [Category B] [Category Z]
    [HasFiniteProducts B] [CartesianMonoidalCategory Z] [MonoidalClosed Z]
    (i : B ⥤ Z) [i.Full] [i.Faithful] [PreservesFiniteProducts i]
    (h : ∀ P Q : B, i.essImage ((ihom (i.obj P)).obj (i.obj Q))) : IsCartesianClosedHere B := by
  let cart : CartesianMonoidalCategory B := CartesianMonoidalCategory.ofHasFiniteProducts
  refine ⟨cart, ⟨⟨fun P => ?_⟩⟩⟩
  let R := i ⋙ ihom (i.obj P)
  let adj := ihom.adjunction (i.obj P)
  let ff := Functor.FullyFaithful.ofFullyFaithful i
  let R' := Functor.essImage.liftFunctor R i (h P)
  let cmp := asIso (CartesianMonoidalCategory.prodComparisonNatTrans i P)
  exact ⟨R', adj.restrictFullyFaithful ff ff cmp.symm (Functor.essImage.liftFunctorCompIso R i (h P)).symm⟩

lemma sliceCC (P : ObjectProperty A) [HasFiniteLimits (Cat.{a,b} P)] [PreservesFiniteLimits (embed.{a,b} P)]
    (he : ∀ {X : A}, (∀ j, Finite (X.obj j)) → P X → (embed.{a,b} P).essImage X)
    (hs : ∀ (X : Cat.{a,b} P) (U W : Over ((embed P).obj X)), P U.left → P W.left →
      letI := Over.cartesianMonoidalCategory ((embed P).obj X)
      letI := sliceClosed ((embed P).obj X)
      P ((ihom U).obj W).left)
    (X : Cat.{a,b} P) : IsCartesianClosedHere (Over X) := by
  let i := embed.{a,b} P
  let cart := Over.cartesianMonoidalCategory (i.obj X)
  let closed := sliceClosed (i.obj X)
  let F : Over X ⥤ Over (i.obj X) := Over.post i
  apply restrictCC F
  intro U W
  apply (Functor.essImage_overPost (F := i)).mpr
  exact he (finiteExp (F.obj U) (F.obj W) (embedFinite P X) (embedFinite P U.left) (embedFinite P W.left))
    (hs X (F.obj U) (F.obj W) (embedProp P U.left) (embedProp P W.left))

lemma restrictClassifier {B : Type*} [Category B] [HasFiniteLimits B]
    (i : B ⥤ A) [i.Full] [i.Faithful] [PreservesFiniteLimits i]
    (S : Subobject.Classifier A) (h0 : i.essImage S.Ω₀) (h1 : i.essImage S.Ω) : HasSubobjectClassifier B := by
  obtain ⟨Z, ⟨eZ⟩⟩ := h0
  obtain ⟨W, ⟨eW⟩⟩ := h1
  let t := i.preimage (eZ.hom ≫ S.truth ≫ eW.inv)
  let S' := S.ofIso eW.symm eZ.symm (fun Y => S.χ₀ Y ≫ eZ.inv) (i.map t) (i.map_preimage _)
  let ch₀ (U : B) := S.χ₀ (i.obj U) ≫ eZ.inv
  let ch {U X : B} (m : U ⟶ X) [Mono m] := S.χ (i.map m) ≫ eW.inv
  refine ⟨⟨{ Ω₀ := Z, Ω := W, truth := t
             mono_truth := i.mono_of_mono_map S'.mono_truth
             χ₀ := fun U => i.preimage (ch₀ U)
             χ := fun m _ => i.preimage (ch m)
             isPullback := ?_
             uniq := ?_ }⟩⟩
  · intro U X m hm
    have hpb : IsPullback (i.map m) (ch₀ U) (ch m) (i.map t) := S'.isPullback (i.map m)
    apply IsPullback.of_map i
    · apply i.map_injective
      simpa only [Functor.map_comp, Functor.map_preimage] using hpb.w
    · simpa only [Functor.map_preimage] using hpb
  · intro U X m hm k l hl
    apply i.map_injective
    rw [Functor.map_preimage]
    exact S'.uniq (i.map m) (hl.map i)

lemma finiteSieve (X : I) : Finite (Sieve X) := by
  apply Finite.of_injective (fun S : Sieve X => fun (Y : I) (f : Y ⟶ X) => S.arrows f)
  intro S T e
  apply Sieve.ext
  intro Y f
  exact iff_of_eq (congrFun (congrFun e Y) f)

lemma topos : IsElementaryTopos (Cat.{a,b} Triv) := by
  have := dLimits.{a,b}.1
  have := dLimits.{a,b}.2
  refine ⟨inferInstance, ?_, ?_⟩
  · obtain ⟨cart, ⟨closed⟩⟩ := sliceCC Triv (fun h _ => dEss h) (fun _ _ _ _ _ => trivial) (⊤_ (Cat.{a,b} Triv))
    let base : CartesianMonoidalCategory (Cat.{a,b} Triv) := CartesianMonoidalCategory.ofHasFiniteProducts
    exact ⟨base, ⟨cartesianClosedOfEquiv (Over.equivalenceOfIsTerminal (terminalIsTerminal (C := Cat.{a,b} Triv)))⟩⟩
  · apply restrictClassifier (embed Triv) (Presheaf.classifier I)
    · apply dEss
      intro j
      change Finite PUnit
      infer_instance
    · exact dEss (fun j => finiteSieve j.unop)

def graph {U W : Type} (s t : W → U) : A :=
  walkingParallelPairOpEquiv.inverse ⋙ parallelPair (TypeCat.ofHom s) (TypeCat.ofHom t)

def mkHom {F G : A} (e : F.obj E → G.obj E) (v : F.obj V → G.obj V)
    (hs : ∀ w, v (F.map src w) = G.map src (e w)) (ht : ∀ w, v (F.map dst w) = G.map dst (e w)) : F ⟶ G where
  app j := match j with
    | op .zero => TypeCat.ofHom v
    | op .one => TypeCat.ofHom e
  naturality := by
    rintro ⟨i⟩ ⟨j⟩ f
    have hf : f = f.unop.op := rfl
    generalize f.unop = g at hf
    subst f
    change WalkingParallelPairHom j i at g
    cases g with
    | id k => change F.map (𝟙 _) ≫ _ = _ ≫ G.map (𝟙 _); simp
    | left => exact ConcreteCategory.hom_ext _ _ (fun x => hs x)
    | right => exact ConcreteCategory.hom_ext _ _ (fun x => ht x)

abbrev complete (U : Type) : A := graph (U := U) (W := U × U) Prod.fst Prod.snd
abbrev loops (U : Type) : A := graph (U := U) (W := U) id id

def inclLoops (U : Type) : loops U ⟶ complete U := mkHom (fun x => (x,x)) id (fun _ => rfl) (fun _ => rfl)

lemma monoLoops (U : Type) : Mono (inclLoops U) := by
  have (j : Iᵒᵖ) : Mono ((inclLoops U).app j) := by
    obtain ⟨j⟩ := j
    apply (mono_iff_injective _).mpr
    cases j
    · exact fun _ _ h => h
    · exact fun _ _ h => congrArg Prod.fst h
  exact NatTrans.mono_of_mono_app _

-- A map classifying the diagonal edge relation must distinguish every vertex.
lemma diagPullback {U : Type} {S G : A} (hG : Simple G) (g : S ⟶ G)
    (a : loops U ⟶ S) (f : complete U ⟶ G) (pb : IsPullback a (inclLoops U) g f) : Function.Injective (f.app V) := by
  intro x y hxy
  change U at x y
  have hn (k : E ⟶ V) (p : (complete U).obj E) : G.map k (f.app E p) = f.app V ((complete U).map k p) :=
    (NatTrans.naturality_apply f k p).symm
  have he : f.app E (x,x) = f.app E (x,y) := by
    apply hG
    apply Prod.ext <;> dsimp only
    · exact (hn src (x,x)).trans (hn src (x,y)).symm
    · exact (hn dst (x,x)).trans (hxy.trans (hn dst (x,y)).symm)
  have pbE := pb.map ((evaluation Iᵒᵖ (Type 0)).obj E)
  have hw : g.app E (a.app E x) = f.app E (x,x) := ConcreteCategory.congr_hom (NatTrans.congr_app pb.w E) x
  obtain ⟨z, _, hz₂⟩ := (Types.isPullback_iff _ _ _ _).mp pbE |>.2.2 (a.app E x) (x,y) (hw.trans he)
  exact (congrArg Prod.fst hz₂).symm.trans (congrArg Prod.snd hz₂)

lemma graphFinite {U W : Type} [Finite U] [Finite W] (s t : W → U) : ∀ j, Finite ((graph s t).obj j) := by
  rintro ⟨j⟩
  cases j
  · exact ‹Finite U›
  · exact ‹Finite W›

lemma notGeneric : ¬ ∃ (S G : Cat.{a,b} Simple) (g : S ⟶ G), IsGenericMono g := by
  have := cLimits.{a,b}.2
  let i := embed.{a,b} Simple
  rintro ⟨S,G,g,hg⟩
  let U := (i.obj G).obj V
  have : Finite U := embedFinite Simple G V
  let n := Nat.card U + 1
  have hl : i.essImage (loops (Fin n)) := cEss (graphFinite id id) (fun _ _ h => congrArg Prod.fst h)
  have hk : i.essImage (complete (Fin n)) := cEss (graphFinite Prod.fst Prod.snd) (fun _ _ h => h)
  obtain ⟨L, ⟨el⟩⟩ := hl
  obtain ⟨K, ⟨ek⟩⟩ := hk
  let m := i.preimage (el.hom ≫ inclLoops (Fin n) ≫ ek.inv)
  have hm : Mono (i.map m) := by
    rw [i.map_preimage]
    have := monoLoops (Fin n)
    infer_instance
  obtain ⟨f,a,hpb⟩ := hg.2 L K m (i.mono_of_mono_map hm)
  have pb : IsPullback (el.inv ≫ i.map a) (inclLoops (Fin n)) (i.map g) (ek.inv ≫ i.map f) :=
    (hpb.map i).of_iso el (Iso.refl _) ek (Iso.refl _) (by simp) (by simp [m]) (by simp) (by simp)
  have hinj : Function.Injective (fun x : Fin n => (ek.inv ≫ i.map f).app V x) := diagPullback (embedProp Simple G) _ _ _ pb
  have hle := Nat.card_le_card_of_injective _ hinj
  change Nat.card (Fin n) ≤ Nat.card U at hle
  simp [n] at hle

-- Give each edge in the multigraph private endpoints in its simple cover.
abbrev splitGraph (X : A) : A := graph (U := X.obj V ⊕ (X.obj E × Bool)) (W := X.obj E)
  (fun e => Sum.inr (e, false)) (fun e => Sum.inr (e, true))

def splitMap (X : A) : splitGraph X ⟶ X := mkHom id
  (Sum.elim id (fun p => if p.2 then X.map dst p.1 else X.map src p.1)) (fun _ => rfl) (fun _ => rfl)

lemma splitSimple (X : A) : Simple (splitGraph X) := by
  intro x y h
  have e : Sum.inr (x, false) = (Sum.inr (y, false) : X.obj V ⊕ (X.obj E × Bool)) := congrArg Prod.fst h
  exact congrArg Prod.fst (Sum.inr.inj e)

lemma splitSurj (X : A) : ∀ j, Function.Surjective ((splitMap X).app j) := by
  rintro ⟨j⟩ y
  cases j
  · exact ⟨Sum.inl y, rfl⟩
  · exact ⟨y, rfl⟩

lemma completion : ExhibitsExRegCompletion inclusion.{a,b,c,d} := by
  have := cLimits.{a,b}.1
  have := cLimits.{a,b}.2
  have := dLimits.{c,d}.1
  have := dLimits.{c,d}.2
  have := inclusionFF.{a,b,c,d}.1
  have := inclusionFF.{a,b,c,d}.2
  let i := inclusion.{a,b,c,d}
  let F := embed.{a,b} Simple
  let G := embed.{c,d} Triv
  let e : i ⋙ G ≅ F := inclusionIso
  refine ⟨inferInstance, inferInstance, inclusionLimits, ?_, ?_, ?_⟩
  · intro X Y f hf
    apply reflectEff G
    have : EffectiveEpi (F.map f) := preserveEff F (fun m h => cSub m) f hf
    have eq : G.map (i.map f) = (e.app X).hom ≫ F.map f ≫ (e.app Y).inv := by
      have hn := e.hom.naturality f
      change G.map (i.map f) ≫ (e.app Y).hom = (e.app X).hom ≫ F.map f at hn
      calc
        G.map (i.map f) = (G.map (i.map f) ≫ (e.app Y).hom) ≫ (e.app Y).inv := by simp
        _ = _ := by rw [hn, Category.assoc]
    rw [eq]
    infer_instance
  · intro X Y m hm
    have hmono : Mono (G.map m ≫ (e.app X).hom) := inferInstance
    obtain ⟨Z, ⟨k⟩⟩ := cSub (G.map m ≫ (e.app X).hom)
    exact ⟨Z, ⟨(Functor.FullyFaithful.ofFullyFaithful G).preimageIso ((e.app Z) ≪≫ k)⟩⟩
  · intro Y
    let X := G.obj Y
    have : Finite (X.obj V) := embedFinite Triv Y V
    have : Finite (X.obj E) := embedFinite Triv Y E
    have hfin : ∀ j, Finite ((splitGraph X).obj j) := graphFinite _ _
    have hs : F.essImage (splitGraph X) := cEss hfin (splitSimple X)
    obtain ⟨Z, ⟨k⟩⟩ := hs
    refine ⟨Z, G.preimage ((e.app Z).hom ≫ k.hom ≫ splitMap X), ?_⟩
    apply reflectEff G
    rw [Functor.map_preimage]
    have : EffectiveEpi (splitMap X) := ambientEffective _ (splitSurj X)
    infer_instance

lemma witness : ∃ (C : Type a) (cc : Category.{b} C) (D : Type c) (dd : Category.{d} D),
      letI := cc
      letI := dd
      IsRegularCategoryHere C ∧ (∀ X : C, IsCartesianClosedHere (Over X)) ∧
      (¬ ∃ (S G : C) (g : S ⟶ G), IsGenericMono g) ∧ IsElementaryTopos D ∧
      (∃ i : C ⥤ D, ExhibitsExRegCompletion i) := by
  have := cLimits.{a,b}.1
  have := cLimits.{a,b}.2
  refine ⟨Cat.{a,b} Simple, inferInstance, Cat.{c,d} Triv, inferInstance, regular, ?_, notGeneric, topos, ⟨inclusion, completion⟩⟩
  exact sliceCC Simple (fun h s => cEss h s) (fun X U W _ hw => simpleExp U W (embedProp Simple X) hw)

end OMA.GraphWitness

theorem OMA.solution : type_of% @OMA.S_mo_145545.main := by
  exact OMA.GraphWitness.witness