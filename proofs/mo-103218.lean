import OMAStatements.S_mo_103218

open CategoryTheory CategoryTheory.Limits PartialOrder Opposite
open OMA.S_mo_103218

noncomputable section

private abbrev faceCategory (P : PartOrd.{0}) : PartOrd.{0} :=
  PartOrd.nonemptyFiniteChainsFunctor.obj P

private abbrev maxArrow (P : PartOrd.{0}) : faceCategory P ⟶ P := maxNat.app P

private def simplexOrderMap (P : PartOrd.{0}) {n : SimplexCategory}
    (g : SSet.stdSimplex.{0}.obj n ⟶ PartOrd.nerveFunctor.obj P) :
    SimplexCategory.toPartOrd.{0}.obj n ⟶ P :=
  let F : Cat.of (SimplexCategory.toPartOrd.{0}.obj n) ⟶ Cat.of P :=
    nerveFunctor.preimage (stdNerveIso.inv.app n ≫ g)
  let f : (SimplexCategory.toPartOrd.{0}.obj n : Type) ⥤ (P : Type) := F.toFunctor
  PartOrd.ofHom f.toOrderHom

private lemma simplexOrderMap_nerve (P : PartOrd.{0}) {n : SimplexCategory}
    (g : SSet.stdSimplex.{0}.obj n ⟶ PartOrd.nerveFunctor.obj P) :
    PartOrd.nerveFunctor.map (simplexOrderMap P g) = stdNerveIso.inv.app n ≫ g := by
  let f : Cat.of (SimplexCategory.toPartOrd.{0}.obj n) ⟶ Cat.of P :=
    nerveFunctor.preimage (stdNerveIso.inv.app n ≫ g)
  let F : (SimplexCategory.toPartOrd.{0}.obj n : Type) ⥤ (P : Type) := f.toFunctor
  have hF : F.toOrderHom.toFunctor = F := by
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change nerveMap F.toOrderHom.toFunctor = _
  rw [hF]
  change nerveFunctor.map f = _
  exact nerveFunctor.map_preimage _

private lemma partOrd_nerve_faithful {P Q : PartOrd.{0}} {f g : P ⟶ Q}
    (h : PartOrd.nerveFunctor.map f = PartOrd.nerveFunctor.map g) : f = g := by
  let F : Cat.of P ⟶ Cat.of Q := f.hom.toFunctor.toCatHom
  let G : Cat.of P ⟶ Cat.of Q := g.hom.toFunctor.toCatHom
  have hh : F = G := nerveFunctor.map_injective h
  apply PartOrd.ext
  intro x
  exact Functor.congr_obj (congrArg Cat.Hom.toFunctor hh) x

private lemma simplexOrderMap_comp (P : PartOrd.{0}) {n m : SimplexCategory}
    (f : n ⟶ m) (g : SSet.stdSimplex.{0}.obj m ⟶ PartOrd.nerveFunctor.obj P) :
    simplexOrderMap P (SSet.stdSimplex.map f ≫ g) =
      SimplexCategory.toPartOrd.map f ≫ simplexOrderMap P g := by
  apply partOrd_nerve_faithful
  rw [Functor.map_comp, simplexOrderMap_nerve, simplexOrderMap_nerve]
  simpa only [Category.assoc, Functor.comp_map] using
    congrArg (fun h ↦ h ≫ g) (stdNerveIso.inv.naturality f).symm

private def mapChainsOfSimplex (P : PartOrd.{0}) {n : SimplexCategory}
    (g : SSet.stdSimplex.{0}.obj n ⟶ PartOrd.nerveFunctor.obj P) :
    SimplexCategory.sd.{0}.obj n ⟶ PartOrd.nerveFunctor.obj (faceCategory P) :=
  PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map (simplexOrderMap P g))

private def faceIntoEx (P : PartOrd.{0}) :
    PartOrd.nerveFunctor.obj P ⟶ SSet.ex.obj (PartOrd.nerveFunctor.obj (faceCategory P)) where
  app n := TypeCat.ofHom (fun t ↦ ULift.up (mapChainsOfSimplex P (SSet.yonedaEquiv.symm t)))
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext _ _
    intro t
    apply ULift.ext
    symm
    change SimplexCategory.sd.map f.unop ≫ mapChainsOfSimplex P (SSet.yonedaEquiv.symm t) =
      mapChainsOfSimplex P (SSet.yonedaEquiv.symm ((PartOrd.nerveFunctor.obj P).map f t))
    unfold mapChainsOfSimplex
    have hy := SSet.yonedaEquiv_symm_naturality_left f.unop t
    erw [← hy, simplexOrderMap_comp, Functor.map_comp, Functor.map_comp]
    rfl

private def toFaceNerve (P : PartOrd.{0}) : SSet.sd.obj (PartOrd.nerveFunctor.obj P) ⟶
    PartOrd.nerveFunctor.obj (faceCategory P) :=
  (SSet.sdExAdjunction.homEquiv _ _).symm (faceIntoEx P)

private lemma lastVertex_on_simplex (n : SimplexCategory) :
    SSet.stdSimplex.sdIso.inv.app n ≫ lastVertexAt (SSet.stdSimplex.obj n) = standardLast.app n := by
  exact Functor.descOfIsLeftKanExtension_fac_app SSet.sd SSet.stdSimplex.sdIso.inv (𝟭 _) standardLast n

private lemma chains_simplex_last (P : PartOrd.{0}) {n : SimplexCategory}
    (g : SSet.stdSimplex.{0}.obj n ⟶ PartOrd.nerveFunctor.obj P) :
    mapChainsOfSimplex P g ≫ PartOrd.nerveFunctor.map (maxArrow P) = standardLast.app n ≫ g := by
  have hnat : PartOrd.nonemptyFiniteChainsFunctor.map (simplexOrderMap P g) ≫ maxArrow P =
      maxArrow (SimplexCategory.toPartOrd.obj n) ≫ simplexOrderMap P g :=
    maxNat.naturality (simplexOrderMap P g)
  unfold mapChainsOfSimplex
  erw [← Functor.map_comp, hnat, Functor.map_comp, simplexOrderMap_nerve]
  change _ = (PartOrd.nerveFunctor.map (maxArrow (SimplexCategory.toPartOrd.obj n)) ≫
    stdNerveIso.inv.app n) ≫ g
  exact (Category.assoc _ _ _).symm

set_option maxHeartbeats 600000 in
private lemma toFaceNerve_last (P : PartOrd.{0}) :
    toFaceNerve P ≫ PartOrd.nerveFunctor.map (maxArrow P) = lastVertexAt (PartOrd.nerveFunctor.obj P) := by
  apply (SSet.sdExAdjunction.homEquiv _ _).injective
  rw [SSet.sdExAdjunction.homEquiv_naturality_right, toFaceNerve, Equiv.apply_symm_apply]
  ext1 n
  apply ConcreteCategory.hom_ext _ _
  intro t
  let α : SimplexCategory.sd.{0} ⟶ uliftYoneda.{0} ⋙ SSet.sd.{0} := SSet.stdSimplex.sdIso.inv
  let extension : SSet.sd.IsLeftKanExtension SSet.stdSimplex.sdIso.inv := inferInstance
  letI : SSet.sd.IsLeftKanExtension α := extension
  have hr : ((SSet.sdExAdjunction.homEquiv _ _)
      (lastVertexAt (PartOrd.nerveFunctor.obj P))).app n t =
      ULift.up (SSet.stdSimplex.sdIso.inv.app n.unop ≫ SSet.sd.map (SSet.yonedaEquiv.symm t) ≫
        lastVertexAt (PartOrd.nerveFunctor.obj P)) :=
    Presheaf.uliftYonedaAdjunction_homEquiv_app SSet.sd α
      (lastVertexAt (PartOrd.nerveFunctor.obj P)) t
  erw [hr]
  apply congrArg ULift.up
  change mapChainsOfSimplex P (SSet.yonedaEquiv.symm t) ≫ PartOrd.nerveFunctor.map (maxArrow P) = _
  erw [chains_simplex_last, ← lastVertex_on_simplex, Category.assoc, ← lastVertex.naturality, Functor.id_map]

variable {P : Type} [PartialOrder P]

/-- A fork with incomparable lower vertices obstructs a section of the maximum functor. -/
private theorem noSection_of_fork {a b c : P} (hac : a ≤ c) (hbc : b ≤ c)
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    ¬ ∃ F : P ⥤ NonemptyFiniteChains P, F ⋙ (chainMaxHom P).toFunctor = 𝟭 P := by
  rintro ⟨F, hF⟩
  have hmax (x : P) : chainMax (F.obj x) = x := Functor.congr_obj hF x
  have hmem (x : P) : x ∈ (F.obj x).finset := by
    simpa only [hmax x] using chainMax_mem (F.obj x)
  have h₁ : a ∈ (F.obj c).finset :=
    (Finset.le_iff_subset.mp ((NonemptyFiniteChains.le_iff _ _).mp (F.monotone hac))) (hmem a)
  have h₂ : b ∈ (F.obj c).finset :=
    (Finset.le_iff_subset.mp ((NonemptyFiniteChains.le_iff _ _).mp (F.monotone hbc))) (hmem b)
  rcases (F.obj c).comparable ⟨a, h₁⟩ ⟨b, h₂⟩ with h | h
  · exact hab h
  · exact hba h

/-- A poset with two incomparable lower vertices and one common upper vertex. -/
private inductive Fork
  | left
  | right
  | tip
  deriving DecidableEq

instance : PartialOrder Fork where
  le x y := x = y ∨ y = Fork.tip
  le_refl _ := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hyz with rfl | hz
    · exact hxy
    · exact Or.inr hz
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with h | hy
    · exact h
    · rcases hyx with h | hx
      · exact h.symm
      · exact hx.trans hy.symm

private theorem fork_noSection :
    ¬ ∃ F : Fork ⥤ NonemptyFiniteChains Fork, F ⋙ (chainMaxHom Fork).toFunctor = 𝟭 Fork := by
  apply noSection_of_fork (a := Fork.left) (b := Fork.right) (c := Fork.tip)
  · exact Or.inr rfl
  · exact Or.inr rfl
  · intro h
    rcases h with h | h <;> cases h
  · intro h
    rcases h with h | h <;> cases h

theorem OMA.solution : type_of% @OMA.S_mo_103218.main := by
  let P := PartOrd.of Fork
  let X := PartOrd.nerveFunctor.obj P
  refine ⟨X, ?_⟩
  rintro ⟨lift, hlift⟩
  let eps : SSet.hoFunctor.obj X ≅ Cat.of Fork := nerveFunctorCompHoFunctorIso.app (Cat.of Fork)
  let epsFace : SSet.hoFunctor.obj (PartOrd.nerveFunctor.obj (faceCategory P)) ≅
      Cat.of (NonemptyFiniteChains Fork) :=
    nerveFunctorCompHoFunctorIso.app (Cat.of (NonemptyFiniteChains Fork))
  let maxCat : Cat.of (NonemptyFiniteChains Fork) ⟶ Cat.of Fork := (chainMaxHom Fork).toFunctor.toCatHom
  let maxSSet : PartOrd.nerveFunctor.obj (faceCategory P) ⟶ X := PartOrd.nerveFunctor.map (maxArrow P)
  let liftFace : Cat.of Fork ⟶ Cat.of (NonemptyFiniteChains Fork) :=
    eps.inv ≫ lift ≫ SSet.hoFunctor.map (lastVertexAt (SSet.sd.obj X)) ≫
      SSet.hoFunctor.map (toFaceNerve P) ≫ epsFace.hom
  have hnat : epsFace.hom ≫ maxCat =
      SSet.hoFunctor.map maxSSet ≫ eps.hom :=
    (nerveFunctorCompHoFunctorIso.hom.naturality maxCat).symm
  have hcompat : liftFace ≫ maxCat = 𝟙 _ := by
    dsimp only [liftFace]
    simp only [Category.assoc]
    erw [Category.assoc (SSet.hoFunctor.map (toFaceNerve P)) epsFace.hom maxCat, hnat]
    simp only [← Functor.map_comp_assoc]
    have hmaxSSet : toFaceNerve P ≫ maxSSet = lastVertexAt X := toFaceNerve_last P
    erw [hmaxSSet]
    have hLiftComp : lift ≫ SSet.hoFunctor.map (lastVertexAt (SSet.sd.obj X) ≫ lastVertexAt X) ≫ eps.hom =
        eps.hom := by rw [← Category.assoc, hlift, Category.id_comp]
    erw [hLiftComp, Iso.inv_hom_id]
  exact fork_noSection ⟨liftFace.toFunctor, congrArg Cat.Hom.toFunctor hcompat⟩

end
