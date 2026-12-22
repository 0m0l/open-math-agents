import OMAStatements.S_mo_157841

open OMA.S_mo_157841
open CategoryTheory TopologicalSpace WeakDual
open scoped CStarAlgebra

namespace OMA.P_mo_157841

universe u

abbrev X (A : SepCStar.{u}) := characterSpace ℂ A

instance (A : SepCStar.{u}) : MetrizableSpace (X A) :=
  WeakDual.metrizable_of_isCompact ℂ A _ (isCompact_iff_compactSpace.mpr inferInstance)

noncomputable def gel (A : SepCStar.{u}) : A →⋆ₐ[ℂ] C(X A, ℂ) :=
  { gelfandTransform ℂ A with
    map_star' := fun a => ContinuousMap.ext fun p => map_star p a }

noncomputable def restrictH (A : SepCStar.{u}) : Hyperspace A →⋆ₐ[ℂ] C(X A, ℂ) :=
  (⟨fun p => {p}, NonemptyCompacts.continuous_singleton⟩ :
    C(X A, NonemptyCompacts (X A))).compStarAlgHom' ℂ ℂ

noncomputable def P (A : SepCStar.{u}) : StarSubalgebra ℂ (A × Hyperspace A) :=
  StarAlgHom.equalizer ((gel A).comp (StarAlgHom.fst ℂ A (Hyperspace A)))
    ((restrictH A).comp (StarAlgHom.snd ℂ A (Hyperspace A)))

lemma memP (A : SepCStar.{u}) (x : A × Hyperspace A) :
    x ∈ P A ↔ ∀ p : X A, p x.1 = x.2 {p} := by
  change gel A x.1 = restrictH A x.2 ↔ _
  exact ⟨fun h p => congrArg (fun g : C(X A, ℂ) => g p) h,
    fun h => ContinuousMap.ext h⟩

instance (A : SepCStar.{u}) : IsClosed (P A : Set (A × Hyperspace A)) :=
  isClosed_eq (map_continuous ((gel A).comp (StarAlgHom.fst ℂ A (Hyperspace A))))
    (map_continuous ((restrictH A).comp (StarAlgHom.snd ℂ A (Hyperspace A))))

noncomputable def obj (A : SepCStar.{u}) : SepCStar.{u} :=
  { carrier := P A
    algebra := inferInstance
    separable := inferInstance }

lemma imageId (A : SepCStar.{u}) (g : Hyperspace A) :
    hyperspaceMap (𝟙 A) g = g := by
  ext K
  change g (NonemptyCompacts.map (CharacterSpace.compContinuousMap (StarAlgHom.id ℂ A)) _ K) = g K
  simp

lemma imageComp {A B D : SepCStar.{u}} (f : A ⟶ B) (g : B ⟶ D) (h : Hyperspace A) :
    hyperspaceMap (f ≫ g) h = hyperspaceMap g (hyperspaceMap f h) := by
  ext K
  change h (NonemptyCompacts.map (CharacterSpace.compContinuousMap
    ((show B →⋆ₐ[ℂ] D from g).comp (show A →⋆ₐ[ℂ] B from f))) _ K) =
    h (NonemptyCompacts.map (CharacterSpace.compContinuousMap (show A →⋆ₐ[ℂ] B from f)) _
      (NonemptyCompacts.map (CharacterSpace.compContinuousMap (show B →⋆ₐ[ℂ] D from g)) _ K))
  apply congrArg h
  apply NonemptyCompacts.ext
  simp only [NonemptyCompacts.coe_map, CharacterSpace.compContinuousMap_comp,
    ContinuousMap.coe_comp, Set.image_image, Function.comp_def]

noncomputable def arr {A B : SepCStar.{u}} (f : A ⟶ B) : P A →⋆ₐ[ℂ] P B :=
  (((show A →⋆ₐ[ℂ] B from f).comp ((StarAlgHom.fst ℂ A (Hyperspace A)).comp (P A).subtype)).prod
    ((hyperspaceMap f).comp ((StarAlgHom.snd ℂ A (Hyperspace A)).comp (P A).subtype))).codRestrict
      (P B) (by
        intro x
        apply (memP B _).mpr
        intro p
        change p ((show A →⋆ₐ[ℂ] B from f) x.val.1) = hyperspaceMap f x.val.2 {p}
        let g := CharacterSpace.compContinuousMap (show A →⋆ₐ[ℂ] B from f)
        change p ((show A →⋆ₐ[ℂ] B from f) x.val.1) =
          x.val.2 (NonemptyCompacts.map g g.continuous {p})
        rw [NonemptyCompacts.map_singleton]
        exact (memP A x.val).mp x.property (g p))

noncomputable def F : SepCStar.{u} ⥤ SepCStar.{u} where
  obj := obj
  map f := arr f
  map_id A := by
    apply StarAlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact imageId A x.val.2
  map_comp f g := by
    apply StarAlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact imageComp f g x.val.2

noncomputable def eps : F.{u} ⟶ 𝟭 SepCStar.{u} where
  app A := (StarAlgHom.fst ℂ A (Hyperspace A)).comp (P A).subtype
  naturality A B f := by
    apply StarAlgHom.ext
    intro x
    rfl

lemma epsSurj (A : SepCStar.{u}) : Function.Surjective
    (show F.obj A →⋆ₐ[ℂ] A from eps.app A) := by
  intro a
  obtain ⟨g, hg⟩ := (gel A a).exists_extension' NonemptyCompacts.isClosedEmbedding_singleton
  refine ⟨⟨(a, g), (memP A _).mpr fun p => ?_⟩, rfl⟩
  exact (congrFun hg p).symm

noncomputable def theta (A : SepCStar.{u}) (h : ∀ a b : A, a * b = b * a) :
    F.obj A ≃⋆ₐ[ℂ] Hyperspace A := by
  letI : NormedCommRing A := { (inferInstance : NormedRing A) with mul_comm := h }
  letI : CommCStarAlgebra A :=
    { (inferInstance : CStarAlgebra A), (inferInstance : NormedCommRing A) with }
  have hg : Function.Bijective (gel A) := gelfandTransform_bijective A
  apply StarAlgEquiv.ofBijective ((StarAlgHom.snd ℂ A (Hyperspace A)).comp (P A).subtype)
  constructor
  · intro x y he
    change x.val.2 = y.val.2 at he
    apply Subtype.ext
    apply Prod.ext _ he
    apply hg.1
    change gel A x.val.1 = gel A y.val.1
    exact ContinuousMap.ext fun p => by
      change p x.val.1 = p y.val.1
      rw [(memP A x.val).mp x.property p, (memP A y.val).mp y.property p, he]
  · intro g
    obtain ⟨a, ha⟩ := hg.2 (restrictH A g)
    exact ⟨⟨(a,g), ha⟩, rfl⟩

end OMA.P_mo_157841

open OMA.P_mo_157841

theorem OMA.solution : type_of% @OMA.S_mo_157841.main := by
  refine ⟨F, eps, theta, epsSurj, ?_⟩
  intros
  rfl
