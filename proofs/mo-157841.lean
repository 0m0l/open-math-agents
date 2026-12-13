import OMAStatements.S_mo_157841

open TopologicalSpace Set

namespace WeakDual

/-- Restricting characters to a dense sequence embeds the character space into
a countable product of copies of the complex plane. -/
theorem characterSecondCountable (A : Type*) [CStarAlgebra A] [SeparableSpace A] :
    SecondCountableTopology (characterSpace ℂ A) := by
  let restrict : characterSpace ℂ A → ℕ → ℂ := fun φ n => φ (denseSeq A n)
  have hcontinuous : Continuous restrict :=
    continuous_pi fun n => (gelfandTransform ℂ A (denseSeq A n)).continuous
  have hinjective : Function.Injective restrict := by
    intro φ ψ h
    apply CharacterSpace.ext
    intro a
    have hclosed : IsClosed {x : A | φ x = ψ x} :=
      isClosed_eq (map_continuous φ) (map_continuous ψ)
    have hrange : range (denseSeq A) ⊆ {x : A | φ x = ψ x} := by
      rintro _ ⟨n, rfl⟩
      exact congrFun h n
    have hmem : a ∈ closure (range (denseSeq A)) := denseRange_denseSeq A a
    exact closure_minimal hrange hclosed hmem
  exact (hcontinuous.isClosedEmbedding hinjective).isEmbedding.secondCountableTopology

end WeakDual


open TopologicalSpace

namespace OMA.MO157841Vietoris

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singleton inclusion into the Vietoris space of nonempty compact subsets. -/
def singletonMap (X : Type u) [TopologicalSpace X] : C(X, NonemptyCompacts X) :=
  ⟨fun x => {x}, NonemptyCompacts.continuous_singleton⟩

/-- The direct image of a compact set under a continuous map. -/
def vietorisMap (f : C(X, Y)) : C(NonemptyCompacts X, NonemptyCompacts Y) :=
  ⟨NonemptyCompacts.map f f.continuous, f.continuous.nonemptyCompacts_map⟩

/-- On metric spaces the same Vietoris hyperspace carries the original Hausdorff distance. -/
theorem vietoris_dist_eq {M : Type u} [MetricSpace M] (K L : NonemptyCompacts M) :
    dist K L = Metric.hausdorffDist (K : Set M) (L : Set M) :=
  Metric.NonemptyCompacts.dist_eq

@[simp]
theorem vietorisMap_id (X : Type u) [TopologicalSpace X] :
    vietorisMap (ContinuousMap.id X) = ContinuousMap.id (NonemptyCompacts X) :=
  ContinuousMap.ext NonemptyCompacts.map_id

theorem vietorisMap_comp {Z : Type*} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    vietorisMap (g.comp f) = (vietorisMap g).comp (vietorisMap f) :=
  ContinuousMap.ext (NonemptyCompacts.map_comp g f g.continuous f.continuous)

@[simp]
theorem vietorisMap_singleton (f : C(X, Y)) (x : X) :
    vietorisMap f (singletonMap X x) = singletonMap Y (f x) :=
  NonemptyCompacts.map_singleton f.continuous x

/-- Pullback along the singleton inclusion. -/
noncomputable def singletonPullback (X : Type u) [TopologicalSpace X] :
    C(NonemptyCompacts X, ℂ) →⋆ₐ[ℂ] C(X, ℂ) :=
  (singletonMap X).compStarAlgHom' ℂ ℂ

theorem continuous_singletonPullback (X : Type u) [TopologicalSpace X] :
    Continuous (singletonPullback X) :=
  ContinuousMap.continuous_precomp (singletonMap X)

theorem surjective_singletonPullback (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    Function.Surjective (singletonPullback X) := by
  intro f
  change ∃ g : C(NonemptyCompacts X, ℂ), g.comp (singletonMap X) = f
  exact f.exists_extension (NonemptyCompacts.isClosedEmbedding_singleton (α := X))

theorem singletonPullback_natural (f : C(X, Y)) :
    (singletonPullback X).comp ((vietorisMap f).compStarAlgHom' ℂ ℂ) =
      (f.compStarAlgHom' ℂ ℂ).comp (singletonPullback Y) := by
  apply StarAlgHom.ext
  intro g
  apply ContinuousMap.ext
  intro x
  change g (vietorisMap f (singletonMap X x)) = g (singletonMap Y (f x))
  rw [vietorisMap_singleton]

/-- Direct images lift homeomorphisms to homeomorphisms of Vietoris spaces. -/
def vietorisHomeo (e : X ≃ₜ Y) : NonemptyCompacts X ≃ₜ NonemptyCompacts Y where
  toFun := vietorisMap (e : C(X, Y))
  invFun := vietorisMap (e.symm : C(Y, X))
  left_inv K := by
    change ((vietorisMap (e.symm : C(Y, X))).comp (vietorisMap (e : C(X, Y)))) K = K
    simp only [← vietorisMap_comp, Homeomorph.symm_comp_toContinuousMap, vietorisMap_id,
      ContinuousMap.id_apply]
  right_inv K := by
    change ((vietorisMap (e : C(X, Y))).comp (vietorisMap (e.symm : C(Y, X)))) K = K
    simp only [← vietorisMap_comp, Homeomorph.toContinuousMap_comp_symm, vietorisMap_id,
      ContinuousMap.id_apply]
  continuous_toFun := (vietorisMap (e : C(X, Y))).continuous
  continuous_invFun := (vietorisMap (e.symm : C(Y, X))).continuous

open WeakDual.CharacterSpace in
/-- Taking direct images respects the natural identification of a compact space
with the character space of its algebra of continuous functions. -/
theorem homeoEvalVietoris_natural [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (f : C(X, Y)) :
    (vietorisMap (homeoEval Y ℂ : C(_, _))).comp (vietorisMap f) =
      (vietorisMap (compContinuousMap (f.compStarAlgHom' ℂ ℂ))).comp
        (vietorisMap (homeoEval X ℂ : C(_, _))) := by
  simp only [← vietorisMap_comp, homeoEval_naturality (𝕜 := ℂ) f]

/-- Pullback identifies the spectrum-based hyperspace algebra with the original
hyperspace algebra of the given compact Hausdorff space. -/
noncomputable def homeoEvalVietorisStarAlgEquiv (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    C(NonemptyCompacts (WeakDual.characterSpace ℂ C(X, ℂ)), ℂ) ≃⋆ₐ[ℂ]
      C(NonemptyCompacts X, ℂ) :=
  (vietorisHomeo (WeakDual.CharacterSpace.homeoEval X ℂ)).compStarAlgEquiv' ℂ ℂ

end OMA.MO157841Vietoris

open CategoryTheory TopologicalSpace WeakDual
open scoped CStarAlgebra
open OMA.MO157841Vietoris

namespace OMA.MO157841Proof

open OMA.S_mo_157841

universe u

noncomputable section

private abbrev CharacterFunctions (A : SepCStar) :=
  C(characterSpace ℂ A, ℂ)

private def characterTransform (A : SepCStar) : A →⋆ₐ[ℂ] CharacterFunctions A :=
  { gelfandTransform ℂ A with
    map_star' a := ContinuousMap.ext fun φ => map_star φ a }

private abbrev Ambient (A : SepCStar) := A × Hyperspace A

private def firstRestriction (A : SepCStar) : Ambient A →⋆ₐ[ℂ] CharacterFunctions A :=
  (characterTransform A).comp (StarAlgHom.fst ℂ A (Hyperspace A))

private def secondRestriction (A : SepCStar) : Ambient A →⋆ₐ[ℂ] CharacterFunctions A :=
  (singletonPullback _).comp (StarAlgHom.snd ℂ A (Hyperspace A))

private def extension (A : SepCStar) : StarSubalgebra ℂ (Ambient A) :=
  StarAlgHom.equalizer (firstRestriction A) (secondRestriction A)

private theorem extension_closed (A : SepCStar) : IsClosed (extension A : Set (Ambient A)) := by
  exact isClosed_eq
    ((map_continuous (characterTransform A)).comp continuous_fst)
    ((continuous_singletonPullback _).comp continuous_snd)

private def extendObject (A : SepCStar) : SepCStar where
  carrier := extension A
  algebra := by
    letI : IsClosed (extension A : Set (Ambient A)) := extension_closed A
    exact StarSubalgebra.cstarAlgebra (extension A)
  separable := by
    let _ := characterSecondCountable A
    let _ : SeparableSpace (Hyperspace A) := inferInstance
    let _ : SeparableSpace (Ambient A) := inferInstance
    exact Topology.IsEmbedding.separableSpace
      (f := ((↑) : extension A → Ambient A)) Topology.IsEmbedding.subtypeVal

private def characterMap {A B : SepCStar} (f : A ⟶ B) :
    C(characterSpace ℂ B, characterSpace ℂ A) :=
  CharacterSpace.compContinuousMap (show A →⋆ₐ[ℂ] B from f)

private theorem hyperspaceMap_apply {A B : SepCStar} (f : A ⟶ B)
    (h : Hyperspace A) (K : NonemptyCompacts (characterSpace ℂ B)) :
    hyperspaceMap f h K = h (vietorisMap (characterMap f) K) := rfl

private def extendMap {A B : SepCStar} (f : A ⟶ B) :
    extendObject A →⋆ₐ[ℂ] extendObject B :=
  let left := (show A →⋆ₐ[ℂ] B from f).comp (StarAlgHom.fst ℂ A (Hyperspace A))
  let right := (hyperspaceMap f).comp (StarAlgHom.snd ℂ A (Hyperspace A))
  ((left.prod right).comp (extension A).subtype).codRestrict
    (extension B) (by
      intro x
      apply ContinuousMap.ext
      intro φ
      change ((characterMap f) φ) x.val.1 = hyperspaceMap f x.val.2 {φ}
      rw [hyperspaceMap_apply]
      change ((characterMap f) φ) x.val.1 =
        x.val.2 (vietorisMap (characterMap f) (singletonMap _ φ))
      rw [vietorisMap_singleton]
      exact congrArg (fun g : CharacterFunctions A => g (characterMap f φ)) x.property)

private def extensionFunctor : SepCStar.{u} ⥤ SepCStar.{u} where
  obj := extendObject
  map := extendMap
  map_id A := by
    apply StarAlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro K
      change hyperspaceMap (𝟙 A) x.val.2 K = x.val.2 K
      rw [hyperspaceMap_apply]
      apply congrArg x.val.2
      change vietorisMap (CharacterSpace.compContinuousMap (StarAlgHom.id ℂ A)) K = K
      rw [CharacterSpace.compContinuousMap_id, vietorisMap_id]
      rfl
  map_comp {A B C} f g := by
    apply StarAlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply ContinuousMap.ext
      intro K
      change hyperspaceMap (f ≫ g) x.val.2 K =
        hyperspaceMap g (hyperspaceMap f x.val.2) K
      simp only [hyperspaceMap_apply]
      apply congrArg x.val.2
      change vietorisMap (CharacterSpace.compContinuousMap
        ((show B →⋆ₐ[ℂ] C from g).comp (show A →⋆ₐ[ℂ] B from f))) K =
          vietorisMap (characterMap f) (vietorisMap (characterMap g) K)
      rw [CharacterSpace.compContinuousMap_comp, vietorisMap_comp]
      rfl

private def originalProjection (A : SepCStar) : extendObject A →⋆ₐ[ℂ] A :=
  (StarAlgHom.fst ℂ A (Hyperspace A)).comp (extension A).subtype

private def naturalProjection : extensionFunctor ⟶ 𝟭 SepCStar.{u} where
  app := originalProjection
  naturality _ _ _ := StarAlgHom.ext fun _ => rfl

private theorem originalProjection_surjective (A : SepCStar) :
    Function.Surjective (originalProjection A) := by
  intro a
  obtain ⟨h, hh⟩ := surjective_singletonPullback _ (characterTransform A a)
  exact ⟨⟨(a, h), hh.symm⟩, rfl⟩

private def hyperspaceProjection (A : SepCStar) : extendObject A →⋆ₐ[ℂ] Hyperspace A :=
  (StarAlgHom.snd ℂ A (Hyperspace A)).comp (extension A).subtype

private def commutativeComparison (A : SepCStar) (hA : ∀ a b : A, a * b = b * a) :
    extendObject A ≃⋆ₐ[ℂ] Hyperspace A := by
  letI : CommCStarAlgebra A :=
    { A.algebra with mul_comm := hA }
  let g : A ≃⋆ₐ[ℂ] CharacterFunctions A := gelfandStarTransform A
  refine StarAlgEquiv.ofBijective (hyperspaceProjection A) ⟨?_, ?_⟩
  · intro x y hxy
    have hs : x.val.2 = y.val.2 := hxy
    have hx : g x.val.1 = singletonPullback _ x.val.2 := x.property
    have hy : g y.val.1 = singletonPullback _ y.val.2 := y.property
    exact Subtype.ext (Prod.ext (g.injective (hx.trans ((congrArg _ hs).trans hy.symm))) hs)
  · intro h
    exact ⟨⟨(g.symm (singletonPullback _ h), h), g.apply_symm_apply _⟩, rfl⟩

private abbrev continuousFunctions (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] : SepCStar.{u} where
  carrier := C(X, ℂ)
  algebra := inferInstance
  separable := inferInstance

private def originalComparison (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] :
    extendObject (continuousFunctions X) ≃⋆ₐ[ℂ] C(NonemptyCompacts X, ℂ) :=
  (commutativeComparison _ (by
    intro a b
    change (a : C(X, ℂ)) * b = b * a
    exact mul_comm a b)).trans
    (homeoEvalVietorisStarAlgEquiv X)

theorem originalComparison_natural {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (f : C(X, Y)) (x : extendObject (continuousFunctions Y)) :
    originalComparison X
      (extendMap (A := continuousFunctions Y) (B := continuousFunctions X)
        (f.compStarAlgHom' ℂ ℂ) x) =
      (originalComparison Y x).comp (vietorisMap f) := by
  apply ContinuousMap.ext
  intro K
  change (hyperspaceMap
      (A := continuousFunctions Y) (B := continuousFunctions X) (f.compStarAlgHom' ℂ ℂ)
      x.val.2) (vietorisMap (CharacterSpace.homeoEval X ℂ : C(X, characterSpace ℂ C(X, ℂ))) K) =
    x.val.2 (vietorisMap (CharacterSpace.homeoEval Y ℂ : C(Y, characterSpace ℂ C(Y, ℂ))) (vietorisMap f K))
  rw [hyperspaceMap_apply]
  exact congrArg x.val.2
    (congrArg (fun g : C(NonemptyCompacts X,
      NonemptyCompacts (characterSpace ℂ C(Y, ℂ))) => g K)
      (homeoEvalVietoris_natural f)).symm

/-- The extension preserves the presence of noncommuting elements because
its first projection is surjective. -/
theorem extension_noncommutative (A : SepCStar) (hA : ∃ a b : A, a * b ≠ b * a) :
    ∃ a b : extendObject A, a * b ≠ b * a := by
  obtain ⟨a, b, hn⟩ := hA
  obtain ⟨x, hx⟩ := originalProjection_surjective A a
  obtain ⟨y, hy⟩ := originalProjection_surjective A b
  refine ⟨x, y, fun he => hn ?_⟩
  simpa only [map_mul, hx, hy] using congrArg (originalProjection A) he

theorem completed : type_of% @OMA.S_mo_157841.main := by
  refine ⟨extensionFunctor, naturalProjection, commutativeComparison,
    originalProjection_surjective, ?_⟩
  intros
  rfl

end
end OMA.MO157841Proof

theorem OMA.solution : type_of% @OMA.S_mo_157841.main := OMA.MO157841Proof.completed
