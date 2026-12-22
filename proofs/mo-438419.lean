import OMAStatements.S_mo_438419

open CategoryTheory Simplicial Opposite Limits MorphismProperty
open SSet SSet.modelCategoryQuillen

universe u

private abbrev discreteSSet : Type u ⥤ SSet.{u} := Functor.const _

-- The colimit represents labellings of connected components by a type.
private noncomputable abbrev components : SSet.{u} ⥤ Type u := colim

private noncomputable abbrev componentsAdj : components.{u} ⊣ discreteSSet.{u} :=
  colimConstAdj

private abbrev twoPoints : SSet.{u} := discreteSSet.obj (ULift.{u} (Fin 2))

private abbrev simplexVertex (n : ℕ) (v : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ v)

private lemma simplexToDiscrete {T : Type u} (n : ℕ)
    (f : Δ[n] ⟶ discreteSSet.obj T) (v : Fin (n + 1)) :
    f = SSet.const (f.app _ (simplexVertex n v)) := by
  apply yonedaEquiv.injective
  change f.app (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 Δ[n])) = f.app (op ⦋0⦌) (simplexVertex n v)
  exact (f.naturality_apply (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op
    (SSet.yonedaEquiv (𝟙 Δ[n]))).symm

-- Every face in the horn contains vertex i, so its image determines the whole map.
private lemma hornRestrictionBijective {T : Type u} (n : ℕ) (i : Fin (n + 2)) :
    Function.Bijective (fun f : Δ[n + 1] ⟶ discreteSSet.obj T => Λ[n + 1, i].ι ≫ f) := by
  let x : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨simplexVertex (n + 1) i, by
      rw [mem_horn_iff_notMem_range]
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, by rintro ⟨v, hv⟩; exact hj hv.symm⟩⟩
  constructor
  · intro f g h
    calc
      f = SSet.const (f.app _ x.1) := simplexToDiscrete _ f i
      _ = SSet.const (g.app _ x.1) :=
        congrArg (fun k : (Λ[n + 1, i] : SSet.{u}) ⟶ discreteSSet.obj T =>
          SSet.const (k.app _ x)) h
      _ = g := (simplexToDiscrete _ g i).symm
  · intro f
    refine ⟨SSet.const (f.app _ x), ?_⟩
    change Λ[n + 1, i].ι ≫ SSet.const (f.app _ x) = f
    rw [SSet.comp_const]
    apply horn.hom_ext'
    intro j hj
    obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hj.symm
    rw [SSet.comp_const, simplexToDiscrete n (horn.ι i j hj ≫ f) v]
    have hx : (horn.ι i j hj).app _ (simplexVertex n v) = x := by
      apply Subtype.ext
      apply stdSimplex.objEquiv.injective
      change SimplexCategory.const _ _ v ≫ SimplexCategory.δ j = SimplexCategory.const _ _ i
      rw [SimplexCategory.const_comp]
      congr
    rw [SSet.comp_app, ConcreteCategory.comp_apply, hx]

private lemma hornComponentsIso (n : ℕ) (i : Fin (n + 2)) :
    IsIso (components.{u}.map Λ[n + 1, i].ι) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  let incl := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
  let pre := fun (k : components.obj (Δ[n + 1] : SSet.{u}) ⟶ T) => components.map incl ≫ k
  let extend := componentsAdj.homEquiv (Δ[n + 1] : SSet.{u}) T
  let restrict := componentsAdj.homEquiv (Λ[n + 1, i] : SSet.{u}) T
  have h :
      restrict ∘ pre = (fun (k : Δ[n + 1] ⟶ discreteSSet.obj T) => incl ≫ k) ∘ extend :=
    funext (componentsAdj.homEquiv_naturality_left incl)
  exact (restrict.bijective.of_comp_iff' pre).mp
    (h.symm ▸ (hornRestrictionBijective n i).comp extend.bijective)

-- The lifting-property class is closed under the four operations generating anodyne maps.
private lemma anodyneComponentsIso {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : anodyneExtensions f) : IsIso (components.map f) := by
  let constantMaps := (⊤ : MorphismProperty (Type u)).strictMap discreteSSet
  have generators : modelCategoryQuillen.J.{u} ≤ constantMaps.llp := by
    intro A B j hj C D g hg
    simp only [modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    cases hg with
    | @map _ _ p _ =>
      have := hornComponentsIso.{u} n i
      exact (componentsAdj.hasLiftingProperty_iff _ p).mp inferInstance
  have saturated := (retracts_le_iff).mpr
    ((transfiniteCompositions_le_iff).mpr
      ((pushouts_le_iff).mpr ((coproducts_le_iff).mpr generators)))
  rw [anodyneExtensions_eq_retracts_transfiniteCompositions] at hf
  have liftAgainst := saturated f hf
  let p := components.map f
  have squareLift : HasLiftingProperty p p :=
    (componentsAdj.hasLiftingProperty_iff f p).mpr
      (liftAgainst _ (MorphismProperty.map_mem_strictMap _ _ p trivial))
  let square : CommSq (𝟙 _) p p (𝟙 _) := ⟨by simp⟩
  change IsIso p
  exact ⟨square.lift, square.fac_left, square.fac_right⟩

-- Only constant simplices of the missing edge occur in the horn.
private lemma preimage_horn :
    (Λ[2,1] : (Δ[2] : SSet.{u}).Subcomplex).preimage (stdSimplex.δ (1 : Fin 3)) = ∂Δ[1] := by
  ext m x
  change (stdSimplex.δ (1 : Fin 3)).app m x ∈ (Λ[2,1]).obj m ↔
    ¬Function.Surjective (stdSimplex.asOrderHom x)
  rw [mem_horn_iff]
  change (Set.range (fun t => (1 : Fin 3).succAbove (stdSimplex.asOrderHom x t)) ∪ {1} ≠
    Set.univ) ↔ ¬Function.Surjective (stdSimplex.asOrderHom x)
  apply not_congr
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h b
    rcases h ((1 : Fin 3).succAbove b) with ⟨v, hv⟩ | hb
    · exact ⟨v, Fin.succAbove_right_injective hv⟩
    · exact ((Fin.succAbove_ne _ _) hb).elim
  · intro h j
    by_cases hj : j = 1
    · exact Or.inr hj
    · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨v, hv⟩ := h b
      exact Or.inl ⟨v, congrArg _ hv⟩

private lemma bound_const {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m) :
    ∀ i, stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
  intro i
  by_contra h
  apply s.2
  intro b
  by_cases hb : b = stdSimplex.asOrderHom s.1 i
  · exact ⟨i, hb.symm⟩
  · exact ⟨0, by
      have hi := (stdSimplex.asOrderHom s.1 i).isLt
      have hz := (stdSimplex.asOrderHom s.1 0).isLt
      have hb' := b.isLt
      simp only [Fin.ext_iff] at h hb ⊢
      omega⟩

private def bound_map : (∂Δ[1] : SSet.{u}) ⟶ twoPoints.{u} where
  app m := ↾fun s => ULift.up (stdSimplex.asOrderHom s.1 0)
  naturality m n f := by
    ext s
    change ULift.up (stdSimplex.asOrderHom s.1 (f.unop.toOrderHom 0)) =
      ULift.up (stdSimplex.asOrderHom s.1 0)
    exact congrArg ULift.up (bound_const s _)

private lemma not_bound_anodyne : ¬ anodyneExtensions (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι := by
  intro h
  let incl := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let T := ULift.{u} (Fin 2)
  let label := (componentsAdj.homEquiv (∂Δ[1] : SSet.{u}) T).symm bound_map
  have hIso := anodyneComponentsIso h
  obtain ⟨extend, hextend⟩ :=
    ((isIso_iff_coyoneda_map_bijective _).mp hIso T).surjective label
  let extension := componentsAdj.homEquiv (Δ[1] : SSet.{u}) T extend
  have hExtension : incl ≫ extension = bound_map := by
    rw [← componentsAdj.homEquiv_naturality_left]
    exact (componentsAdj.homEquiv _ T).eq_symm_apply.mp hextend
  let v (j : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ j), by
      rw [boundary_obj_eq_univ 0 1 (by decide)]; exact Set.mem_univ _⟩
  have he : ∀ j : Fin 2, extension.app (op ⦋0⦌) (v j).1 = ULift.up j := fun j => by
    have he' := congrArg (fun (f : (∂Δ[1] : SSet.{u}) ⟶ twoPoints.{u}) => f.app (op ⦋0⦌) (v j)) hExtension
    exact he'
  have ha := simplexToDiscrete 1 extension (0 : Fin 2)
  have hb := congrArg (fun (f : Δ[1] ⟶ twoPoints.{u}) => f.app (op ⦋0⦌) (v 1).1) ha
  have hh : extension.app (op ⦋0⦌) (v 1).1 = extension.app (op ⦋0⦌) (v 0).1 := hb
  rw [he, he] at hh
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg ULift.down hh)

private abbrev phi : Δ[1] ⟶ (Δ[2] : SSet.{u}) := stdSimplex.δ (1 : Fin 3)

private def toHorn : (∂Δ[1] : SSet.{u}) ⟶ (Λ[2,1] : SSet.{u}) :=
  Subcomplex.lift ((∂Δ[1]).ι ≫ phi) (by
    rintro m _ ⟨⟨y, hy⟩, rfl⟩
    rw [← preimage_horn] at hy
    exact hy)

private lemma pb_horn : IsPullback toHorn.{u} (∂Δ[1]).ι (Λ[2,1]).ι phi.{u} := by
  refine IsPullback.mk' (by rfl) (fun {_ _ _} _ h => (cancel_mono _).1 h) ?_
  intro T a b w
  have hb : Subcomplex.range b ≤ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rw [← preimage_horn]
    rintro m _ ⟨x, rfl⟩
    change phi.app m (b.app m x) ∈ (Λ[2,1]).obj m
    have hw : (a.app m x).1 = phi.app m (b.app m x) :=
      congrArg (fun (f : T ⟶ Δ[2]) => f.app m x) w
    rw [← hw]
    exact (a.app m x).2
  refine ⟨Subcomplex.lift b hb, ?_, by simp⟩
  apply (cancel_mono (Λ[2,1]).ι).1
  calc
    (Subcomplex.lift b hb ≫ toHorn) ≫ (Λ[2,1]).ι =
        Subcomplex.lift b hb ≫ ((∂Δ[1]).ι ≫ phi) := Category.assoc _ _ _
    _ = b ≫ phi := by rw [← Category.assoc, Subcomplex.lift_ι]
    _ = a ≫ (Λ[2,1]).ι := w.symm

private abbrev hornOverTriangle :
    Over.mk (Λ[2,1] : (Δ[2] : SSet.{u}).Subcomplex).ι ⟶ Over.mk (𝟙 (Δ[2] : SSet.{u})) :=
  Over.homMk (Λ[2,1]).ι

private noncomputable def edgeBaseChange :
    Over (Δ[2] : SSet.{u}) ⥤ Over (Δ[1] : SSet.{u}) :=
  Over.pullback (C := SSet.{u}) phi.{u}

private lemma missingEdgeFails :
    ¬ anodyneExtensions (edgeBaseChange.{u}.map hornOverTriangle.{u}).left := by
  intro h
  apply not_bound_anodyne
  let projection := pullback.snd (𝟙 (Δ[2] : SSet.{u})) phi.{u}
  have projectionIso : IsIso projection :=
    (IsPullback.of_hasPullback (𝟙 (Δ[2] : SSet.{u})) phi.{u}).isIso_snd_of_isIso
  let pulledBack := (edgeBaseChange.{u}.map hornOverTriangle.{u}).left
  have projectionComp : pulledBack ≫ projection =
      pullback.snd (Λ[2,1] : (Δ[2] : SSet.{u}).Subcomplex).ι phi.{u} :=
    Over.w (edgeBaseChange.{u}.map hornOverTriangle.{u})
  have composite : anodyneExtensions (pulledBack ≫ projection) :=
    anodyneExtensions.comp_mem _ _ h (anodyneExtensions.of_isIso projection)
  have boundaryComposite :
      anodyneExtensions (pb_horn.{u}.isoPullback.hom ≫ pulledBack ≫ projection) :=
    anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) composite
  have boundaryEq : pb_horn.{u}.isoPullback.hom ≫ pulledBack ≫ projection =
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι :=
    (congrArg (fun g => pb_horn.{u}.isoPullback.hom ≫ g) projectionComp).trans
      pb_horn.{u}.isoPullback_hom_snd
  exact boundaryEq ▸ boundaryComposite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438419.main) := by
  intro preservesAnodyne
  exact missingEdgeFails (preservesAnodyne _ _ phi hornOverTriangle
    (anodyneExtensions.horn_ι (1 : Fin 3)))
