-- Credit: @zhibuzhibu
import OMAStatements.S_mo_319153

open CategoryTheory CategoryTheory.Limits

namespace OMA.Work

noncomputable section

abbrev LeftHalf := Set.Icc (0 : ℝ) (1 / 2)
abbrev RightHalf := Set.Icc (1 / 2 : ℝ) 1

abbrev B : TopCat.{0} := TopCat.of (LeftHalf ⊕ RightHalf)
abbrev Q : TopCat.{0} := TopCat.of unitInterval

def π : B ⟶ Q :=
  TopCat.ofHom
    { toFun := Sum.elim
        (fun x : LeftHalf =>
          ⟨x.1, x.2.1, le_trans x.2.2 (by norm_num)⟩)
        (fun x : RightHalf =>
          ⟨x.1, le_trans (by norm_num) x.2.1, x.2.2⟩)
      continuous_toFun := by
        apply Continuous.sumElim
        · exact continuous_subtype_val.subtype_mk _
        · exact continuous_subtype_val.subtype_mk _ }

theorem π_surjective : Function.Surjective (π : B → Q) := by
  intro x
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · exact ⟨Sum.inl ⟨x.1, x.2.1, hx⟩, rfl⟩
  · exact
      ⟨Sum.inr ⟨x.1, le_of_lt (lt_of_not_ge hx), x.2.2⟩, rfl⟩

theorem π_isQuotientMap : Topology.IsQuotientMap (π : B → Q) :=
  Topology.IsQuotientMap.of_surjective_continuous
    π_surjective π.hom.continuous

abbrev A : TopCat.{0} :=
  TopCat.of { p : B × B // π p.1 = π p.2 }

def f : A ⟶ B :=
  TopCat.ofHom
    { toFun := fun x => x.1.1
      continuous_toFun := continuous_fst.comp continuous_subtype_val }

def g : A ⟶ B :=
  TopCat.ofHom
    { toFun := fun x => x.1.2
      continuous_toFun := continuous_snd.comp continuous_subtype_val }

def diagonal : B ⟶ A :=
  TopCat.ofHom
    { toFun := fun x => ⟨(x, x), rfl⟩
      continuous_toFun :=
        (continuous_id.prodMk continuous_id).subtype_mk _ }

theorem reflexive : IsReflexivePair f g := by
  refine IsReflexivePair.mk' diagonal ?_ ?_
  · apply TopCat.ext
    intro x
    rfl
  · apply TopCat.ext
    intro x
    rfl

theorem relation_condition : f ≫ π = g ≫ π := by
  apply TopCat.ext
  intro x
  exact x.2

def quotientIsColimit :
    IsColimit (Cofork.ofπ π relation_condition) := by
  refine Cofork.IsColimit.mk' _ ?_
  intro c
  have hc :
      Function.FactorsThrough (c.π : B → c.pt) (π : B → Q) := by
    intro x y hxy
    exact ConcreteCategory.congr_hom c.condition
      (⟨(x, y), hxy⟩ : A)
  let d : Q ⟶ c.pt :=
    TopCat.ofHom (π_isQuotientMap.lift c.π.hom hc)
  have hd : π ≫ d = c.π := by
    apply TopCat.hom_ext
    exact π_isQuotientMap.lift_comp c.π.hom hc
  refine ⟨d, hd, ?_⟩
  intro m hm
  apply TopCat.ext
  intro x
  obtain ⟨b, rfl⟩ := π_surjective x
  exact (ConcreteCategory.congr_hom hm b).trans
    (ConcreteCategory.congr_hom hd b).symm

theorem tag_zero (b : B) (hb : π b = 0) :
    b.isLeft = true := by
  cases b with
  | inl x =>
      rfl
  | inr x =>
      have hx :=
        congrArg (fun t : unitInterval => (t : ℝ)) hb
      change (x : ℝ) = 0 at hx
      have hbound := x.property.1
      norm_num [hx] at hbound

theorem tag_one (b : B) (hb : π b = 1) :
    b.isLeft = false := by
  cases b with
  | inl x =>
      have hx :=
        congrArg (fun t : unitInterval => (t : ℝ)) hb
      change (x : ℝ) = 1 at hx
      have hbound := x.property.2
      norm_num [hx] at hbound
  | inr x =>
      rfl

theorem no_section (s : C(unitInterval, B))
    (hs : ∀ t : unitInterval, π (s t) = t) : False := by
  have htag :
      (s (0 : unitInterval)).isLeft =
        (s (1 : unitInterval)).isLeft :=
    TotallyDisconnectedSpace.eq_of_continuous
      (fun t : unitInterval => (s t).isLeft)
      (continuous_isLeft.comp s.continuous) 0 1
  have hzero := tag_zero (s 0) (hs 0)
  have hone := tag_one (s 1) (hs 1)
  rw [hzero, hone] at htag
  cases htag

abbrev degreeOne : SimplexCategoryᵒᵖ :=
  Opposite.op (SimplexCategory.mk 1)

abbrev singularOne : TopCat.{0} ⥤ Type 0 :=
  TopCat.toSSet ⋙
    (evaluation SimplexCategoryᵒᵖ (Type 0)).obj degreeOne

theorem singularOne_not_surjective :
    ¬ Function.Surjective (singularOne.map π) := by
  intro h
  let e : ↥(stdSimplex ℝ (Fin 2)) ≃ₜ unitInterval :=
    stdSimplexHomeomorphUnitInterval
  let γ : C(↥(stdSimplex ℝ (Fin 2)), Q) :=
    ⟨e, e.continuous_toFun⟩
  obtain ⟨σ, hσ⟩ :=
    h ((TopCat.toSSetObjEquiv Q degreeOne).symm γ)
  let ℓ : C(↥(stdSimplex ℝ (Fin 2)), B) :=
    TopCat.toSSetObjEquiv B degreeOne σ
  have hℓ :
      ∀ x : ↥(stdSimplex ℝ (Fin 2)), π (ℓ x) = γ x := by
    intro x
    calc
      π (ℓ x) =
          (TopCat.toSSetObjEquiv Q degreeOne
            (singularOne.map π σ)) x := rfl
      _ = γ x := by
        rw [hσ, Equiv.apply_symm_apply]
  apply no_section (ℓ.comp ⟨e.symm, e.continuous_invFun⟩)
  intro t
  change π (ℓ (e.symm t)) = t
  exact (hℓ (e.symm t)).trans (e.apply_symm_apply t)

theorem not_preserved :
    ¬ PreservesColimit (parallelPair f g) TopCat.toSSet := by
  intro h
  let : PreservesColimit (parallelPair f g) TopCat.toSSet := h
  have hcolim :=
    isColimitCoforkMapOfIsColimit singularOne
      relation_condition quotientIsColimit
  have hepi : Epi (singularOne.map π) :=
    epi_of_isColimit_cofork hcolim
  exact singularOne_not_surjective
    ((CategoryTheory.epi_iff_surjective (singularOne.map π)).mp hepi)

end

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319153.main) := by
  intro h
  exact OMA.Work.not_preserved
    (h OMA.Work.A OMA.Work.B OMA.Work.f OMA.Work.g OMA.Work.reflexive)
