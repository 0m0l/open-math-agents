import OMAStatements.S_mo_434379

open OMA.S_mo_434379

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_434379.main := by
  intro T _ _ _ _ _ _ _ A B C D f' g' g f w
  obtain ⟨k, rfl⟩ : ∃ k, g' = -k := ⟨-g', (neg_neg _).symm⟩
  have sq : CommSq f' k g (-f) := ⟨by simp [w]⟩
  have hp : IsPushout f' (-k) g f ↔ IsPushout f' k g (-f) := by
    constructor <;> intro h <;>
      exact h.of_iso (Iso.refl _) (Iso.refl _) ((-1 : ℤˣ) • Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp)
  constructor
  · intro hT
    obtain ⟨e, he1, he2⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT rfl
    let S := (ShortComplex.Splitting.ofHasBinaryBiproduct A D).ofIso
      (ShortComplex.isoMk (S₂ := sq.shortComplex) (Iso.refl _) e.symm (Iso.refl _)
        ((Category.id_comp _).trans (e.eq_comp_inv.2 he1))
        ((e.inv_comp_eq.2 he2).trans (Category.comp_id _).symm))
    refine ⟨hp.2 (.of_isColimit' sq (sq.isColimitEquivIsColimitCokernelCofork.symm S.gIsCokernel)),
      biprod.inl ≫ e.hom ≫ biprod.fst, biprod.inr ≫ e.hom ≫ biprod.fst, ?_⟩
    have h : biprod.lift f' (-k) ≫ e.hom ≫ biprod.fst = 𝟙 A :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ biprod.fst) he1).trans biprod.inl_fst)
    rwa [biprod.lift_eq, Preadditive.add_comp, Category.assoc, Category.assoc] at h
  · rintro ⟨hpo, r, s, hrs⟩
    have hc := (hp.1 hpo).isColimitCokernelCofork
    have : Epi sq.shortComplex.g := epi_of_isColimit_cofork hc
    have hr : sq.shortComplex.f ≫ biprod.desc r s = 𝟙 A := (biprod.lift_desc ..).trans hrs
    have hz : sq.shortComplex.f ≫ (𝟙 _ - biprod.desc r s ≫ sq.shortComplex.f) = 0 :=
      (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ((Category.comp_id _).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans (Category.id_comp _))).symm))
    have hs : sq.shortComplex.g ≫ hc.desc (CokernelCofork.ofπ _ hz) = _ :=
      Cofork.IsColimit.π_desc hc
    let S : sq.shortComplex.Splitting :=
      { r := biprod.desc r s
        s := hc.desc (CokernelCofork.ofπ _ hz)
        f_r := hr
        s_g := by
          refine (cancel_epi sq.shortComplex.g).1 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans ?_))
          exact (Preadditive.sub_comp _ _ _).trans (by
            erw [Category.assoc, sq.shortComplex.zero, comp_zero, sub_zero]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
        id := (congrArg _ hs).trans (add_sub_cancel _ _) }
    refine isomorphic_distinguished _ (binaryBiproductTriangle_distinguished A D) _
      (Triangle.isoMk _ _ (Iso.refl _) S.isoBinaryBiproduct (Iso.refl _) ?_
        ?_ ?_)
    · apply biprod.hom_ext <;> erw [Category.assoc]
      · erw [biprod.lift_fst, Category.id_comp, biprod.inl_fst]; exact S.f_r
      · erw [biprod.lift_snd, Category.id_comp, biprod.inl_snd]; exact sq.shortComplex.zero
    · exact (Category.comp_id _).trans (biprod.lift_snd _ _).symm
    · exact zero_comp.trans comp_zero.symm
