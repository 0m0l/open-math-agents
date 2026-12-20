import OMAStatements.S_mo_348770

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial
open scoped DualNumber

namespace OMA.S_mo_348770

variable (R : Type) [CommRing R]

private lemma overlap_eq :
    overlap R = intoInfinityChart R ≫ infinityChart R := by
  let inst := projectiveLinePushout R
  exact pushout.condition

private lemma restrictAffine_comp {X : Scheme} {A B : CommRingCat}
    (f : Spec A ⟶ X) (g : A ⟶ B) :
    (Spec.map g ≫ f).appTop ≫ (Scheme.ΓSpecIso B).hom =
      f.appTop ≫ (Scheme.ΓSpecIso A).hom ≫ g := by
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]

private lemma restrictOverlap_factor :
    restrictOverlap R = (zeroChart R).appTop ≫ (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom Polynomial.toLaurent := by
  exact restrictAffine_comp _ _

private lemma restrictOverlap_factor_infinity :
    restrictOverlap R = (infinityChart R).appTop ≫ (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom Polynomial.toLaurent ≫
      (invert (R := R)).toRingEquiv.toCommRingCatIso.hom := by
  unfold restrictOverlap
  rw [overlap_eq]
  have h : intoInfinityChart R = Spec.map (CommRingCat.ofHom Polynomial.toLaurent ≫
      (invert (R := R)).toRingEquiv.toCommRingCatIso.hom) := by
    rw [Spec.map_comp]
    rfl
  rw [h, restrictAffine_comp]

private lemma chartSections_ext {s t : Γ(projectiveLine R, ⊤)}
    (hzero : (zeroChart R).appTop s = (zeroChart R).appTop t)
    (hinfinity : (infinityChart R).appTop s = (infinityChart R).appTop t) : s = t := by
  let inst := projectiveLinePushout R
  let e := AffineSpace.toSpecMvPolyIntEquiv (Fin 1) (X := projectiveLine R)
  have h : e.symm (fun _ => s) = e.symm (fun _ => t) := by
    apply pushout.hom_ext
    · change zeroChart R ≫ e.symm (fun _ => s) = zeroChart R ≫ e.symm (fun _ => t)
      apply (AffineSpace.toSpecMvPolyIntEquiv (Fin 1)).injective
      funext i
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp]
      change (zeroChart R).appTop (e (e.symm _) i) = (zeroChart R).appTop (e (e.symm _) i)
      simpa only [Equiv.apply_symm_apply] using hzero
    · change infinityChart R ≫ e.symm (fun _ => s) = infinityChart R ≫ e.symm (fun _ => t)
      apply (AffineSpace.toSpecMvPolyIntEquiv (Fin 1)).injective
      funext i
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp]
      change (infinityChart R).appTop (e (e.symm _) i) =
        (infinityChart R).appTop (e (e.symm _) i)
      simpa only [Equiv.apply_symm_apply] using hinfinity
  simpa only [Equiv.apply_symm_apply] using congrArg (fun f => e f 0) h

private lemma restrictOverlap_injective : Function.Injective (restrictOverlap R) := by
  intro s t h
  apply chartSections_ext R
  · apply (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
    apply Polynomial.toLaurent_injective
    rw [restrictOverlap_factor] at h
    exact h
  · apply (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.injective
    apply Polynomial.toLaurent_injective
    apply (invert (R := R)).injective
    rw [restrictOverlap_factor_infinity] at h
    exact h

private lemma coeff_toLaurent_neg (p : Polynomial R) {n : ℤ} (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨i, hi⟩
  change (i : ℤ) = n at hi
  omega

private lemma restrictOverlap_constant (s : Γ(projectiveLine R, ⊤)) :
    ∃ c : R, restrictOverlap R s = LaurentPolynomial.C c := by
  let p : Polynomial R := (Scheme.ΓSpecIso _).hom ((zeroChart R).appTop s)
  let q : Polynomial R := (Scheme.ΓSpecIso _).hom ((infinityChart R).appTop s)
  have hp : restrictOverlap R s = p.toLaurent := by
    rw [restrictOverlap_factor]
    rfl
  have hq : restrictOverlap R s = invert q.toLaurent := by
    rw [restrictOverlap_factor_infinity]
    rfl
  refine ⟨p.coeff 0, ?_⟩
  refine LaurentPolynomial.ext (p := restrictOverlap R s) fun n => ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [hp, coeff_toLaurent_neg R p hn, C_apply, if_neg hn.ne]
  · rw [hp, coeff_toLaurent, C_apply, if_pos rfl]
    change Finsupp.mapDomain ((↑) : ℕ → ℤ) p.toFinsupp.coeff (↑(0 : ℕ)) = p.coeff 0
    rw [Finsupp.mapDomain_apply Nat.cast_injective]
    rfl
  · rw [hq, invert_apply, coeff_toLaurent_neg R q (by omega), C_apply, if_neg hn.ne']

private noncomputable def constantFunction : R →+* Γ(projectiveLine R, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ (projectiveLineProjection R).appTop).hom

private lemma constantFunction_restrict (r : R) :
    restrictOverlap R (constantFunction R r) = LaurentPolynomial.C r := by
  let inst := projectiveLinePushout R
  have hchart : zeroChart R ≫ projectiveLineProjection R = chartProjection R :=
    pushout.inl_desc _ _ _
  have hoverlap : overlap R ≫ projectiveLineProjection R =
      Spec.map (CommRingCat.ofHom LaurentPolynomial.C) := by
    change (intoZeroChart R ≫ zeroChart R) ≫ _ = _
    rw [Category.assoc, hchart, intoZeroChart, chartProjection, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext Polynomial.toLaurent_C
  have hres : (projectiveLineProjection R).appTop ≫ restrictOverlap R =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom LaurentPolynomial.C := by
    rw [restrictOverlap, ← Category.assoc, ← Scheme.Hom.comp_appTop, hoverlap,
      Scheme.ΓSpecIso_naturality]
  change (((Scheme.ΓSpecIso _).inv ≫ (projectiveLineProjection R).appTop) ≫ restrictOverlap R) r = _
  rw [Category.assoc, hres, Iso.inv_hom_id_assoc]
  rfl

/-- The projection identifies the base ring with the global functions on the projective line. -/
noncomputable def projectiveLineGlobalSections : R ≃+* Γ(projectiveLine R, ⊤) := by
  refine RingEquiv.ofBijective (constantFunction R) ⟨?_, ?_⟩
  · intro a b h
    have he := congrArg (fun s => restrictOverlap R s) h
    rw [constantFunction_restrict, constantFunction_restrict] at he
    have hc := congrArg (fun f : LaurentPolynomial R => f.coeff 0) he
    simpa only [C_apply, eq_self, if_true] using hc
  · intro s
    obtain ⟨c, hc⟩ := restrictOverlap_constant R s
    exact ⟨c, restrictOverlap_injective R ((constantFunction_restrict R c).trans hc.symm)⟩

private noncomputable def correction : LaurentPolynomial (DualNumber R) :=
  .single 1 ε + .single (-1) ε

private lemma correction_sq : correction R ^ 2 = 0 := by
  rw [pow_two]
  simp only [correction, add_mul, mul_add, AddMonoidAlgebra.single_mul_single,
    DualNumber.eps_mul_eps, AddMonoidAlgebra.single_zero, add_zero]

private noncomputable def liftedModification : Modification (DualNumber R) :=
  (IsNilpotent.isUnit_one_add ⟨2, correction_sq R⟩).unit

private lemma liftedModification_val :
    (liftedModification R : LaurentPolynomial (DualNumber R)) = 1 + correction R :=
  IsUnit.unit_spec _

private lemma specialize_liftedModification : specialize R (liftedModification R) = 1 := by
  apply Units.ext
  change AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient R)
    (liftedModification R : LaurentPolynomial (DualNumber R)) = 1
  rw [liftedModification_val]
  simp only [dualNumberQuotient, correction, map_add, map_one,
    AddMonoidAlgebra.mapRingHom_single, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, TrivSqZeroExt.fstHom_apply, DualNumber.fst_eps,
    AddMonoidAlgebra.single_zero, add_zero]

private lemma coeff_liftedModification :
    (liftedModification R : LaurentPolynomial (DualNumber R)).coeff (-1) = ε := by
  rw [liftedModification_val]
  simp only [correction, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  norm_num

private lemma modifications_not_isomorphic [Nontrivial R] :
    ¬ Isomorphic (DualNumber R) 1 (liftedModification R) := by
  rintro ⟨v, hv⟩
  let e := projectiveLineGlobalSections (DualNumber R)
  let c := e.symm (globalMultiplier v)
  have hc : restrictOverlap (DualNumber R) (globalMultiplier v) = LaurentPolynomial.C c := by
    have he : constantFunction (DualNumber R) c = globalMultiplier v := e.apply_symm_apply _
    rw [← he, constantFunction_restrict]
  rw [Units.val_one, mul_one, hc] at hv
  have hcoeff := congrArg (fun f : LaurentPolynomial (DualNumber R) => f.coeff (-1)) hv
  rw [coeff_liftedModification, C_apply, if_neg (by decide : (-1 : ℤ) ≠ 0)] at hcoeff
  have h := congrArg (fun a : DualNumber R => a.snd) hcoeff
  simp at h

/-- The nonisomorphic lifts exist over the dual numbers of every nontrivial base ring. -/
lemma dualNumbersCounterexample [Nontrivial R] :
    ∃ b : Modification (DualNumber R),
      specialize R 1 = specialize R b ∧ ¬ Isomorphic (DualNumber R) 1 b :=
  ⟨liftedModification R, by rw [map_one, specialize_liftedModification],
    modifications_not_isomorphic R⟩

end OMA.S_mo_348770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348770.main) := by
  open OMA.S_mo_348770 in
  intro h
  obtain ⟨b, hspecialize, hnot⟩ := dualNumbersCounterexample (ZMod 3)
  exact hnot (h (ZMod 3) 1 b hspecialize)
