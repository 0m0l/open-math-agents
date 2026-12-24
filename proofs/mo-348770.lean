import OMAStatements.S_mo_348770

open OMA.S_mo_348770

namespace OMA.P_mo_348770

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

abbrev R0 := DualNumber (ZMod 2)

noncomputable def epsT : LaurentPolynomial R0 :=
  LaurentPolynomial.C (DualNumber.eps : R0) * LaurentPolynomial.T 1

lemma epsT_mul_epsT : epsT * epsT = 0 := by
  dsimp [epsT]
  have he :
      (LaurentPolynomial.C (DualNumber.eps : R0)) * LaurentPolynomial.C (DualNumber.eps : R0) =
        0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  calc (LaurentPolynomial.C (DualNumber.eps : R0) * LaurentPolynomial.T 1) *
        (LaurentPolynomial.C (DualNumber.eps : R0) * LaurentPolynomial.T 1)
      = (LaurentPolynomial.C (DualNumber.eps : R0) * LaurentPolynomial.C (DualNumber.eps : R0)) *
          (LaurentPolynomial.T 1 * LaurentPolynomial.T 1) := by ring
    _ = 0 := by rw [he, zero_mul]

noncomputable def unitEpsT : Modification R0 where
  val := 1 + epsT
  inv := 1 - epsT
  val_inv := by
    calc (1 + epsT) * (1 - epsT)
        = 1 - epsT * epsT := by ring
      _ = 1 := by rw [epsT_mul_epsT, sub_zero]
  inv_val := by
    calc (1 - epsT) * (1 + epsT)
        = 1 - epsT * epsT := by ring
      _ = 1 := by rw [epsT_mul_epsT, sub_zero]

lemma specialize_unitEpsT : specialize (ZMod 2) 1 = specialize (ZMod 2) unitEpsT := by
  apply Units.ext
  change (AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient (ZMod 2))) 1 =
    (AddMonoidAlgebra.mapRingHom ℤ (dualNumberQuotient (ZMod 2))) (1 + epsT)
  rw [map_add, map_one]
  dsimp [epsT]
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single]
  have h0 : dualNumberQuotient (ZMod 2) (DualNumber.eps : R0) = 0 := DualNumber.fst_eps
  rw [h0, AddMonoidAlgebra.single_zero, add_zero]

lemma coeff_neg_one_toLaurent (q : Polynomial R0) :
    (Polynomial.toLaurent q).coeff (-1 : ℤ) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range q.toFinsupp.coeff (-1 : ℤ) (by
    intro ⟨n, hn⟩
    simp at hn)

lemma restrictOverlap_coeff_one_gen (R : Type) [CommRing R] (s : Γ(projectiveLine R, ⊤)) :
    (restrictOverlap R s).coeff 1 = 0 := by
  letI := projectiveLinePushout R
  have hcond : overlap R = intoInfinityChart R ≫ infinityChart R := pushout.condition
  let q : Polynomial R :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ((infinityChart R).appTop s)
  have hres :
      restrictOverlap R s = LaurentPolynomial.invert (Polynomial.toLaurent q) := by
    have hcomp :
        (overlap R).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom =
          (infinityChart R).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ≫
            CommRingCat.ofHom (Polynomial.toLaurent (R := R)) ≫
            (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.hom := by
      rw [hcond, intoInfinityChart, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      rw [Category.assoc, Category.assoc]
      congr 1
      have htorus :
          (torusInversion R).hom.appTop ≫
              (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom =
            (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom ≫
              (LaurentPolynomial.invert (R := R)).toRingEquiv.toCommRingCatIso.hom := by
        dsimp [torusInversion]
        simp [Scheme.ΓSpecIso_naturality]
        rfl
      have hzero :
          (intoZeroChart R).appTop ≫
              (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).hom =
            (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).hom ≫
              CommRingCat.ofHom (Polynomial.toLaurent (R := R)) := by
        rw [intoZeroChart]
        simp [Scheme.ΓSpecIso_naturality]
      rw [htorus, ← Category.assoc, hzero, Category.assoc]
    change ((overlap R).appTop ≫ (Scheme.ΓSpecIso _).hom) s = _
    rw [hcomp]
    rfl
  rw [hres, LaurentPolynomial.invert_apply]
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range q.toFinsupp.coeff (-1 : ℤ) (by
    intro ⟨n, hn⟩
    simp at hn)

end OMA.P_mo_348770

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348770.main) := by
  intro h
  have hiso := h (ZMod 2) 1 OMA.P_mo_348770.unitEpsT OMA.P_mo_348770.specialize_unitEpsT
  rcases hiso with ⟨v, hv⟩
  have hval :
      restrictOverlap OMA.P_mo_348770.R0 (globalMultiplier v) = 1 + OMA.P_mo_348770.epsT := by
    simpa [OMA.P_mo_348770.unitEpsT] using hv
  have h0 := OMA.P_mo_348770.restrictOverlap_coeff_one_gen OMA.P_mo_348770.R0 (globalMultiplier v)
  rw [hval] at h0
  have hcoeff : (1 + OMA.P_mo_348770.epsT).coeff 1 = (DualNumber.eps : OMA.P_mo_348770.R0) := by
    dsimp [OMA.P_mo_348770.epsT]
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    change (1 : LaurentPolynomial OMA.P_mo_348770.R0).coeff 1 +
        (AddMonoidAlgebra.single (1 : ℤ) (DualNumber.eps : OMA.P_mo_348770.R0)).coeff 1 =
      DualNumber.eps
    have h1 : (1 : LaurentPolynomial OMA.P_mo_348770.R0).coeff 1 = 0 := by
      change (LaurentPolynomial.C (1 : OMA.P_mo_348770.R0)).coeff 1 = 0
      rw [LaurentPolynomial.C_apply]
      norm_num
    rw [h1, zero_add, AddMonoidAlgebra.coeff_single_apply, if_pos rfl]
  rw [hcoeff] at h0
  have h10 : (1 : ZMod 2) = 0 := by
    simpa [DualNumber.snd_eps] using congr_arg TrivSqZeroExt.snd h0
  exact one_ne_zero h10
