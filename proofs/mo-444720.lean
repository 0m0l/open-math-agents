import OMAStatements.S_mo_444720

namespace OMA.S_mo_444720

open scoped TensorProduct
open Ideal.Quotient

noncomputable section

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → Type*} [∀ i, Finite (σ i)]

private abbrev constantsPi : CoeffPi k K (ι := ι) →ₐ[k] SeriesTensorPi k K σ :=
  tensorConstants k K σ

/-- Evaluation of coefficient-tensor polynomials inside the algebraic tensor product. -/
private abbrev toTensorPi : PolysPi k K σ →+* SeriesTensorPi k K σ :=
  tensorPolynomial k K σ

/-- The coefficient field embedded at one tensor factor. -/
private abbrev coeffEmbed (i : ι) : K →ₐ[k] CoeffPi k K (ι := ι) :=
  (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : ι => K) i)

/-- One power-series factor, embedded in power series over the tensor-power coefficients. -/
private def seriesFactor (i : ι) :
    MvPowerSeries (σ i) K →ₐ[k] MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)) :=
  ((MvPowerSeries.rename (Sigma.mk i : σ i → VarPi σ)).restrictScalars k).comp
    (MvPowerSeries.mapAlgHom (coeffEmbed (k := k) (K := K) (ι := ι) i))

/-- Multiplication of the separate factor images in power series over the coefficient tensor. -/
private def seriesMultilinear :
    MultilinearMap k (fun i => MvPowerSeries (σ i) K)
      (MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι))) :=
  (MultilinearMap.mkPiAlgebra k ι (MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)))).compLinearMap
    (fun i => (seriesFactor (k := k) (K := K) i).toLinearMap)

/-- The canonical comparison map from the algebraic tensor product to power series
over the tensor power of the coefficient field. -/
private def toSeriesPi :
    SeriesTensorPi k K σ →ₐ[k] MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)) :=
  PiTensorProduct.liftAlgHom (seriesMultilinear (k := k) (K := K) (σ := σ))
    (by simp [seriesMultilinear])
    (by
      intro x y
      simp only [seriesMultilinear, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply]
      change (∏ i, seriesFactor (k := k) (K := K) i ((x * y) i)) =
        (∏ i, seriesFactor (k := k) (K := K) i (x i)) *
          ∏ i, seriesFactor (k := k) (K := K) i (y i)
      simp_rw [Pi.mul_apply, map_mul]
      exact Finset.prod_mul_distrib (s := Finset.univ)
        (f := fun i => seriesFactor (k := k) (K := K) i (x i))
        (g := fun i => seriesFactor (k := k) (K := K) i (y i)))

private lemma constantsPi_single (i : ι) (a : K) :
    (constantsPi (k := k) (K := K) (σ := σ)) ((coeffEmbed (k := k) (K := K) (ι := ι) i) a) =
      coeffFactor k K σ i a := by
  classical
  rw [coeffEmbed, PiTensorProduct.singleAlgHom_apply]
  simp only [constantsPi, tensorConstants, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    coeffMultilinear, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  change (∏ j, coeffFactor k K σ j ((MonoidHom.mulSingle (fun _ : ι => K) i) a j)) =
    coeffFactor k K σ i a
  refine (Finset.prod_eq_single_of_mem (s := Finset.univ)
    (f := fun j => coeffFactor k K σ j ((MonoidHom.mulSingle (fun _ : ι => K) i) a j))
    i (Finset.mem_univ i) ?_).trans ?_
  · intro j _ hji
    simp [hji]
  · simp

private lemma seriesFactor_constants (i : ι) (a : K) :
    seriesFactor (k := k) (K := K) (σ := σ) i (algebraMap K (MvPowerSeries (σ i) K) a) =
      MvPowerSeries.C ((coeffEmbed (k := k) (K := K) (ι := ι) i) a) := by
  simp [seriesFactor, MvPowerSeries.algebraMap_apply, MvPowerSeries.mapAlgHom_apply]

private lemma toSeriesPi_single (i : ι) (f : MvPowerSeries (σ i) K) :
    (toSeriesPi (k := k) (K := K) (σ := σ)) ((PiTensorProduct.singleAlgHom (R := k)
      (A := fun j : ι => MvPowerSeries (σ j) K) i) f) =
      seriesFactor (k := k) (K := K) (σ := σ) i f := by
  classical
  rw [PiTensorProduct.singleAlgHom_apply]
  simp only [toSeriesPi, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    seriesMultilinear, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  change (∏ j, seriesFactor (k := k) (K := K) (σ := σ) j
      ((MonoidHom.mulSingle (fun j : ι => MvPowerSeries (σ j) K) i) f j)) =
    seriesFactor (k := k) (K := K) (σ := σ) i f
  refine (Finset.prod_eq_single_of_mem (s := Finset.univ)
    (f := fun j => seriesFactor (k := k) (K := K) (σ := σ) j
      ((MonoidHom.mulSingle (fun j : ι => MvPowerSeries (σ j) K) i) f j)) i (Finset.mem_univ i) ?_).trans ?_
  · intro j _ hji
    simp [hji]
  · simp

private lemma series_constants :
    (toSeriesPi (k := k) (K := K) (σ := σ)).comp
      (constantsPi (k := k) (K := K) (σ := σ)) =
      (IsScalarTower.toAlgHom k (CoeffPi k K (ι := ι))
        (MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)))) := by
  classical
  apply PiTensorProduct.algHom_ext
  intro i
  apply AlgHom.ext
  intro a
  change (toSeriesPi (k := k) (K := K) (σ := σ))
    ((constantsPi (k := k) (K := K) (σ := σ)) ((coeffEmbed (k := k) (K := K) (ι := ι) i) a)) =
      algebraMap _ _ ((coeffEmbed (k := k) (K := K) (ι := ι) i) a)
  rw [constantsPi_single]
  change (toSeriesPi (k := k) (K := K) (σ := σ)) ((PiTensorProduct.singleAlgHom (R := k)
    (A := fun j : ι => MvPowerSeries (σ j) K) i)
    (algebraMap K (MvPowerSeries (σ i) K) a)) = _
  rw [toSeriesPi_single, seriesFactor_constants]
  simp [MvPowerSeries.algebraMap_apply]

private lemma seriesFactor_variable (i : ι) (v : σ i) :
    seriesFactor (k := k) (K := K) (σ := σ) i (MvPowerSeries.X v) =
      MvPowerSeries.X (⟨i, v⟩ : VarPi σ) := by
  simp [seriesFactor, MvPowerSeries.mapAlgHom_apply]

private lemma series_variable (x : VarPi σ) :
    (toSeriesPi (k := k) (K := K) (σ := σ)) (tensorVariablePi k K σ x) = MvPowerSeries.X x := by
  rcases x with ⟨i, v⟩
  rw [tensorVariablePi, toSeriesPi_single, seriesFactor_variable]

private lemma series_polynomial (a : PolysPi k K σ) :
    (toSeriesPi (k := k) (K := K) (σ := σ)) (toTensorPi a) =
      (a : MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι))) := by
  induction a using MvPolynomial.induction_on with
  | C a =>
      have h := congrArg (fun φ : CoeffPi k K (ι := ι) →ₐ[k]
          MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)) => φ a) series_constants
      simpa [toTensorPi, tensorPolynomial, MvPowerSeries.algebraMap_apply] using h
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
      rw [map_mul, map_mul, MvPolynomial.coe_mul, ha]
      congr 1
      simpa [toTensorPi, tensorPolynomial] using series_variable (k := k) (K := K) (σ := σ) i

private lemma map_zeroSectionPi :
    (zeroSectionPi k K σ).map toTensorPi = tensorIdealPi k K σ := by
  rw [zeroSectionPi, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp [Function.comp_def, toTensorPi, tensorPolynomial]

private lemma tail_mem {α A : Type*} [Finite α] [CommRing A]
    (n : ℕ) (f : MvPowerSeries α A) :
    f - (MvPowerSeries.truncTotal n f : MvPowerSeries α A) ∈
      (Ideal.span (Set.range MvPowerSeries.X)) ^ n := by
  let I := MvPolynomial.idealOfVars α A
  let e := MvPowerSeries.toAdicCompletionAlgEquiv α A
  have hI : Ideal.map e.toRingEquiv.toRingHom (Ideal.span (Set.range MvPowerSeries.X)) =
      I.map (algebraMap (MvPolynomial α A) (AdicCompletion I (MvPolynomial α A))) := by
    change Ideal.map _ (Ideal.span _) = Ideal.map _ (Ideal.span (Set.range MvPolynomial.X))
    simp_rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [e, I, AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X,
      MvPowerSeries.toAdicCompletion_coe]
  apply (Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)).mp
  change e (f - _) ∈ Ideal.map e.toRingEquiv.toRingHom _
  rw [Ideal.map_pow, hI, ← Ideal.map_pow]
  have h : (I ^ n • (⊤ : Submodule (MvPolynomial α A)
      (AdicCompletion I (MvPolynomial α A)))) = (AdicCompletion.eval I (MvPolynomial α A) n).ker :=
    AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg α A)
  rw [Ideal.smul_top_eq_map] at h
  change e (f - _) ∈ ((I ^ n).map (algebraMap _ _)).restrictScalars (MvPolynomial α A)
  rw [h, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
  change (e f).val n = (e (MvPowerSeries.truncTotal n f)).val n
  change (MvPowerSeries.toAdicCompletion α A f).val n =
    (MvPowerSeries.toAdicCompletion α A (MvPowerSeries.truncTotal n f)).val n
  rw [MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal, MvPowerSeries.toAdicCompletion_coe]
  rfl

private lemma approximate {α A B : Type*} [Finite α] [CommRing A] [CommRing B]
    (g : MvPowerSeries α A →+* B) (J : Ideal B)
    (h : ∀ i, g (MvPowerSeries.X i) ∈ J)
    (n : ℕ) (f : MvPowerSeries α A) :
    mk (J ^ n) (g f) = mk (J ^ n) (g (MvPowerSeries.truncTotal n f)) := by
  rw [Ideal.Quotient.eq, ← map_sub]
  have hJ : (Ideal.span (Set.range MvPowerSeries.X)).map g ≤ J := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h i
  apply (pow_le_pow_left' hJ n)
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem g (tail_mem n f)

/-- The embedding of one power-series algebra as a tensor factor. -/
private abbrev seriesSingle (i : ι) :
    MvPowerSeries (σ i) K →ₐ[k] SeriesTensorPi k K σ :=
  PiTensorProduct.singleAlgHom (R := k)
    (A := fun j : ι => MvPowerSeries (σ j) K) i

/-- Polynomials of one factor, with coefficients and variables embedded in the
full coefficient-tensor polynomial ring. -/
private def polSingle (i : ι) : MvPolynomial (σ i) K →+* PolysPi k K σ :=
  (MvPolynomial.rename (Sigma.mk i : σ i → VarPi σ)).toRingHom.comp
    (MvPolynomial.map (coeffEmbed (k := k) (K := K) (ι := ι) i).toRingHom)

private lemma polSingle_apply (i : ι) (a : MvPolynomial (σ i) K) :
    (toTensorPi (k := k) (K := K) (σ := σ)) ((polSingle (k := k) (K := K) (σ := σ) i) a) =
      (seriesSingle (k := k) (K := K) (σ := σ) i) (a : MvPowerSeries (σ i) K) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
      rw [show (polSingle (k := k) (K := K) (σ := σ) i) (MvPolynomial.C c) =
        MvPolynomial.C ((coeffEmbed (k := k) (K := K) (ι := ι) i) c) by simp [polSingle]]
      rw [show (toTensorPi (k := k) (K := K) (σ := σ))
        (MvPolynomial.C ((coeffEmbed (k := k) (K := K) (ι := ι) i) c)) =
        (constantsPi (k := k) (K := K) (σ := σ)) ((coeffEmbed (k := k) (K := K) (ι := ι) i) c) by
        simp [toTensorPi, tensorPolynomial]]
      rw [constantsPi_single]
      simp [coeffFactor, seriesSingle, MvPowerSeries.algebraMap_apply]
  | add a b ha hb =>
      rw [map_add, map_add, ha, hb, MvPolynomial.coe_add, map_add]
  | mul_X a v ha =>
      rw [map_mul, map_mul, ha, MvPolynomial.coe_mul, map_mul]
      congr 1
      simp [polSingle, toTensorPi, tensorPolynomial, tensorVariablePi, seriesSingle]

private lemma tprod_eq_prod_single (f : ∀ i, MvPowerSeries (σ i) K) :
    PiTensorProduct.tprod k f = ∏ i, seriesSingle (k := k) (K := K) (σ := σ) i (f i) := by
  classical
  rw [← Finset.univ_prod_mulSingle f, PiTensorProduct.tprod_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [seriesSingle]

private lemma pure_polynomial_approx (n : ℕ) (f : ∀ i, MvPowerSeries (σ i) K) :
    ∃ a : PolysPi k K σ,
      mk (tensorIdealPi k K σ ^ n) ((toTensorPi (k := k) (K := K) (σ := σ)) a) =
        mk (tensorIdealPi k K σ ^ n) (PiTensorProduct.tprod k f) := by
  let J := tensorIdealPi k K σ
  refine ⟨∏ i, (polSingle (k := k) (K := K) (σ := σ) i) (MvPowerSeries.truncTotal n (f i)), ?_⟩
  calc
    mk (J ^ n) ((toTensorPi (k := k) (K := K) (σ := σ))
        (∏ i, (polSingle (k := k) (K := K) (σ := σ) i) (MvPowerSeries.truncTotal n (f i))))
        = ∏ i, mk (J ^ n) ((toTensorPi (k := k) (K := K) (σ := σ))
          ((polSingle (k := k) (K := K) (σ := σ) i) (MvPowerSeries.truncTotal n (f i)))) := by
          simp
    _ = ∏ i, mk (J ^ n) (seriesSingle (k := k) (K := K) (σ := σ) i (f i)) := by
          apply Finset.prod_congr rfl
          intro i _
          have happrox := approximate ((seriesSingle (k := k) (K := K) (σ := σ) i).toRingHom) J
            (fun v : σ i => Ideal.subset_span ⟨⟨i, v⟩, rfl⟩) n (f i)
          have hpoly := polSingle_apply (k := k) (K := K) (σ := σ) i
            (MvPowerSeries.truncTotal n (f i))
          rw [hpoly]
          exact happrox.symm
    _ = mk (J ^ n) (∏ i, seriesSingle (k := k) (K := K) (σ := σ) i (f i)) := by simp
    _ = mk (J ^ n) (PiTensorProduct.tprod k f) := by rw [tprod_eq_prod_single]

private lemma polynomial_approx [Nonempty ι] (n : ℕ) (t : SeriesTensorPi k K σ) :
    ∃ a : PolysPi k K σ,
      mk (tensorIdealPi k K σ ^ n) (toTensorPi a) = mk (tensorIdealPi k K σ ^ n) t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r f =>
      let i0 : ι := Classical.choice (inferInstance : Nonempty ι)
      have habs : r • PiTensorProduct.tprod k f =
          PiTensorProduct.tprod k (Function.update f i0 (r • f i0)) := by
        rw [MultilinearMap.map_update_smul]
        simp
      rw [habs]
      exact pure_polynomial_approx n (Function.update f i0 (r • f i0))
  | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp only [map_add, ha, hb]⟩

variable [Nonempty ι]

private def stageMap (n : ℕ) :
    (PolysPi k K σ ⧸ zeroSectionPi k K σ ^ n) →+*
      (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) :=
  Ideal.quotientMap _ (toTensorPi (k := k) (K := K) (σ := σ)) (by
    rw [← map_zeroSectionPi, ← Ideal.map_pow]
    exact Ideal.le_comap_map)

private lemma stageMap_mk (n : ℕ) (a : PolysPi k K σ) :
    stageMap (k := k) (K := K) (σ := σ) n (mk _ a) =
      mk _ ((toTensorPi (k := k) (K := K) (σ := σ)) a) :=
  Ideal.quotientMap_mk

private def stageEquiv (n : ℕ) :
    (PolysPi k K σ ⧸ zeroSectionPi k K σ ^ n) ≃+*
      (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) := by
  let I := zeroSectionPi k K σ
  let J := tensorIdealPi k K σ
  let h : SeriesTensorPi k K σ →+* PolysPi k K σ ⧸ I ^ n :=
    (MvPowerSeries.truncTotalAlgHom (VarPi σ) (CoeffPi k K (ι := ι)) n).toRingHom.comp
      (toSeriesPi (k := k) (K := K) (σ := σ)).toRingHom
  have hc (a : PolysPi k K σ) : h ((toTensorPi (k := k) (K := K) (σ := σ)) a) = mk (I ^ n) a := by
    change MvPowerSeries.truncTotalAlgHom (VarPi σ) (CoeffPi k K (ι := ι)) n
      ((toSeriesPi (k := k) (K := K) (σ := σ)) ((toTensorPi (k := k) (K := K) (σ := σ)) a)) =
        mk (I ^ n) a
    rw [series_polynomial]
    exact (MvPowerSeries.truncTotalAlgHom (VarPi σ) (CoeffPi k K (ι := ι)) n).commutes a
  have hz : J ^ n ≤ RingHom.ker h := by
    rw [show J = I.map (toTensorPi (k := k) (K := K) (σ := σ)) from map_zeroSectionPi.symm,
      ← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro a ha
    change h ((toTensorPi (k := k) (K := K) (σ := σ)) a) = 0
    exact (hc a).trans (eq_zero_iff_mem.mpr ha)
  refine RingEquiv.ofBijective (stageMap (k := k) (K := K) (σ := σ) n) ⟨?_, ?_⟩
  · apply Ideal.quotientMap_injective'
    intro a ha
    apply eq_zero_iff_mem.mp
    exact (hc a).symm.trans (hz ha)
  · intro x
    obtain ⟨t, rfl⟩ := mk_surjective x
    obtain ⟨a, ha⟩ := polynomial_approx (k := k) (K := K) (σ := σ) n t
    exact ⟨mk _ a, (stageMap_mk (k := k) (K := K) (σ := σ) n a).trans ha⟩

private lemma stageEquiv_mk (n : ℕ) (a : PolysPi k K σ) :
    stageEquiv (k := k) (K := K) (σ := σ) n (mk _ a) =
      mk _ ((toTensorPi (k := k) (K := K) (σ := σ)) a) :=
  stageMap_mk (k := k) (K := K) (σ := σ) n a

private lemma stage_natural {m n : ℕ} (hmn : m ≤ n)
    (x : PolysPi k K σ ⧸ zeroSectionPi k K σ ^ n) :
    factorPow (tensorIdealPi k K σ) hmn (stageEquiv (k := k) (K := K) (σ := σ) n x) =
      stageEquiv (k := k) (K := K) (σ := σ) m (factorPow (zeroSectionPi k K σ) hmn x) := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  simp only [stageEquiv_mk, factor_mk]

private lemma eval_natural {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I A) :
    factorPow I hmn (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  obtain ⟨a, ha⟩ := mk_surjective (x.val n)
  have hm : mk _ a = x.val m := by
    simpa only [← ha, AdicCompletion.transitionMap_ideal_mk] using x.property hmn
  simp only [← AdicCompletion.factor_eval_eq_evalₐ I x Ideal.mul_le_left,
    AdicCompletion.eval_apply, ← ha, ← hm]
  exact factor_mk (Ideal.pow_le_pow_right hmn) a

omit [∀ i, Finite (σ i)] [Nonempty ι] in
private lemma naturalMultiplyPi_single (i : ι) (f : MvPowerSeries (σ i) K) :
    naturalMultiplyPi k K σ ((PiTensorProduct.singleAlgHom (R := k)
      (A := fun j : ι => MvPowerSeries (σ j) K) i) f) =
      naturalFactor k K σ i f := by
  classical
  rw [PiTensorProduct.singleAlgHom_apply]
  simp only [naturalMultiplyPi, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    naturalMultilinear, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  change (∏ j, naturalFactor k K σ j
      ((MonoidHom.mulSingle (fun j : ι => MvPowerSeries (σ j) K) i) f j)) =
    naturalFactor k K σ i f
  refine (Finset.prod_eq_single_of_mem (s := Finset.univ)
    (f := fun j => naturalFactor k K σ j
      ((MonoidHom.mulSingle (fun j : ι => MvPowerSeries (σ j) K) i) f j)) i
    (Finset.mem_univ i) ?_).trans ?_
  · intro j _ hji
    simp [hji]
  · simp

omit [∀ i, Finite (σ i)] [Nonempty ι] in
private lemma naturalMultiplyPi_tensorVariable (x : VarPi σ) :
    naturalMultiplyPi k K σ (tensorVariablePi k K σ x) = MvPowerSeries.X x := by
  rcases x with ⟨i, v⟩
  rw [tensorVariablePi, naturalMultiplyPi_single]
  simp [naturalFactor]

omit [∀ i, Finite (σ i)] [Nonempty ι] in
private lemma map_seriesZeroIdeal :
    (tensorIdealPi k K σ).map (naturalMultiplyPi k K σ).toRingHom =
      seriesZeroIdeal K σ := by
  rw [tensorIdealPi, seriesZeroIdeal, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp [Function.comp_def, naturalMultiplyPi_tensorVariable]

/-- Natural multiplication of the factor images on the n-th adic stage. -/
private def canonicalStage (k K : Type*) [Field k] [Field K] [Algebra k K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → Type*) (n : ℕ) :
    (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) →+*
      (MvPowerSeries (VarPi σ) K ⧸ seriesZeroIdeal K σ ^ n) :=
  Ideal.quotientMap _ (naturalMultiplyPi k K σ).toRingHom (by
    rw [← map_seriesZeroIdeal (k := k) (K := K) (σ := σ), ← Ideal.map_pow]
    exact Ideal.le_comap_map)

private lemma factor_canonicalStage {m n : ℕ} (hmn : m ≤ n)
    (y : SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) :
    factorPow (seriesZeroIdeal K σ) hmn (canonicalStage k K σ n y) =
      canonicalStage k K σ m (factorPow (tensorIdealPi k K σ) hmn y) := by
  obtain ⟨z, rfl⟩ := mk_surjective y
  simp [canonicalStage, factor_mk]

/-- The `n`-th finite-level approximation of the canonical multiplication map. -/
private def canonicalTruncated (n : ℕ) :
    CompletedPi k K σ →+* (MvPowerSeries (VarPi σ) K ⧸ seriesZeroIdeal K σ ^ n) :=
  (canonicalStage k K σ n).comp
    (AdicCompletion.evalₐ (tensorIdealPi k K σ) n).toRingHom

private lemma canonicalTruncated_compatible {m n : ℕ} (hmn : m ≤ n) :
    (factorPow (seriesZeroIdeal K σ) hmn).comp
      (canonicalTruncated (k := k) (K := K) (σ := σ) n) =
        canonicalTruncated (k := k) (K := K) (σ := σ) m := by
  ext x
  change factorPow (seriesZeroIdeal K σ) hmn
    (canonicalStage k K σ n (AdicCompletion.evalₐ (tensorIdealPi k K σ) n x)) =
      canonicalStage k K σ m (AdicCompletion.evalₐ (tensorIdealPi k K σ) m x)
  rw [factor_canonicalStage, eval_natural]

/-- The canonical continuous multiplication map out of the completed tensor product. -/
private def canonicalMultiplyCompleted :
    CompletedPi k K σ →+* MvPowerSeries (VarPi σ) K :=
  IsAdicComplete.liftRingHom (seriesZeroIdeal K σ)
    (canonicalTruncated (k := k) (K := K) (σ := σ))
    (fun hmn => canonicalTruncated_compatible (k := k) (K := K) (σ := σ) hmn)

private lemma canonicalMultiplyCompleted_stage (n : ℕ) (x : CompletedPi k K σ) :
    Ideal.Quotient.mk (seriesZeroIdeal K σ ^ n)
      (canonicalMultiplyCompleted (k := k) (K := K) (σ := σ) x) =
        canonicalStage k K σ n (AdicCompletion.evalₐ (tensorIdealPi k K σ) n x) := by
  simp [canonicalMultiplyCompleted, canonicalTruncated]

private lemma canonicalMultiplyCompleted_algebraMap (z : SeriesTensorPi k K σ) :
    canonicalMultiplyCompleted (k := k) (K := K) (σ := σ) (algebraMap _ _ z) =
      naturalMultiplyPi k K σ z := by
  have hfun : (fun _ : Unit =>
        canonicalMultiplyCompleted (k := k) (K := K) (σ := σ) (algebraMap _ _ z)) =
      fun _ => naturalMultiplyPi k K σ z := by
    apply IsHausdorff.funext' (seriesZeroIdeal K σ)
    intro n _
    rw [canonicalMultiplyCompleted_stage]
    have hz : AdicCompletion.evalₐ (tensorIdealPi k K σ) n (algebraMap _ _ z) =
        Ideal.Quotient.mk (tensorIdealPi k K σ ^ n) z := by
      rw [AdicCompletion.algebraMap_apply]
      simp
    rw [hz]
    simp [canonicalStage]
  exact congrFun hfun ()

private def polynomialStageEvaluation (n : ℕ) :
    AdicCompletion (zeroSectionPi k K σ) (PolysPi k K σ) →+*
      (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) :=
  (stageEquiv (k := k) (K := K) (σ := σ) n).toRingHom.comp
    (AdicCompletion.evalₐ (zeroSectionPi k K σ) n).toRingHom

private lemma polynomialStageEvaluation_natural {m n : ℕ} (h : m ≤ n) :
    (factorPow (tensorIdealPi k K σ) h).comp (polynomialStageEvaluation n) =
      polynomialStageEvaluation m :=
  RingHom.ext fun x =>
    (stage_natural h _).trans (congrArg _ (eval_natural (zeroSectionPi k K σ) h x))

private def polynomialCompletionForward :
    AdicCompletion (zeroSectionPi k K σ) (PolysPi k K σ) →+* CompletedPi k K σ :=
  AdicCompletion.liftRingHom (tensorIdealPi k K σ) polynomialStageEvaluation
    (fun h => polynomialStageEvaluation_natural h)

private lemma polynomialCompletionForward_eval (n : ℕ)
    (x : AdicCompletion (zeroSectionPi k K σ) (PolysPi k K σ)) :
    AdicCompletion.evalₐ (tensorIdealPi k K σ) n
      ((polynomialCompletionForward (k := k) (K := K) (σ := σ)) x) =
        stageEquiv n (AdicCompletion.evalₐ (zeroSectionPi k K σ) n x) :=
  AdicCompletion.evalₐ_liftRingHom (tensorIdealPi k K σ) polynomialStageEvaluation
    (fun h => polynomialStageEvaluation_natural h) n x

private def polynomialCompletion :
    AdicCompletion (zeroSectionPi k K σ) (PolysPi k K σ) ≃+* CompletedPi k K σ := by
  let I := zeroSectionPi k K σ
  let J := tensorIdealPi k K σ
  let F : AdicCompletion I (PolysPi k K σ) →+* CompletedPi k K σ :=
    polynomialCompletionForward
  let G : CompletedPi k K σ →+* AdicCompletion I (PolysPi k K σ) :=
    AdicCompletion.liftRingHom I
      (fun n => (stageEquiv (k := k) (K := K) (σ := σ) n).symm.toRingHom.comp
        (AdicCompletion.evalₐ J n).toRingHom)
      (by
        intro m n h
        ext1 x
        change factorPow I h ((stageEquiv (k := k) (K := K) (σ := σ) n).symm
          (AdicCompletion.evalₐ J n x)) =
          (stageEquiv (k := k) (K := K) (σ := σ) m).symm (AdicCompletion.evalₐ J m x)
        apply (stageEquiv (k := k) (K := K) (σ := σ) m).injective
        rw [RingEquiv.apply_symm_apply, ← stage_natural (k := k) (K := K) h,
          RingEquiv.apply_symm_apply, eval_natural])
  have hF (n : ℕ) (x : AdicCompletion I (PolysPi k K σ)) :
      AdicCompletion.evalₐ J n (F x) = stageEquiv (k := k) (K := K) (σ := σ) n
        (AdicCompletion.evalₐ I n x) :=
    polynomialCompletionForward_eval n x
  have hG (n : ℕ) (x : CompletedPi k K σ) :
      AdicCompletion.evalₐ I n (G x) = (stageEquiv (k := k) (K := K) (σ := σ) n).symm
        (AdicCompletion.evalₐ J n x) := by
    unfold G
    rw [AdicCompletion.evalₐ_liftRingHom]
    rfl
  refine { F with invFun := G, left_inv := ?_, right_inv := ?_ }
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ I n (G (F x)) = AdicCompletion.evalₐ I n x
    rw [hG, hF, RingEquiv.symm_apply_apply]
  · intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ J n (F (G x)) = AdicCompletion.evalₐ J n x
    rw [hF, hG, RingEquiv.apply_symm_apply]

private def completedSeriesPi :
    CompletedPi k K σ ≃+* MvPowerSeries (VarPi σ) (CoeffPi k K (ι := ι)) :=
  polynomialCompletion.symm.trans
    (MvPowerSeries.toAdicCompletionAlgEquiv (VarPi σ) (CoeffPi k K (ι := ι))).symm.toRingEquiv

private lemma polynomialCompletion_eval (n : ℕ)
    (x : AdicCompletion (zeroSectionPi k K σ) (PolysPi k K σ)) :
    AdicCompletion.evalₐ (tensorIdealPi k K σ) n
      ((polynomialCompletion (k := k) (K := K) (σ := σ)) x) =
      stageEquiv n (AdicCompletion.evalₐ (zeroSectionPi k K σ) n x) :=
  polynomialCompletionForward_eval n x

private lemma eval_seriesCompletion {α A : Type*} [Finite α] [CommRing A] (n : ℕ)
    (f : MvPowerSeries α A) :
    AdicCompletion.evalₐ (MvPolynomial.idealOfVars α A) n
      (MvPowerSeries.toAdicCompletionAlgEquiv α A f) =
        MvPowerSeries.truncTotalAlgHom α A n f := by
  rw [MvPowerSeries.toAdicCompletionAlgEquiv_apply,
    ← AdicCompletion.factor_eval_eq_evalₐ _ _ Ideal.mul_le_left, AdicCompletion.eval_apply,
    MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal]
  rfl

private lemma completedSeriesPi_eval (n : ℕ) (x : CompletedPi k K σ) :
    AdicCompletion.evalₐ (tensorIdealPi k K σ) n x =
      stageEquiv n (MvPowerSeries.truncTotalAlgHom (VarPi σ) (CoeffPi k K (ι := ι)) n
        (completedSeriesPi x)) := by
  let Q := MvPowerSeries.toAdicCompletionAlgEquiv (VarPi σ) (CoeffPi k K (ι := ι))
  have hx : Q (completedSeriesPi x) =
      (polynomialCompletion (k := k) (K := K) (σ := σ)).symm x := Q.apply_symm_apply _
  rw [← eval_seriesCompletion]
  change _ = stageEquiv n (AdicCompletion.evalₐ (zeroSectionPi k K σ) n (Q (completedSeriesPi x)))
  rw [hx, ← polynomialCompletion_eval, RingEquiv.apply_symm_apply]

/-- Lift K-coefficient polynomials by using one specified copy of K. -/
private def liftPolynomial (i : ι) : MvPolynomial (VarPi σ) K →+* SeriesTensorPi k K σ :=
  MvPolynomial.eval₂Hom (coeffFactor k K σ i).toRingHom (tensorVariablePi k K σ)

private lemma naturalMultiply_liftPolynomial (i : ι) (p : MvPolynomial (VarPi σ) K) :
    naturalMultiplyPi k K σ (liftPolynomial i p) = (p : MvPowerSeries (VarPi σ) K) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [show liftPolynomial (k := k) i (MvPolynomial.C a) = coeffFactor k K σ i a by
        simp [liftPolynomial]]
      change naturalMultiplyPi k K σ ((PiTensorProduct.singleAlgHom (R := k)
        (A := fun j : ι => MvPowerSeries (σ j) K) i)
        (algebraMap K (MvPowerSeries (σ i) K) a)) = _
      rw [naturalMultiplyPi_single]
      simp [naturalFactor, MvPowerSeries.algebraMap_apply]
  | add a b ha hb => simp [ha, hb]
  | mul_X a v ha =>
      rw [map_mul, map_mul, MvPolynomial.coe_mul, ha]
      simp [liftPolynomial, naturalMultiplyPi_tensorVariable]

private lemma map_ideal_liftPolynomial (i : ι) :
    (MvPolynomial.idealOfVars (VarPi σ) K).map (liftPolynomial (k := k) i) =
      tensorIdealPi k K σ := by
  rw [MvPolynomial.idealOfVars, tensorIdealPi, Ideal.map_span, ← Set.range_comp]
  congr 1
  ext x
  simp [Function.comp_def, liftPolynomial]

private def sectionStage (i : ι) (n : ℕ) :
    (MvPolynomial (VarPi σ) K ⧸ MvPolynomial.idealOfVars (VarPi σ) K ^ n) →+*
      (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) :=
  Ideal.quotientMap _ (liftPolynomial i) (by
    rw [← map_ideal_liftPolynomial i, ← Ideal.map_pow]
    exact Ideal.le_comap_map)

private def sectionTruncated (i : ι) (n : ℕ) :
    MvPowerSeries (VarPi σ) K →+* (SeriesTensorPi k K σ ⧸ tensorIdealPi k K σ ^ n) :=
  (sectionStage i n).comp (MvPowerSeries.truncTotalAlgHom (VarPi σ) K n).toRingHom

private lemma sectionTruncated_natural (i : ι) {m n : ℕ} (h : m ≤ n) :
    (factorPow (tensorIdealPi k K σ) h).comp (sectionTruncated i n) =
      sectionTruncated i m := by
  ext1 f
  have hf := eval_natural (MvPolynomial.idealOfVars (VarPi σ) K) h
    (MvPowerSeries.toAdicCompletionAlgEquiv (VarPi σ) K f)
  rw [eval_seriesCompletion, eval_seriesCompletion] at hf
  change factorPow (tensorIdealPi k K σ) h
    (sectionStage i n (MvPowerSeries.truncTotalAlgHom (VarPi σ) K n f)) =
      sectionStage i m (MvPowerSeries.truncTotalAlgHom (VarPi σ) K m f)
  rw [← hf]
  generalize MvPowerSeries.truncTotalAlgHom (VarPi σ) K n f = y
  obtain ⟨p, rfl⟩ := mk_surjective y
  simp [sectionStage, factor_mk]

/-- Keep the variables and lift all coefficients through a single tensor factor. -/
private def multiplicationSection (i : ι) : MvPowerSeries (VarPi σ) K →+* CompletedPi k K σ :=
  AdicCompletion.liftRingHom (tensorIdealPi k K σ) (sectionTruncated i)
    (fun h => sectionTruncated_natural i h)

private lemma multiplicationSection_eval (i : ι) (n : ℕ) (f : MvPowerSeries (VarPi σ) K) :
    AdicCompletion.evalₐ (tensorIdealPi k K σ) n (multiplicationSection i f) =
      mk (tensorIdealPi k K σ ^ n) (liftPolynomial i (MvPowerSeries.truncTotal n f)) :=
  AdicCompletion.evalₐ_liftRingHom (tensorIdealPi k K σ) (sectionTruncated i)
    (fun h => sectionTruncated_natural i h) n f

/-- In two variables the compatible multiplication map is uniquely determined. -/
private lemma canonical_exists_unique :
    ∃! φ : CompletedPi k K (ι := Fin 2) (fun _ : Fin 2 => Unit) →+* MvPowerSeries TwoVar K,
      IsCanonicalMultiplication k K φ := by
  let φ := canonicalMultiplyCompleted (k := k) (K := K) (ι := Fin 2)
    (σ := fun _ : Fin 2 => Unit)
  have hφ : IsCanonicalMultiplication k K φ := by
    refine ⟨canonicalMultiplyCompleted_algebraMap, ?_⟩
    intro n x z hz
    rw [show φ x = canonicalMultiplyCompleted x from rfl, canonicalMultiplyCompleted_stage,
      hz, canonicalStage, Ideal.quotientMap_mk] <;> rfl
  refine ⟨φ, hφ, fun ψ hψ => RingHom.ext ?_⟩
  have hh : (ψ : _ → _) = φ := by
    apply IsHausdorff.funext' (seriesZeroIdeal K (fun _ : Fin 2 => Unit))
    intro n x
    obtain ⟨z, hz⟩ := mk_surjective (AdicCompletion.evalₐ
      (tensorIdealPi k K (fun _ : Fin 2 => Unit)) n x)
    exact (hψ.2 n x z hz.symm).trans (hφ.2 n x z hz.symm).symm
  exact congrFun hh

private lemma canonical_surjective
    (φ : CompletedPi k K (ι := Fin 2) (fun _ : Fin 2 => Unit) →+* MvPowerSeries TwoVar K)
    (hφ : IsCanonicalMultiplication k K φ) : Function.Surjective φ := by
  let s := multiplicationSection (k := k) (K := K) (ι := Fin 2) (σ := fun _ : Fin 2 => Unit) 0
  have hh : (φ : _ → _) ∘ s = id := by
    apply IsHausdorff.funext' (seriesZeroIdeal K (fun _ : Fin 2 => Unit))
    intro n f
    change mk (seriesZeroIdeal K (fun _ : Fin 2 => Unit) ^ n) (φ (s f)) = mk _ f
    rw [hφ.2 n (s f) _ (multiplicationSection_eval (0 : Fin 2) n f),
      naturalMultiply_liftPolynomial]
    exact (approximate (RingHom.id (MvPowerSeries TwoVar K))
      (seriesZeroIdeal K (fun _ : Fin 2 => Unit))
      (fun v => Ideal.subset_span ⟨v, rfl⟩) n f).symm
  exact fun f => ⟨s f, congrFun hh f⟩

/-- The first one-variable block in the two-variable index type. -/
private def firstTwoVar : Unit ↪ TwoVar where
  toFun u := ⟨(0 : Fin 2), u⟩
  inj' := by
    intro a b _
    cases a
    cases b
    rfl

/-- The second one-variable block in the two-variable index type. -/
private def secondTwoVar : Unit ↪ TwoVar where
  toFun u := ⟨(1 : Fin 2), u⟩
  inj' := by
    intro a b _
    cases a
    cases b
    rfl

private def twoVar1 : TwoVar := firstTwoVar ()
private def twoVar2 : TwoVar := secondTwoVar ()

private lemma twoVar1_ne_twoVar2 : twoVar1 ≠ twoVar2 := by
  intro h
  exact (show (0 : Fin 2) ≠ 1 by decide) (congrArg Sigma.fst h)

private lemma twoDegree_apply_first (m₁ m₂ : ℕ) : twoDegree m₁ m₂ twoVar1 = m₁ := by
  change (Finsupp.single twoVar1 m₁ + Finsupp.single twoVar2 m₂) twoVar1 = m₁
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne twoVar1_ne_twoVar2,
    add_zero]

private lemma twoDegree_apply_second (m₁ m₂ : ℕ) : twoDegree m₁ m₂ twoVar2 = m₂ := by
  change (Finsupp.single twoVar1 m₁ + Finsupp.single twoVar2 m₂) twoVar2 = m₂
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne twoVar1_ne_twoVar2.symm,
    zero_add]

private lemma twoVar_cases (x : TwoVar) : x = twoVar1 ∨ x = twoVar2 := by
  rcases x with ⟨i, u⟩
  cases u
  fin_cases i
  · left
    rfl
  · right
    rfl

private lemma twoVar2_not_mem_range_first : twoVar2 ∉ Set.range firstTwoVar := by
  rintro ⟨u, hu⟩
  cases u
  exact twoVar1_ne_twoVar2 hu

private lemma twoVar1_not_mem_range_second : twoVar1 ∉ Set.range secondTwoVar := by
  rintro ⟨u, hu⟩
  cases u
  exact twoVar1_ne_twoVar2 hu.symm

private lemma second_apply_zero_of_mem_range_first {x : TwoVar →₀ ℕ}
    (hx : x ∈ Set.range (Finsupp.mapDomain firstTwoVar)) : x twoVar2 = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact Finsupp.mapDomain_of_notMem_range y twoVar2 twoVar2_not_mem_range_first

private lemma first_apply_zero_of_mem_range_second {x : TwoVar →₀ ℕ}
    (hx : x ∈ Set.range (Finsupp.mapDomain secondTwoVar)) : x twoVar1 = 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact Finsupp.mapDomain_of_notMem_range y twoVar1 twoVar1_not_mem_range_second

private lemma mem_range_mapDomain_of_coeff_rename_ne_zero {α β R : Type*} [CommSemiring R]
    (e : α ↪ β) {p : MvPowerSeries α R} {x : β →₀ ℕ}
    (h : MvPowerSeries.coeff x (MvPowerSeries.rename e p) ≠ 0) :
    x ∈ Set.range (Finsupp.mapDomain e) := by
  classical
  by_contra hx
  exact h (MvPowerSeries.coeff_rename_eq_zero (f := (e : α → β)) p hx)

/-- In a product of series coming from the two disjoint variable blocks, the
diagonal coefficient is the product of the two corresponding one-variable coefficients. -/
private lemma coeff_mul_rename_diagonal (f g : MvPowerSeries Unit K) (n : ℕ) :
    MvPowerSeries.coeff (twoDegree n n)
      ((MvPowerSeries.rename firstTwoVar f) * (MvPowerSeries.rename secondTwoVar g)) =
      MvPowerSeries.coeff (Finsupp.single () n) f *
        MvPowerSeries.coeff (Finsupp.single () n) g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let P : (TwoVar →₀ ℕ) × (TwoVar →₀ ℕ) :=
    (Finsupp.single twoVar1 n, Finsupp.single twoVar2 n)
  have hP : P ∈ Finset.antidiagonal (twoDegree n n) :=
    Finset.mem_antidiagonal.mpr rfl
  refine (Finset.sum_eq_single_of_mem P hP ?_).trans ?_
  · intro p hp hpne
    by_contra hterm
    have hcf1 : MvPowerSeries.coeff p.1 (MvPowerSeries.rename firstTwoVar f) ≠ 0 :=
      left_ne_zero_of_mul hterm
    have hcf2 : MvPowerSeries.coeff p.2 (MvPowerSeries.rename secondTwoVar g) ≠ 0 :=
      right_ne_zero_of_mul hterm
    have hr1 := mem_range_mapDomain_of_coeff_rename_ne_zero firstTwoVar hcf1
    have hr2 := mem_range_mapDomain_of_coeff_rename_ne_zero secondTwoVar hcf2
    have hz12 : p.1 twoVar2 = 0 := second_apply_zero_of_mem_range_first hr1
    have hz21 : p.2 twoVar1 = 0 := first_apply_zero_of_mem_range_second hr2
    have hsum : p.1 + p.2 = twoDegree n n := Finset.mem_antidiagonal.mp hp
    have hval1 : p.1 twoVar1 + p.2 twoVar1 = n := by
      have hv := DFunLike.congr_fun hsum twoVar1
      simpa only [Finsupp.add_apply, twoDegree_apply_first] using hv
    have hval2 : p.1 twoVar2 + p.2 twoVar2 = n := by
      have hv := DFunLike.congr_fun hsum twoVar2
      simpa only [Finsupp.add_apply, twoDegree_apply_second] using hv
    have hp1v1 : p.1 twoVar1 = n := by
      simpa [hz21] using hval1
    have hp2v2 : p.2 twoVar2 = n := by
      simpa [hz12] using hval2
    have hp1eq : p.1 = Finsupp.single twoVar1 n := by
      ext x
      rcases twoVar_cases x with rfl | rfl
      · simp [hp1v1]
      · rw [hz12, Finsupp.single_eq_of_ne twoVar1_ne_twoVar2.symm]
    have hp2eq : p.2 = Finsupp.single twoVar2 n := by
      ext x
      rcases twoVar_cases x with rfl | rfl
      · rw [hz21, Finsupp.single_eq_of_ne twoVar1_ne_twoVar2]
      · simp [hp2v2]
    exact hpne (Prod.ext hp1eq hp2eq)
  · dsimp [P]
    congr 1
    · change MvPowerSeries.coeff (Finsupp.single (firstTwoVar ()) n)
        (MvPowerSeries.rename firstTwoVar f) = _
      rw [← Finsupp.embDomain_single firstTwoVar () n,
        MvPowerSeries.coeff_embDomain_rename] <;> rfl
    · change MvPowerSeries.coeff (Finsupp.single (secondTwoVar ()) n)
        (MvPowerSeries.rename secondTwoVar g) = _
      rw [← Finsupp.embDomain_single secondTwoVar () n,
        MvPowerSeries.coeff_embDomain_rename] <;> rfl

/-- The one-variable series all of whose coefficients are `a`. -/
private def constantCoeffSeries (a : K) : MvPowerSeries Unit K :=
  fun _ => a

/-- The pure tensor of two independent geometric-type series used to test the
proposed eventual-prime-coefficient ring on the whole diagonal. -/
private def diagonalWitnessTensor (a : K) :
    SeriesTensorPi k K (ι := Fin 2) (fun _ : Fin 2 => Unit) :=
  (seriesSingle (k := k) (K := K) (ι := Fin 2) (σ := fun _ : Fin 2 => Unit) 0
    (constantCoeffSeries a)) *
    (seriesSingle (k := k) (K := K) (ι := Fin 2) (σ := fun _ : Fin 2 => Unit) 1
      (constantCoeffSeries 1))

private lemma naturalMultiply_diagonalWitnessTensor (a : K) :
    naturalMultiplyPi k K (fun _ : Fin 2 => Unit)
      (diagonalWitnessTensor (k := k) (K := K) a) =
      (MvPowerSeries.rename firstTwoVar (constantCoeffSeries a)) *
        (MvPowerSeries.rename secondTwoVar (constantCoeffSeries 1)) := by
  dsimp [diagonalWitnessTensor]
  rw [map_mul, naturalMultiplyPi_single, naturalMultiplyPi_single]
  rfl

private lemma coeff_naturalMultiply_diagonalWitnessTensor (a : K) (n : ℕ) :
    MvPowerSeries.coeff (twoDegree n n)
      (naturalMultiplyPi k K (fun _ : Fin 2 => Unit)
        (diagonalWitnessTensor (k := k) (K := K) a)) = a := by
  rw [naturalMultiply_diagonalWitnessTensor, coeff_mul_rename_diagonal]
  change a * 1 = a
  exact mul_one a

private lemma rename_first_mem (f : MvPowerSeries Unit K) :
    MvPowerSeries.rename firstTwoVar f ∈ proposedSeries k K := by
  classical
  refine ⟨1, fun m₁ m₂ _ h₂ => ?_⟩
  have hn : twoDegree m₁ m₂ ∉ Set.range (Finsupp.mapDomain firstTwoVar) := by
    intro hm
    have hz := second_apply_zero_of_mem_range_first hm
    rw [twoDegree_apply_second] at hz
    omega
  rw [MvPowerSeries.coeff_rename_eq_zero (f := (firstTwoVar : Unit → TwoVar)) f hn]
  exact ⟨0, map_zero _⟩

private lemma rename_second_mem (f : MvPowerSeries Unit K) :
    MvPowerSeries.rename secondTwoVar f ∈ proposedSeries k K := by
  classical
  refine ⟨1, fun m₁ m₂ h₁ _ => ?_⟩
  have hn : twoDegree m₁ m₂ ∉ Set.range (Finsupp.mapDomain secondTwoVar) := by
    intro hm
    have hz := first_apply_zero_of_mem_range_second hm
    rw [twoDegree_apply_first] at hz
    omega
  rw [MvPowerSeries.coeff_rename_eq_zero (f := (secondTwoVar : Unit → TwoVar)) f hn]
  exact ⟨0, map_zero _⟩

private lemma witness_not_proposed (a : K) (ha : a ∉ Set.range (algebraMap k K)) :
    naturalMultiplyPi k K (fun _ : Fin 2 => Unit) (diagonalWitnessTensor (k := k) a) ∉
      proposedSeries k K := by
  rintro ⟨c, hc⟩
  have hcoeff := hc c c le_rfl le_rfl
  rw [coeff_naturalMultiply_diagonalWitnessTensor] at hcoeff
  exact ha hcoeff

private theorem answer : type_of% @main := by
  intro k K _ _ _
  refine ⟨?_, ?_, canonical_exists_unique, ?_⟩
  · intro ι _ _ _ σ _
    exact ⟨stageEquiv, polynomialCompletion, completedSeriesPi, stageEquiv_mk,
      stage_natural, polynomialCompletion_eval, completedSeriesPi_eval⟩
  · intro ι _ _ σ _ h n
    let _ : Finite K := h
    infer_instance
  · intro h
    classical
    obtain ⟨a, ha⟩ : ∃ a : K, a ∉ Set.range (algebraMap k K) := not_forall.mp h
    have hw := witness_not_proposed a ha
    refine ⟨?_, ?_⟩
    · intro φ hφ
      refine ⟨Set.range_eq_univ.mpr (canonical_surjective φ hφ), fun hsub => hw ?_⟩
      let z := diagonalWitnessTensor (k := k) a
      rw [← hφ.1 z]
      exact hsub ⟨algebraMap _ _ z, rfl⟩
    · refine ⟨_, rename_first_mem (constantCoeffSeries a), _,
        rename_second_mem (constantCoeffSeries (1 : K)), ?_⟩
      rwa [← naturalMultiply_diagonalWitnessTensor (k := k)]

end

end OMA.S_mo_444720

theorem OMA.solution : type_of% @OMA.S_mo_444720.main := OMA.S_mo_444720.answer
