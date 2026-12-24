import OMAStatements.S_mo_228108

/- References:
Nate Eldredge, comment on MathOverflow 228108, 2016, https://mathoverflow.net/questions/228108
-/

open MeasureTheory InnerProductSpace
open scoped Laplacian
open OMA.S_mo_228108

private noncomputable abbrev ballMeasure (N : ℕ) : Measure (RN N) :=
  volume.restrict (unitBall N)

private lemma lapLocal {N : ℕ} {f g : RN N → ℝ} {x : RN N}
    (h : f =ᶠ[nhds x] g) : Δ f x = Δ g x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin N) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin N) ℝ)]
  simp only [(h.iteratedFDeriv ℝ 2).eq_of_nhds]

private lemma lapRadial {N : ℕ} {f : RN N → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hr : IsRadial f) : IsRadial (Δ f) := by
  intro O x
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let L : RN N →L[ℝ] RN N := O.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : f ∘ L = f := funext (hr O)
  have htwo : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hder := L.iteratedFDeriv_comp_right hf x htwo
  rw [hcomp] at hder
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map O)) (O x),
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b) x]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hder, OrthonormalBasis.map_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

private lemma lapContinuous {N : ℕ} {f : RN N → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin N) ℝ)]
  have htwo : ((2 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  apply continuous_finsetSum
  intro i _
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  change Continuous (fun x => iteratedFDeriv ℝ 2 f x ![b i, b i])
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => RN N) ℝ ![b i, b i]).continuous.comp
    (hf.continuous_iteratedFDeriv htwo)

private lemma lapMemLp {N : ℕ} {f : RN N → ℝ} (hf : IsC0Inf f) :
    MemLp (Δ f) 2 (ballMeasure N) := by
  have hsub : tsupport (Δ f) ⊆ tsupport f := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    have he : f =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
      by_contra hy'
      exact hy (subset_closure hy')
    exact hx (by simpa [laplacian_const] using lapLocal he)
  exact (lapContinuous hf.1).memLp_of_hasCompactSupport <|
    (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
      (hsub.trans (hf.2.trans Metric.ball_subset_closedBall))

private lemma ballPreserving {N : ℕ} (O : RN N ≃ₗᵢ[ℝ] RN N) :
    MeasurePreserving O (ballMeasure N) (ballMeasure N) := by
  have h : O ⁻¹' unitBall N = unitBall N := by
    ext x
    simp [unitBall, Metric.mem_ball, dist_zero_right]
  unfold ballMeasure
  simpa only [h] using O.measurePreserving.restrict_preimage
    (show MeasurableSet (unitBall N) from Metric.isOpen_ball.measurableSet)

private noncomputable def integralSq {N : ℕ} (f : RN N → ℝ) : ℝ :=
  ∫ x, f x ^ 2 ∂ballMeasure N

private lemma integralSq_nonneg {N : ℕ} (f : RN N → ℝ) : 0 ≤ integralSq f :=
  integral_nonneg (fun _ => sq_nonneg _)

private lemma integrableSq {N : ℕ} {f : RN N → ℝ}
    (hf : MemLp f 2 (ballMeasure N)) : Integrable (fun x => f x ^ 2) (ballMeasure N) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf

private lemma integralSq_zero {N : ℕ} {f : RN N → ℝ} (hf : MemLp f 2 (ballMeasure N))
    (h : integralSq f = 0) : f =ᵐ[ballMeasure N] 0 := by
  have he := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x)) (integrableSq hf)).mp h
  filter_upwards [he] with x hx
  change f x ^ 2 = 0 at hx
  change f x = 0
  exact (mul_eq_zero.mp (by simpa only [pow_two] using hx)).elim id id

private lemma integralSq_defect_le {N : ℕ} {g f : RN N → ℝ}
    (hg : MemLp g 2 (ballMeasure N)) (hf : MemLp f 2 (ballMeasure N)) (hr : IsRadial f)
    (O : RN N ≃ₗᵢ[ℝ] RN N) :
    integralSq (g ∘ O - g) ≤ 4 * integralSq (f - g) := by
  have hp := ballPreserving O
  have hi := integrableSq (hf.sub hg)
  have hio := integrableSq ((hf.sub hg).comp_measurePreserving hp)
  have hid := integrableSq ((hg.comp_measurePreserving hp).sub hg)
  have hmean := hp.integral_comp O.toHomeomorph.measurableEmbedding (fun x => (f x - g x) ^ 2)
  have hle : (∫ x, ((g ∘ O - g) x) ^ 2 ∂ballMeasure N) ≤
      ∫ x, 2 * (((f - g) ∘ O) x) ^ 2 + 2 * ((f - g) x) ^ 2 ∂ballMeasure N := by
    refine integral_mono hid ((hio.const_mul 2).add (hi.const_mul 2)) ?_
    intro x
    change (g (O x) - g x)^2 ≤ 2 * (f (O x) - g (O x))^2 + 2 * (f x - g x)^2
    rw [hr O x]
    nlinarith only [sq_nonneg (2 * f x - g (O x) - g x)]
  unfold integralSq
  refine hle.trans ?_
  rw [integral_add (hio.const_mul 2) (hi.const_mul 2), integral_const_mul, integral_const_mul]
  change 2 * (∫ x, (f (O x) - g (O x)) ^ 2 ∂ballMeasure N) +
    2 * (∫ x, (f x - g x) ^ 2 ∂ballMeasure N) ≤ 4 * ∫ x, (f x - g x) ^ 2 ∂ballMeasure N
  rw [hmean]
  linarith

private lemma closureRadial {N : ℕ} (g : RN N → ℝ) (hg : MemLp g 2 (ballMeasure N))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ u : RN N → ℝ, IsC0InfRad u ∧
      Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) < ε)
    (O : RN N ≃ₗᵢ[ℝ] RN N) : (fun x => g (O x)) =ᵐ[ballMeasure N] g := by
  have hnonneg := integralSq_nonneg (g ∘ O - g)
  have hz : integralSq (g ∘ O - g) = 0 := by
    by_contra h
    have hpos := lt_of_le_of_ne hnonneg (Ne.symm h)
    obtain ⟨u, hu, hlt⟩ := ha (Real.sqrt (integralSq (g ∘ O - g)) / 2) (by positivity)
    have hb := integralSq_defect_le hg (lapMemLp hu.1) (lapRadial hu.1.1 hu.2) O
    have hle := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hle
    have hs : Real.sqrt (integralSq (Δ u - g)) <
        Real.sqrt (integralSq (g ∘ O - g)) / 2 := by
      simpa only [sq_abs, integralSq, ballMeasure, Pi.sub_apply] using hlt
    linarith
  have he := integralSq_zero ((hg.comp_measurePreserving (ballPreserving O)).sub hg) hz
  filter_upwards [he] with x hx
  exact sub_eq_zero.mp hx

private lemma lapSquare {N : ℕ} (L : RN N →L[ℝ] ℝ) (x : RN N) :
    Δ (fun y => L y ^ 2) x = ∑ i, 2 * L (EuclideanSpace.basisFun (Fin N) ℝ i) ^ 2 := by
  let D : RN N →L[ℝ] (RN N →L[ℝ] ℝ) := (2 : ℝ) • L.smulRight L
  have hd : fderiv ℝ (fun y => L y ^ 2) = ⇑D := by
    funext y
    rw [(L.hasFDerivAt.pow 2).fderiv]
    simp only [D, Nat.reduceSub, pow_one, two_nsmul, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    rw [← two_smul ℝ, smul_assoc]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin N) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply, hd, D.fderiv]
  simp only [D, smul_apply, ContinuousLinearMap.smulRight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

private lemma existsNonInvariant {N : ℕ} (hN : 0 < N) :
    ∃ v : RN N → ℝ, IsC0Inf v ∧ ∃ a ∈ unitBall N, Δ v (-a) ≠ Δ v a := by
  let i : Fin N := ⟨0, hN⟩
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let e := b i
  let a : RN N := (1 / 2 : ℝ) • e
  let L : RN N →L[ℝ] ℝ := innerSL ℝ e
  let B : ContDiffBump a := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let v : RN N → ℝ := fun x => B x * L x ^ 2
  have he : ‖e‖ = 1 := b.norm_eq_one i
  have ha : ‖a‖ = 1 / 2 := by
    simp [a, norm_smul, he]
  have hL : L e = 1 := by
    change inner ℝ e e = 1
    simp [he]
  have hsub : tsupport v ⊆ Metric.closedBall a (1 / 4) := by
    exact tsupport_mul_subset_left.trans (B.tsupport_eq.subset)
  have hball : Metric.closedBall a (1 / 4) ⊆ unitBall N := by
    intro x hx
    have hxa : ‖x - a‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hx
    have hn : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := calc
      ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
    change dist x 0 < 1
    rw [dist_zero_right]
    linarith
  have hs : IsC0Inf v :=
    ⟨B.contDiff.mul (L.contDiff.pow 2), hsub.trans hball⟩
  have haB : a ∈ unitBall N := by
    change dist a 0 < 1
    rw [dist_zero_right, ha]
    norm_num
  refine ⟨v, hs, a, haB, ?_⟩
  have hp : v =ᶠ[nhds a] (fun x => L x ^ 2) := by
    filter_upwards [B.eventuallyEq_one] with x hx
    change B x = 1 at hx
    simp [v, hx]
  have hneg : -a ∉ tsupport v := by
    intro hn
    have hh := Metric.mem_closedBall.mp (hsub hn)
    rw [dist_eq_norm, show -a - a = -((2 : ℝ) • a) by rw [two_smul, neg_add, sub_eq_add_neg],
      norm_neg, norm_smul, ha] at hh
    norm_num at hh
  have hz : v =ᶠ[nhds (-a)] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hneg] with y hy
    by_contra hy'
    exact hy (subset_closure hy')
  have hpos : 0 < Δ v a := by
    rw [lapLocal hp, lapSquare]
    have hle : 2 * L (b i) ^ 2 ≤ ∑ j : Fin N, 2 * L (b j) ^ 2 :=
      Finset.single_le_sum (f := fun j => 2 * L (b j) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    change L (b i) = 1 at hL
    rw [hL] at hle
    linarith
  rw [lapLocal hz, laplacian_const]
  exact ne_of_lt hpos

private lemma separated {N : ℕ} (hN : 0 < N) :
    ∃ (v : RN N → ℝ) (c : ℝ), IsC0Inf v ∧ 0 < c ∧
      ∀ u : RN N → ℝ, IsC0InfRad u → c ≤ laplacianNorm (u - v) := by
  obtain ⟨v, hv, a, ha, hne⟩ := existsNonInvariant hN
  let O : RN N ≃ₗᵢ[ℝ] RN N := LinearIsometryEquiv.neg ℝ
  let g := Δ v
  have hg : MemLp g 2 (ballMeasure N) := lapMemLp hv
  have hpos : 0 < integralSq (g ∘ O - g) := by
    refine lt_of_le_of_ne (integralSq_nonneg _) (Ne.symm ?_)
    intro hz
    have he := integralSq_zero ((hg.comp_measurePreserving (ballPreserving O)).sub hg) hz
    have heq : (fun x => g (O x)) =ᵐ[ballMeasure N] g := by
      filter_upwards [he] with x hx
      exact sub_eq_zero.mp hx
    have hc : Continuous g := lapContinuous hv.1
    have hball : IsOpen (unitBall N) := Metric.isOpen_ball
    have hpoint := Measure.eqOn_of_ae_eq heq (hc.comp O.continuous).continuousOn hc.continuousOn
      (by rw [hball.interior_eq]; exact subset_closure)
    exact hne (hpoint ha)
  refine ⟨v, Real.sqrt (integralSq (g ∘ O - g)) / 2, hv, by positivity, ?_⟩
  intro u hu
  have hb := integralSq_defect_le hg (lapMemLp hu.1) (lapRadial hu.1.1 hu.2) O
  have hle := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hle
  have hnorm : laplacianNorm (u - v) = Real.sqrt (integralSq (Δ u - g)) := by
    have hsub : Δ (u - v) = Δ u - g := by
      funext x
      exact ContDiffAt.laplacian_sub
        ((hu.1.1.of_le (show (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
        ((hv.1.of_le (show (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) from WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    simp only [laplacianNorm, hsub, sq_abs, integralSq, ballMeasure]
  rw [hnorm]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_228108.main := by
  intro N hN
  exact ⟨closureRadial, separated hN⟩
