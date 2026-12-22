import OMAReductions.R_mo_452089_R1

/-!
# Scalar integration by parts and sharp Poincare inequality on S^3 (MO 452089, H2)

We transport the standard rotation-invariant spherical measure on the unit 3-sphere
`S^3` in `EuclideanSpace ℝ (Fin 4)` to `unitSphere3 : Set R4` and prove:
1. Positivity of `∫ f^2 ∂μ` for smooth functions nonzero at some point of `S^3`.
2. Vanishing of `∫ frameDeriv a f ∂μ` via invariance under the 1-parameter orthogonal
   rotation group `rot a t x = cos t • x + sin t • frameVec a x` and dominated
   convergence of difference quotients, yielding `∫ d2 ω ∂μ = 0` and scalar
   integration by parts `∫ f (-d2 (d0 f)) ∂μ = ∫ ∑ (d0 f i)^2 ∂μ`.
3. The sharp mean-zero Poincare inequality `3 ∫ f^2 ∂μ ≤ ∫ ∑ (d0 f i)^2 ∂μ`:
   - Using the Fischer inner product on homogeneous polynomials in 4 variables,
     `lap ∘ mulR2` is injective hence surjective on each degree `k`, so every
     polynomial restricts on `S^3` to a sum of harmonic homogeneous polynomials
     `h_k` satisfying `-d2 (d0 h_k) = k (k + 2) h_k`.
   - Distinct degrees are `L^2(μ)`-orthogonal, giving `3 ∫ P^2 ≤ ∫ ∑ (E_a P)^2`
     for every mean-zero polynomial `P`.
   - Convolving any smooth mean-zero `f` with the zonal polynomial kernel
     `K_N(x, y) = ((1 + ⟪x, y⟫) / 2)^N` produces mean-zero polynomials `P_N f`
     with `E_a (P_N f) = P_N (E_a f)` converging uniformly to `f` and `E_a f`
     on `S^3`, transferring the sharp bound to all smooth `f`.
-/

-- Step mo-452089.R1.H2: hypothesis H2 of reduction mo-452089.R1
-- Credit: @ordinarybob

open OMA.S_mo_452089
open MeasureTheory Metric Set Filter Topology
open scoped BigOperators Pointwise

noncomputable section

private abbrev Euc4 : Type := EuclideanSpace ℝ (Fin 4)

private def dot4 (x y : R4) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private def normSq4 (x : R4) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private lemma dot4_self (x : R4) : dot4 x x = normSq4 x := by
  simp only [dot4, normSq4]; ring

private lemma dot4_comm (x y : R4) : dot4 x y = dot4 y x := by
  simp only [dot4]; ring

private lemma normSq4_sub (x y : R4) :
    normSq4 (x - y) = normSq4 x + normSq4 y - 2 * dot4 x y := by
  simp only [normSq4, dot4, Pi.sub_apply]; ring

private lemma dot4_le_one {x y : R4} (hx : x ∈ unitSphere3) (hy : y ∈ unitSphere3) :
    -1 ≤ dot4 x y ∧ dot4 x y ≤ 1 := by
  change normSq4 x = 1 at hx
  change normSq4 y = 1 at hy
  have h1 : 0 ≤ normSq4 (x - y) := by
    simp only [normSq4, Pi.sub_apply]; positivity
  have h2 : 0 ≤ normSq4 (x + y) := by
    simp only [normSq4, Pi.add_apply]; positivity
  have he1 : normSq4 (x - y) = 2 - 2 * dot4 x y := by
    simp only [normSq4, dot4, Pi.sub_apply] at hx hy ⊢; linarith only [hx, hy]
  have he2 : normSq4 (x + y) = 2 + 2 * dot4 x y := by
    simp only [normSq4, dot4, Pi.add_apply] at hx hy ⊢; linarith only [hx, hy]
  constructor <;> linarith only [h1, h2, he1, he2]

private def toEuc : R4 ≃ₗ[ℝ] Euc4 :=
  (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm

private lemma norm_sq_toEuc (x : R4) : ‖toEuc x‖ ^ 2 = normSq4 x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, normSq4]
  rfl

private lemma mem_unitSphere3_iff_euc (x : R4) :
    x ∈ unitSphere3 ↔ toEuc x ∈ Metric.sphere (0 : Euc4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change normSq4 x = 1 ↔ ‖toEuc x‖ = 1
  rw [← norm_sq_toEuc]
  constructor
  · intro h
    have h1 : ‖toEuc x‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1
  · intro h; rw [h, one_pow]

private def sphereHomeo : Metric.sphere (0 : Euc4) 1 ≃ₜ unitSphere3 where
  toFun y := ⟨toEuc.symm y.1, by
    rw [mem_unitSphere3_iff_euc, toEuc.apply_symm_apply]; exact y.2⟩
  invFun x := ⟨toEuc x.1, (mem_unitSphere3_iff_euc x.1).mp x.2⟩
  left_inv y := Subtype.ext (toEuc.apply_symm_apply y.1)
  right_inv x := Subtype.ext (toEuc.symm_apply_apply x.1)
  continuous_toFun :=
    ((LinearMap.continuous_of_finiteDimensional toEuc.symm.toLinearMap).comp
      continuous_subtype_val).subtype_mk (fun y => by
        change toEuc.symm y.1 ∈ unitSphere3
        rw [mem_unitSphere3_iff_euc, toEuc.apply_symm_apply]; exact y.2)
  continuous_invFun :=
    ((LinearMap.continuous_of_finiteDimensional toEuc.toLinearMap).comp
      continuous_subtype_val).subtype_mk (fun x => (mem_unitSphere3_iff_euc x.1).mp x.2)

private lemma isCompact_unitSphere3 : IsCompact unitSphere3 := by
  have h : unitSphere3 = toEuc.symm '' Metric.sphere (0 : Euc4) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨toEuc x, (mem_unitSphere3_iff_euc x).mp hx, toEuc.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_unitSphere3_iff_euc, toEuc.apply_symm_apply]
      exact hy
  rw [h]
  exact (isCompact_sphere (0 : Euc4) 1).image
    (LinearMap.continuous_of_finiteDimensional toEuc.symm.toLinearMap)

private instance instCompactSpaceUnitSphere3 : CompactSpace unitSphere3 :=
  isCompact_iff_compactSpace.mp isCompact_unitSphere3

private def sphereMeas : Measure unitSphere3 :=
  Measure.map sphereHomeo ((volume : Measure Euc4).toSphere)

private instance instIsFiniteMeasureSphereMeas : IsFiniteMeasure sphereMeas :=
  Measure.isFiniteMeasure_map ((volume : Measure Euc4).toSphere) sphereHomeo

private lemma sphereMeas_open_pos {U : Set unitSphere3} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < sphereMeas U := by
  rw [sphereMeas, Measure.map_apply sphereHomeo.measurable hU.measurableSet]
  set V : Set (Metric.sphere (0 : Euc4) 1) := sphereHomeo ⁻¹' U
  have hV_open : IsOpen V := hU.preimage sphereHomeo.continuous
  obtain ⟨x₀, hx₀⟩ := hne
  let y₀ : Metric.sphere (0 : Euc4) 1 := sphereHomeo.symm x₀
  have hy₀ : y₀ ∈ V := by
    change sphereHomeo (sphereHomeo.symm x₀) ∈ U
    simpa using hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀
  rw [(volume : Measure Euc4).toSphere_apply' hV_open.measurableSet]
  set δ : ℝ := min (1 / 4) (r / 9)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hsub : Metric.ball ((1 / 2 : ℝ) • y₀.1) δ ⊆ Ioo (0 : ℝ) 1 • ((↑) '' V) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hy₀_norm : ‖y₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp y₀.2
    have hhalf_norm : ‖(1 / 2 : ℝ) • y₀.1‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hy₀_norm, mul_one]
    have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ2 : δ ≤ r / 9 := min_le_right _ _
    have habs : |‖w‖ - 1 / 2| < δ := by
      rw [← hhalf_norm]
      exact lt_of_le_of_lt (abs_norm_sub_norm_le w ((1 / 2 : ℝ) • y₀.1)) hw
    have hw_lo : 1 / 4 < ‖w‖ := by linarith only [(abs_lt.mp habs).1, hδ1]
    have hw_hi : ‖w‖ < 3 / 4 := by linarith only [(abs_lt.mp habs).2, hδ1]
    have hw_pos : 0 < ‖w‖ := by linarith only [hw_lo]
    let u : Metric.sphere (0 : Euc4) 1 := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']⟩
    have hu_dist : dist u y₀ < r := by
      change ‖u.1 - y₀.1‖ < r
      have hrewrite : u.1 - y₀.1 = ‖w‖⁻¹ • ((w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1) := by
        calc
          u.1 - y₀.1 = ‖w‖⁻¹ • w - (‖w‖⁻¹ * ‖w‖) • y₀.1 := by
            simp only [u, inv_mul_cancel₀ hw_pos.ne', one_smul]
          _ = ‖w‖⁻¹ • ((w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1) := by
            module
      rw [hrewrite, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      have htri : ‖(w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1‖ ≤
          ‖w - (1 / 2 : ℝ) • y₀.1‖ + |1 / 2 - ‖w‖| := by
        calc
          ‖(w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1‖
              ≤ ‖w - (1 / 2 : ℝ) • y₀.1‖ + ‖(1 / 2 - ‖w‖) • y₀.1‖ := norm_add_le _ _
          _ = ‖w - (1 / 2 : ℝ) • y₀.1‖ + |1 / 2 - ‖w‖| := by
                rw [norm_smul, Real.norm_eq_abs, hy₀_norm, mul_one]
      have h12 : |1 / 2 - ‖w‖| < δ := by rwa [abs_sub_comm]
      have hinv : ‖w‖⁻¹ < 4 := by
        rw [inv_lt_comm₀ hw_pos (by norm_num)]
        linarith only [hw_lo]
      have hsum : ‖(w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1‖ < 2 * δ := by
        linarith only [htri, hw, h12]
      have hprod : ‖w‖⁻¹ * ‖(w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1‖ < 4 * (2 * δ) := by
        nlinarith only [hinv, hsum, hw_pos, norm_nonneg ((w - (1 / 2 : ℝ) • y₀.1) + (1 / 2 - ‖w‖) • y₀.1)]
      linarith only [hprod, hδ2, hr]
    refine ⟨‖w‖, ⟨hw_pos, by linarith only [hw_hi]⟩, u.1, ⟨u, hball hu_dist, rfl⟩, ?_⟩
    simp only [u, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  have hball_pos : 0 < (volume : Measure Euc4) (Metric.ball ((1 / 2 : ℝ) • y₀.1) δ) :=
    isOpen_ball.measure_pos volume (nonempty_ball.mpr hδ)
  have hcone_pos : 0 < (volume : Measure Euc4) (Ioo (0 : ℝ) 1 • ((↑) '' V)) :=
    lt_of_lt_of_le hball_pos (measure_mono hsub)
  have hdim_pos : (0 : ENNReal) < (Module.finrank ℝ Euc4 : ENNReal) := by
    have : Module.finrank ℝ Euc4 = 4 := finrank_euclideanSpace_fin
    rw [this]; norm_num
  exact ENNReal.mul_pos hdim_pos.ne' hcone_pos.ne'

private lemma integral_pos_of_cont_nonneg {g : unitSphere3 → ℝ} (hg : Continuous g)
    (hnn : ∀ x, 0 ≤ g x) {x₀ : unitSphere3} (hpos : 0 < g x₀) :
    0 < ∫ x, g x ∂sphereMeas := by
  set c : ℝ := g x₀ / 2
  have hc : 0 < c := by positivity
  set U : Set unitSphere3 := {x | c < g x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg
  have hU_ne : U.Nonempty := ⟨x₀, by change g x₀ / 2 < g x₀; linarith only [hpos]⟩
  have hU_pos : 0 < (sphereMeas U).toReal :=
    ENNReal.toReal_pos (sphereMeas_open_pos hU_open hU_ne).ne' (measure_ne_top _ _)
  have hint : Integrable g sphereMeas := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have h1 : ∫ x in U, c ∂sphereMeas ≤ ∫ x in U, g x ∂sphereMeas :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
      hU_open.measurableSet (fun x hx => le_of_lt hx)
  have h2 : ∫ x in U, g x ∂sphereMeas ≤ ∫ x, g x ∂sphereMeas :=
    setIntegral_le_integral hint (ae_of_all _ hnn)
  have h3 : ∫ _ in U, c ∂sphereMeas = (sphereMeas U).toReal * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have h4 : 0 < (sphereMeas U).toReal * c := mul_pos hU_pos hc
  linarith only [h1, h2, h3, h4]

private lemma volume_preimage_ortho (T : R4 ≃ₗ[ℝ] R4) (hT : ∀ x, normSq4 (T x) = normSq4 x)
    (s : Set Euc4) :
    let Te : Euc4 ≃ₗ[ℝ] Euc4 := toEuc.symm.trans (T.trans toEuc)
    (volume : Measure Euc4) (Te ⁻¹' s) = volume s := by
  intro Te
  have hnorm : ∀ y : Euc4, ‖Te y‖ = ‖y‖ := by
    intro y
    have hsq : ‖Te y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖toEuc (T (toEuc.symm y))‖ ^ 2 = ‖y‖ ^ 2
      rw [norm_sq_toEuc, hT, ← norm_sq_toEuc, toEuc.apply_symm_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hball : Te ⁻¹' ball (0 : Euc4) 1 = ball 0 1 := by
    ext y
    simp only [mem_preimage, mem_ball, dist_zero_right, hnorm]
  have hmeas_ball := Measure.addHaar_preimage_linearEquiv (volume : Measure Euc4) Te (ball 0 1)
  rw [hball] at hmeas_ball
  have hb_ne0 : (volume : Measure Euc4) (ball 0 1) ≠ 0 :=
    isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one)
  have hb_netop : (volume : Measure Euc4) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdet : ENNReal.ofReal |LinearMap.det (Te.symm : Euc4 →ₗ[ℝ] Euc4)| = 1 := by
    have hmul :
        ENNReal.ofReal |LinearMap.det (Te.symm : Euc4 →ₗ[ℝ] Euc4)| *
          volume (ball (0 : Euc4) 1) =
        1 * volume (ball (0 : Euc4) 1) := by
      rw [one_mul]; exact hmeas_ball.symm
    exact (ENNReal.mul_left_inj hb_ne0 hb_netop).mp hmul
  rw [Measure.addHaar_preimage_linearEquiv (volume : Measure Euc4) Te s, hdet, one_mul]

private lemma measurePreserving_ortho (T : R4 ≃ₗ[ℝ] R4) (hT : ∀ x, normSq4 (T x) = normSq4 x) :
    let TS : unitSphere3 → unitSphere3 := fun x =>
      ⟨T x.1, by change normSq4 (T x.1) = 1; rw [hT]; exact x.2⟩
    MeasurePreserving TS sphereMeas sphereMeas := by
  intro TS
  let Te : Euc4 ≃ₗ[ℝ] Euc4 := toEuc.symm.trans (T.trans toEuc)
  have hnorm : ∀ y : Euc4, ‖Te y‖ = ‖y‖ := by
    intro y
    have hsq : ‖Te y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖toEuc (T (toEuc.symm y))‖ ^ 2 = ‖y‖ ^ 2
      rw [norm_sq_toEuc, hT, ← norm_sq_toEuc, toEuc.apply_symm_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let TeS : Metric.sphere (0 : Euc4) 1 → Metric.sphere (0 : Euc4) 1 := fun y =>
    ⟨Te y.1, by rw [mem_sphere_zero_iff_norm, hnorm]; exact mem_sphere_zero_iff_norm.mp y.2⟩
  have hTe_cont : Continuous Te := LinearMap.continuous_of_finiteDimensional Te.toLinearMap
  have hTeS_cont : Continuous TeS := (hTe_cont.comp continuous_subtype_val).subtype_mk _
  have hTS_cont : Continuous TS :=
    ((LinearMap.continuous_of_finiteDimensional T.toLinearMap).comp
      continuous_subtype_val).subtype_mk _
  have hcomm : TS ∘ sphereHomeo = sphereHomeo ∘ TeS := by
    ext y j
    change T (toEuc.symm y.1) j = toEuc.symm (toEuc (T (toEuc.symm y.1))) j
    rw [toEuc.symm_apply_apply]
  have hTeS_pres : MeasurePreserving TeS (volume : Measure Euc4).toSphere
      (volume : Measure Euc4).toSphere := by
    refine ⟨hTeS_cont.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hTeS_cont.measurable hs,
      (volume : Measure Euc4).toSphere_apply' (hs.preimage hTeS_cont.measurable),
      (volume : Measure Euc4).toSphere_apply' hs]
    have hcone :
        Ioo (0 : ℝ) 1 • ((↑) '' (TeS ⁻¹' s)) = Te ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext x
      constructor
      · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨r, hr, (TeS z).1, ⟨TeS z, hz, rfl⟩, (map_smul Te r z.1).symm⟩
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, hTx⟩
        let z : Metric.sphere (0 : Euc4) 1 := ⟨Te.symm u.1, by
          rw [mem_sphere_zero_iff_norm]
          have hn := hnorm (Te.symm u.1)
          rw [Te.apply_symm_apply] at hn
          rw [← hn]
          exact mem_sphere_zero_iff_norm.mp u.2⟩
        have hTeS_z : TeS z = u := Subtype.ext (Te.apply_symm_apply u.1)
        refine ⟨r, hr, z.1, ⟨z, by simpa [hTeS_z] using hu, rfl⟩, ?_⟩
        apply Te.injective
        rw [map_smul, show Te z.1 = u.1 from Te.apply_symm_apply u.1]
        exact hTx
    rw [hcone, volume_preimage_ortho T hT]
  refine ⟨hTS_cont.measurable, ?_⟩
  rw [sphereMeas, Measure.map_map hTS_cont.measurable sphereHomeo.measurable, hcomm,
    ← Measure.map_map sphereHomeo.measurable hTeS_cont.measurable, hTeS_pres.map_eq]

private lemma integral_ortho_comp (T : R4 ≃ₗ[ℝ] R4) (hT : ∀ x, normSq4 (T x) = normSq4 x)
    (g : R4 → ℝ) :
    ∫ x : unitSphere3, g (T x.1) ∂sphereMeas = ∫ x : unitSphere3, g x.1 ∂sphereMeas := by
  let TS : unitSphere3 → unitSphere3 := fun x =>
    ⟨T x.1, by change normSq4 (T x.1) = 1; rw [hT]; exact x.2⟩
  let TSinv : unitSphere3 → unitSphere3 := fun x =>
    ⟨T.symm x.1, by
      change normSq4 (T.symm x.1) = 1
      have h := hT (T.symm x.1)
      rw [T.apply_symm_apply] at h
      rw [← h]; exact x.2⟩
  let eS : unitSphere3 ≃ᵐ unitSphere3 :=
    { toFun := TS
      invFun := TSinv
      left_inv := fun x => Subtype.ext (T.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (T.apply_symm_apply x.1)
      measurable_toFun := ((LinearMap.continuous_of_finiteDimensional T.toLinearMap).comp
        continuous_subtype_val).subtype_mk _ |>.measurable
      measurable_invFun := ((LinearMap.continuous_of_finiteDimensional T.symm.toLinearMap).comp
        continuous_subtype_val).subtype_mk _ |>.measurable }
  have hmp : MeasurePreserving eS sphereMeas sphereMeas := measurePreserving_ortho T hT
  exact hmp.integral_comp' (g := fun x : unitSphere3 => g x.1)

-- ### 1-parameter rotation groups generated by the left-invariant frame

private def frameCLM (a : Fin 3) : R4 →L[ℝ] R4 :=
  LinearMap.toContinuousLinearMap
    { toFun := frameVec a
      map_add' := fun x y => by
        ext j; fin_cases a <;> fin_cases j <;> (simp only [frameVec, Pi.add_apply]; try ring)
      map_smul' := fun c x => by
        ext j; fin_cases a <;> fin_cases j <;>
          (simp only [frameVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; try ring) }

private lemma frameVec_sq (a : Fin 3) (x : R4) : frameVec a (frameVec a x) = -x := by
  ext j; fin_cases a <;> fin_cases j <;> simp [frameVec]

private def rotLinear (a : Fin 3) (t : ℝ) : R4 →ₗ[ℝ] R4 where
  toFun x := Real.cos t • x + Real.sin t • frameVec a x
  map_add' x y := by
    rw [show frameVec a (x + y) = frameVec a x + frameVec a y from (frameCLM a).map_add x y]
    module
  map_smul' c x := by
    rw [show frameVec a (c • x) = c • frameVec a x from (frameCLM a).map_smul c x]
    simp only [RingHom.id_apply]
    module

private def rotEquiv (a : Fin 3) (t : ℝ) : R4 ≃ₗ[ℝ] R4 :=
  LinearEquiv.ofLinearMap (rotLinear a t) (rotLinear a (-t))
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotLinear, LinearMap.coe_mk,
        AddHom.coe_mk, Real.cos_neg, Real.sin_neg]
      rw [show frameVec a (Real.cos t • x + (-Real.sin t) • frameVec a x) =
          Real.cos t • frameVec a x + (-Real.sin t) • frameVec a (frameVec a x) from by
        rw [show frameVec a _ = (frameCLM a) _ from rfl, map_add, map_smul, map_smul]; rfl]
      rw [frameVec_sq]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have hsc := Real.sin_sq_add_cos_sq t
      have hf : Real.cos t * (Real.cos t * x j + -Real.sin t * frameVec a x j) +
          Real.sin t * (Real.cos t * frameVec a x j + -Real.sin t * -x j) - x j =
          (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) * x j := by ring
      rw [hsc, sub_self, zero_mul] at hf
      linarith only [hf])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rotLinear, LinearMap.coe_mk,
        AddHom.coe_mk, Real.cos_neg, Real.sin_neg]
      rw [show frameVec a (Real.cos t • x + Real.sin t • frameVec a x) =
          Real.cos t • frameVec a x + Real.sin t • frameVec a (frameVec a x) from by
        rw [show frameVec a _ = (frameCLM a) _ from rfl, map_add, map_smul, map_smul]; rfl]
      rw [frameVec_sq]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      have hsc := Real.sin_sq_add_cos_sq t
      have hf : Real.cos t * (Real.cos t * x j + Real.sin t * frameVec a x j) +
          -Real.sin t * (Real.cos t * frameVec a x j + Real.sin t * -x j) - x j =
          (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) * x j := by ring
      rw [hsc, sub_self, zero_mul] at hf
      linarith only [hf])

private lemma normSq4_rotEquiv (a : Fin 3) (t : ℝ) (x : R4) :
    normSq4 (rotEquiv a t x) = normSq4 x := by
  have hsc := Real.sin_sq_add_cos_sq t
  change normSq4 (Real.cos t • x + Real.sin t • frameVec a x) = normSq4 x
  fin_cases a
  · simp only [normSq4, frameVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hf : (Real.cos t * x 0 + Real.sin t * -x 1) ^ 2 +
        (Real.cos t * x 1 + Real.sin t * x 0) ^ 2 +
        (Real.cos t * x 2 + Real.sin t * x 3) ^ 2 +
        (Real.cos t * x 3 + Real.sin t * -x 2) ^ 2 -
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
        (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    rw [hsc, sub_self, zero_mul] at hf; linarith only [hf]
  · simp only [normSq4, frameVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hf : (Real.cos t * x 0 + Real.sin t * -x 2) ^ 2 +
        (Real.cos t * x 1 + Real.sin t * -x 3) ^ 2 +
        (Real.cos t * x 2 + Real.sin t * x 0) ^ 2 +
        (Real.cos t * x 3 + Real.sin t * x 1) ^ 2 -
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
        (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    rw [hsc, sub_self, zero_mul] at hf; linarith only [hf]
  · simp only [normSq4, frameVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hf : (Real.cos t * x 0 + Real.sin t * -x 3) ^ 2 +
        (Real.cos t * x 1 + Real.sin t * x 2) ^ 2 +
        (Real.cos t * x 2 + Real.sin t * -x 1) ^ 2 +
        (Real.cos t * x 3 + Real.sin t * x 0) ^ 2 -
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) =
        (Real.sin t ^ 2 + Real.cos t ^ 2 - 1) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
    rw [hsc, sub_self, zero_mul] at hf; linarith only [hf]

private lemma dot4_rotEquiv (a : Fin 3) (t : ℝ) (x y : R4) :
    dot4 (rotEquiv a t x) y = dot4 x (rotEquiv a (-t) y) := by
  change dot4 (Real.cos t • x + Real.sin t • frameVec a x) y =
    dot4 x (Real.cos (-t) • y + Real.sin (-t) • frameVec a y)
  rw [Real.cos_neg, Real.sin_neg]
  fin_cases a <;> simp only [dot4, frameVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma hasDerivAt_rotEquiv (a : Fin 3) (x : R4) (t : ℝ) :
    HasDerivAt (fun s => rotEquiv a s x)
      ((-Real.sin t) • x + Real.cos t • frameVec a x) t := by
  rw [hasDerivAt_pi]
  intro j
  change HasDerivAt (fun s => Real.cos s * x j + Real.sin s * frameVec a x j)
    ((-Real.sin t) * x j + Real.cos t * frameVec a x j) t
  exact ((Real.hasDerivAt_cos t).mul_const (x j)).add
    ((Real.hasDerivAt_sin t).mul_const (frameVec a x j))

private lemma hasDerivAt_comp_rot (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) (t : ℝ) :
    HasDerivAt (fun s => f (rotEquiv a s x))
      (fderiv ℝ f (rotEquiv a t x) ((-Real.sin t) • x + Real.cos t • frameVec a x)) t := by
  have hdf : HasFDerivAt f (fderiv ℝ f (rotEquiv a t x)) (rotEquiv a t x) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  exact hdf.comp_hasDerivAt t (hasDerivAt_rotEquiv a x t)

private lemma contDiff_frameDeriv (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (frameDeriv a f) := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hfd.clm_apply (frameCLM a).contDiff

private lemma frameDeriv_add (a : Fin 3) {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y + g y) x = frameDeriv a f x + frameDeriv a g x := by
  unfold frameDeriv
  change (fderiv ℝ (f + g) x) (frameVec a x) = _
  rw [((hf.differentiable (by simp) x).hasFDerivAt.add (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

private lemma frameDeriv_mul (a : Fin 3) {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) (x : R4) :
    frameDeriv a (fun y => f y * g y) x =
      frameDeriv a f x * g x + f x * frameDeriv a g x := by
  unfold frameDeriv
  change (fderiv ℝ (f * g) x) (frameVec a x) = _
  rw [((hf.differentiable (by simp) x).hasFDerivAt.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma diffQuot_rot_bound (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∃ M : ℝ, ∀ (n : ℕ) (x : unitSphere3),
      ‖(f (rotEquiv a (1 / ((n : ℝ) + 1)) x.1) - f x.1) / (1 / ((n : ℝ) + 1))‖ ≤ M := by
  let D : ℝ × unitSphere3 → ℝ := fun p =>
    fderiv ℝ f (rotEquiv a p.1 p.2.1) ((-Real.sin p.1) • p.2.1 + Real.cos p.1 • frameVec a p.2.1)
  have hrot_cont : Continuous (fun p : ℝ × unitSphere3 => rotEquiv a p.1 p.2.1) := by
    change Continuous (fun p : ℝ × unitSphere3 =>
      Real.cos p.1 • p.2.1 + Real.sin p.1 • frameVec a p.2.1)
    exact ((Real.continuous_cos.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).add
      ((Real.continuous_sin.comp continuous_fst).smul
        ((frameCLM a).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hvec_cont : Continuous (fun p : ℝ × unitSphere3 =>
      (-Real.sin p.1) • p.2.1 + Real.cos p.1 • frameVec a p.2.1) :=
    (((Real.continuous_sin.comp continuous_fst).neg).smul (continuous_subtype_val.comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst).smul
        ((frameCLM a).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hD_cont : Continuous D :=
    ((hf.continuous_fderiv (by simp)).comp hrot_cont).clm_apply hvec_cont
  have hK : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (univ : Set unitSphere3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hD_cont.continuousOn
  refine ⟨max M 0, fun n x => ?_⟩
  set h : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hh_le1 : h ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hrot0 : rotEquiv a 0 x.1 = x.1 := by
    change Real.cos 0 • x.1 + Real.sin 0 • frameVec a x.1 = x.1
    simp
  have hmvt : ‖(fun s => f (rotEquiv a s x.1)) h - (fun s => f (rotEquiv a s x.1)) 0‖ ≤
      max M 0 * ‖h - 0‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => f (rotEquiv a s x.1))
      (s := Icc (0 : ℝ) h)
    · intro t _
      exact (hasDerivAt_comp_rot a hf x.1 t).differentiableAt
    · intro t ht
      rw [(hasDerivAt_comp_rot a hf x.1 t).deriv]
      have htK : (t, x) ∈ (Icc (0 : ℝ) 1) ×ˢ (univ : Set unitSphere3) :=
        ⟨⟨ht.1, ht.2.trans hh_le1⟩, trivial⟩
      exact le_trans (hM (t, x) htK) (le_max_left M 0)
    · exact convex_Icc 0 h
    · exact ⟨le_rfl, hh_pos.le⟩
    · exact ⟨hh_pos.le, le_rfl⟩
  dsimp only at hmvt
  rw [hrot0, sub_zero, Real.norm_of_nonneg hh_pos.le] at hmvt
  rw [norm_div, Real.norm_of_nonneg hh_pos.le, div_le_iff₀ hh_pos]
  exact hmvt

private lemma tendsto_diffQuot_rot (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) (x : R4) :
    Tendsto (fun n : ℕ =>
      (f (rotEquiv a (1 / ((n : ℝ) + 1)) x) - f x) / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (frameDeriv a f x)) := by
  have hd := hasDerivAt_comp_rot a hf x 0
  have hrot0 : rotEquiv a 0 x = x := by
    change Real.cos 0 • x + Real.sin 0 • frameVec a x = x; simp
  have hvec0 : (-Real.sin 0) • x + Real.cos 0 • frameVec a x = frameVec a x := by simp
  rw [hrot0, hvec0] at hd
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => ne_of_gt (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))⟩
  have hcomp := hslope.comp hseq
  refine hcomp.congr fun n => ?_
  simp only [Function.comp_apply, zero_add, hrot0, smul_eq_mul, div_eq_inv_mul]

private lemma integral_frameDeriv_eq_zero (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∫ x : unitSphere3, frameDeriv a f x.1 ∂sphereMeas = 0 := by
  let F : ℕ → unitSphere3 → ℝ := fun n x =>
    (f (rotEquiv a (1 / ((n : ℝ) + 1)) x.1) - f x.1) / (1 / ((n : ℝ) + 1))
  obtain ⟨M, hM⟩ := diffQuot_rot_bound a hf
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) sphereMeas := fun n => by
    have hcont : Continuous (F n) := by
      have hrot : Continuous (fun x : unitSphere3 => rotEquiv a (1 / ((n : ℝ) + 1)) x.1) :=
        (LinearMap.continuous_of_finiteDimensional (rotEquiv a _).toLinearMap).comp
          continuous_subtype_val
      exact ((hf.continuous.comp hrot).sub (hf.continuous.comp continuous_subtype_val)).div_const _
    exact hcont.aestronglyMeasurable
  have hlim : Tendsto (fun n => ∫ x : unitSphere3, F n x ∂sphereMeas) atTop
      (𝓝 (∫ x : unitSphere3, frameDeriv a f x.1 ∂sphereMeas)) :=
    tendsto_integral_of_dominated_convergence (fun _ => M) hF_meas
      (integrable_const M) (fun n => ae_of_all _ (hM n))
      (ae_of_all _ fun x => tendsto_diffQuot_rot a hf x.1)
  have hzero : ∀ n, ∫ x : unitSphere3, F n x ∂sphereMeas = 0 := fun n => by
    have hcont1 : Continuous (fun x : unitSphere3 => f (rotEquiv a (1 / ((n : ℝ) + 1)) x.1)) :=
      hf.continuous.comp ((LinearMap.continuous_of_finiteDimensional (rotEquiv a _).toLinearMap).comp
        continuous_subtype_val)
    have hcont2 : Continuous (fun x : unitSphere3 => f x.1) :=
      hf.continuous.comp continuous_subtype_val
    have hi1 : Integrable (fun x : unitSphere3 => f (rotEquiv a (1 / ((n : ℝ) + 1)) x.1)) sphereMeas :=
      hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : unitSphere3 => f x.1) sphereMeas :=
      hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ x : unitSphere3, (f (rotEquiv a (1 / ((n : ℝ) + 1)) x.1) - f x.1) / _ ∂sphereMeas = 0
    rw [integral_div, integral_sub hi1 hi2,
      integral_ortho_comp (rotEquiv a (1 / ((n : ℝ) + 1))) (normSq4_rotEquiv a _), sub_self, zero_div]
  have hconst : Tendsto (fun n => ∫ x : unitSphere3, F n x ∂sphereMeas) atTop (𝓝 0) := by
    simp only [hzero]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

private lemma integral_ibp_frame (a : Fin 3) {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ∫ x : unitSphere3, f x.1 * frameDeriv a g x.1 ∂sphereMeas =
      -(∫ x : unitSphere3, frameDeriv a f x.1 * g x.1 ∂sphereMeas) := by
  have h0 := integral_frameDeriv_eq_zero a (hf.mul hg)
  have hpt : (fun x : unitSphere3 => frameDeriv a (fun y => f y * g y) x.1) =
      fun x : unitSphere3 => frameDeriv a f x.1 * g x.1 + f x.1 * frameDeriv a g x.1 :=
    funext fun x => frameDeriv_mul a hf hg x.1
  rw [hpt] at h0
  have hi1 : Integrable (fun x : unitSphere3 => frameDeriv a f x.1 * g x.1) sphereMeas :=
    (((contDiff_frameDeriv a hf).continuous.comp continuous_subtype_val).mul
      (hg.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x : unitSphere3 => f x.1 * frameDeriv a g x.1) sphereMeas :=
    ((hf.continuous.comp continuous_subtype_val).mul
      ((contDiff_frameDeriv a hg).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi1 hi2] at h0
  linarith only [h0]

private lemma integral_scalar_ibp {f g : R4 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ∫ x : unitSphere3, f x.1 * (-d2 (d0 g) x.1) ∂sphereMeas =
      ∫ x : unitSphere3, ∑ a : Fin 3, frameDeriv a f x.1 * frameDeriv a g x.1 ∂sphereMeas := by
  have hpt : (fun x : unitSphere3 => f x.1 * (-d2 (d0 g) x.1)) =
      fun x : unitSphere3 => ∑ a : Fin 3, -(f x.1 * frameDeriv a (frameDeriv a g) x.1) := by
    funext x
    change f x.1 * (-(frameDeriv 0 (frameDeriv 0 g) x.1 +
      frameDeriv 1 (frameDeriv 1 g) x.1 + frameDeriv 2 (frameDeriv 2 g) x.1)) = _
    simp only [Fin.sum_univ_three]
    ring
  rw [hpt, integral_finsetSum _ (fun a _ => by
    exact ((((hf.continuous.comp continuous_subtype_val).mul
      ((contDiff_frameDeriv a (contDiff_frameDeriv a hg)).continuous.comp
        continuous_subtype_val)).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))]
  rw [integral_finsetSum _ (fun a _ => by
    exact ((((contDiff_frameDeriv a hf).continuous.comp continuous_subtype_val).mul
      ((contDiff_frameDeriv a hg).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_neg, integral_ibp_frame a hf (contDiff_frameDeriv a hg), neg_neg]

-- ### Left quaternion multiplication and zonal polynomial approximation

private def qMulLinear (q : R4) : R4 →ₗ[ℝ] R4 where
  toFun x j := match j with
    | 0 => q 0 * x 0 - q 1 * x 1 - q 2 * x 2 - q 3 * x 3
    | 1 => q 0 * x 1 + q 1 * x 0 + q 2 * x 3 - q 3 * x 2
    | 2 => q 0 * x 2 - q 1 * x 3 + q 2 * x 0 + q 3 * x 1
    | 3 => q 0 * x 3 + q 1 * x 2 - q 2 * x 1 + q 3 * x 0
  map_add' x y := by ext j; fin_cases j <;> simp only [Pi.add_apply] <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

private def qConj (q : R4) : R4 := fun j => match j with
  | 0 => q 0 | 1 => -q 1 | 2 => -q 2 | 3 => -q 3

private def qMulEquiv (q : unitSphere3) : R4 ≃ₗ[ℝ] R4 :=
  LinearEquiv.ofLinearMap (qMulLinear q.1) (qMulLinear (qConj q.1))
    (LinearMap.ext fun x => by
      have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
      ext j
      fin_cases j
      · change (q.1 0 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) -
            q.1 1 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) -
            q.1 2 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 3 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0)) = x 0
        have hf : (q.1 0 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) -
            q.1 1 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) -
            q.1 2 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 3 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 0 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) +
            q.1 1 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) +
            q.1 2 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) -
            q.1 3 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1)) = x 1
        have hf : (q.1 0 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) +
            q.1 1 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) +
            q.1 2 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) -
            q.1 3 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 1 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 1 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) +
            q.1 2 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) +
            q.1 3 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2)) = x 2
        have hf : (q.1 0 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 1 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) +
            q.1 2 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3) +
            q.1 3 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 2 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) +
            q.1 1 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 2 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) +
            q.1 3 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3)) = x 3
        have hf : (q.1 0 * (q.1 0 * x 3 + -q.1 1 * x 2 - -q.1 2 * x 1 + -q.1 3 * x 0) +
            q.1 1 * (q.1 0 * x 2 - -q.1 1 * x 3 + -q.1 2 * x 0 + -q.1 3 * x 1) -
            q.1 2 * (q.1 0 * x 1 + -q.1 1 * x 0 + -q.1 2 * x 3 - -q.1 3 * x 2) +
            q.1 3 * (q.1 0 * x 0 - -q.1 1 * x 1 - -q.1 2 * x 2 - -q.1 3 * x 3)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 3 := by ring
        rw [hf, hq, one_mul])
    (LinearMap.ext fun x => by
      have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
      ext j
      fin_cases j
      · change (q.1 0 * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) -
            (-q.1 1) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) -
            (-q.1 2) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 3) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0)) = x 0
        have hf : (q.1 0 * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) -
            (-q.1 1) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) -
            (-q.1 2) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 3) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 0 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) +
            (-q.1 1) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) +
            (-q.1 2) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) -
            (-q.1 3) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1)) = x 1
        have hf : (q.1 0 * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) +
            (-q.1 1) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) +
            (-q.1 2) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) -
            (-q.1 3) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 1 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 1) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) +
            (-q.1 2) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) +
            (-q.1 3) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2)) = x 2
        have hf : (q.1 0 * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 1) * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) +
            (-q.1 2) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) +
            (-q.1 3) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 2 := by ring
        rw [hf, hq, one_mul]
      · change (q.1 0 * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) +
            (-q.1 1) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 2) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) +
            (-q.1 3) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3)) = x 3
        have hf : (q.1 0 * (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) +
            (-q.1 1) * (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) -
            (-q.1 2) * (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) +
            (-q.1 3) * (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3)) =
            (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) * x 3 := by ring
        rw [hf, hq, one_mul])

private lemma normSq4_qMulEquiv (q : unitSphere3) (x : R4) :
    normSq4 (qMulEquiv q x) = normSq4 x := by
  have hq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := q.2
  change normSq4 (qMulLinear q.1 x) = normSq4 x
  simp only [normSq4, qMulLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hf :
      (q.1 0 * x 0 - q.1 1 * x 1 - q.1 2 * x 2 - q.1 3 * x 3) ^ 2 +
      (q.1 0 * x 1 + q.1 1 * x 0 + q.1 2 * x 3 - q.1 3 * x 2) ^ 2 +
      (q.1 0 * x 2 - q.1 1 * x 3 + q.1 2 * x 0 + q.1 3 * x 1) ^ 2 +
      (q.1 0 * x 3 + q.1 1 * x 2 - q.1 2 * x 1 + q.1 3 * x 0) ^ 2 =
      (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2) *
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by ring
  rw [hf, hq, one_mul]

private def e0 : unitSphere3 :=
  ⟨fun j => match j with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0, by
    change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1; norm_num⟩

private lemma qMulEquiv_e0 (q : unitSphere3) : qMulEquiv q e0.1 = q.1 := by
  ext j; fin_cases j <;> simp [qMulEquiv, qMulLinear, e0]

private lemma dot4_qMulEquiv (q : unitSphere3) (x y : R4) :
    dot4 (qMulEquiv q x) (qMulEquiv q y) = dot4 x y := by
  have h1 := normSq4_qMulEquiv q (x - y)
  rw [map_sub, normSq4_sub, normSq4_sub, normSq4_qMulEquiv, normSq4_qMulEquiv] at h1
  linarith only [h1]

private def zonalKernel (N : ℕ) (x y : R4) : ℝ :=
  ((1 + dot4 x y) / 2) ^ N

private lemma zonalKernel_nonneg (N : ℕ) {x y : R4}
    (hx : x ∈ unitSphere3) (hy : y ∈ unitSphere3) :
    0 ≤ zonalKernel N x y := by
  have h := (dot4_le_one hx hy).1
  unfold zonalKernel
  exact pow_nonneg (by linarith only [h]) N

private lemma zonalKernel_le_one (N : ℕ) {x y : R4}
    (hx : x ∈ unitSphere3) (hy : y ∈ unitSphere3) :
    zonalKernel N x y ≤ 1 := by
  have h := dot4_le_one hx hy
  unfold zonalKernel
  exact pow_le_one₀ (by linarith only [h.1]) (by linarith only [h.2])

private def zonalNorm (N : ℕ) : ℝ :=
  ∫ y : unitSphere3, zonalKernel N e0.1 y.1 ∂sphereMeas

private lemma zonalNorm_pos (N : ℕ) : 0 < zonalNorm N := by
  apply integral_pos_of_cont_nonneg
  · exact (((continuous_const.add
      ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
  · exact fun y => zonalKernel_nonneg N e0.2 y.2
  · show 0 < zonalKernel N e0.1 e0.1
    simp only [zonalKernel, dot4_self]
    have h : normSq4 e0.1 = 1 := e0.2
    rw [h]; norm_num

private lemma integral_zonalKernel (N : ℕ) (x : unitSphere3) :
    ∫ y : unitSphere3, zonalKernel N x.1 y.1 ∂sphereMeas = zonalNorm N := by
  rw [zonalNorm, ← integral_ortho_comp (qMulEquiv x) (normSq4_qMulEquiv x) (fun y => zonalKernel N x.1 y)]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [zonalKernel]
  rw [← qMulEquiv_e0 x, dot4_qMulEquiv]

private def polyApprox (N : ℕ) (f : R4 → ℝ) (x : R4) : ℝ :=
  (zonalNorm N)⁻¹ * ∫ y : unitSphere3, zonalKernel N x y.1 * f y.1 ∂sphereMeas

private lemma polyApprox_isPoly (N : ℕ) {f : R4 → ℝ} (hf : Continuous f) :
    ∃ p : MvPolynomial (Fin 4) ℝ, ∀ x : R4, polyApprox N f x = MvPolynomial.eval x p := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    (((Finset.range (N + 1) ×ˢ Finset.range (N + 1)) ×ˢ
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1))).image
      (fun t => Finsupp.equivFunOnFinite.symm ![t.1.1, t.1.2, t.2.1, t.2.2]))
  let qy : R4 → MvPolynomial (Fin 4) ℝ := fun y =>
    (MvPolynomial.C ((1 : ℝ) / 2) *
      (1 + (MvPolynomial.C (y 0) * MvPolynomial.X 0 + MvPolynomial.C (y 1) * MvPolynomial.X 1 +
      MvPolynomial.C (y 2) * MvPolynomial.X 2 + MvPolynomial.C (y 3) * MvPolynomial.X 3))) ^ N
  have hsupp : ∀ y : R4, (qy y).support ⊆ S := by
    intro y α hα
    have hdeg_lin : ((1 : MvPolynomial (Fin 4) ℝ) + (MvPolynomial.C (y 0) * MvPolynomial.X 0 +
        MvPolynomial.C (y 1) * MvPolynomial.X 1 + MvPolynomial.C (y 2) * MvPolynomial.X 2 +
        MvPolynomial.C (y 3) * MvPolynomial.X 3)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
          · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
        · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp)
    have hdeg_q : (qy y).totalDegree ≤ N := by
      refine le_trans (MvPolynomial.totalDegree_pow _ N) ?_
      have h1 : (MvPolynomial.C ((1 : ℝ) / 2) * ((1 : MvPolynomial (Fin 4) ℝ) +
          (MvPolynomial.C (y 0) * MvPolynomial.X 0 + MvPolynomial.C (y 1) * MvPolynomial.X 1 +
          MvPolynomial.C (y 2) * MvPolynomial.X 2 + MvPolynomial.C (y 3) * MvPolynomial.X 3))).totalDegree ≤ 1 :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (by simpa using hdeg_lin)
      exact (Nat.mul_le_mul_left N h1).trans (mul_one N).le
    have hsum : (∑ i : Fin 4, α i) ≤ N := by
      have hle : α.sum (fun _ k => k) ≤ (qy y).totalDegree :=
        Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ k => k) hα
      have heq : α.sum (fun _ k => k) = ∑ i : Fin 4, α i := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      omega
    have h0 : α 0 < N + 1 := by
      have : α 0 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega
    have h1 : α 1 < N + 1 := by
      have : α 1 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
      omega
    have h2 : α 2 < N + 1 := by
      have : α 2 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 2)
      omega
    have h3 : α 3 < N + 1 := by
      have : α 3 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 3)
      omega
    rw [Finset.mem_image]
    refine ⟨((α 0, α 1), (α 2, α 3)), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    · ext i; fin_cases i <;> rfl
  have heval_qy : ∀ x y : R4, zonalKernel N x y = MvPolynomial.eval x (qy y) := by
    intro x y
    simp only [zonalKernel, qy, dot4, map_pow, map_mul, map_add, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hcont_coeff : ∀ α : Fin 4 →₀ ℕ, Continuous (fun y : R4 => MvPolynomial.coeff α (qy y)) := by
    let basePoly : R4 → MvPolynomial (Fin 4) ℝ := fun y =>
      MvPolynomial.C ((1 : ℝ) / 2) *
        ((1 : MvPolynomial (Fin 4) ℝ) +
          (MvPolynomial.C (y 0) * MvPolynomial.X 0 + MvPolynomial.C (y 1) * MvPolynomial.X 1 +
          MvPolynomial.C (y 2) * MvPolynomial.X 2 + MvPolynomial.C (y 3) * MvPolynomial.X 3))
    have hbase : ∀ (k : ℕ) (α : Fin 4 →₀ ℕ),
        Continuous (fun y : R4 => MvPolynomial.coeff α (basePoly y ^ k)) := by
      intro k
      induction k with
      | zero =>
        intro α
        simp only [pow_zero]
        exact continuous_const
      | succ k ih =>
        intro α
        simp only [pow_succ, MvPolynomial.coeff_mul]
        refine continuous_finsetSum _ fun p _ => (ih p.1).mul ?_
        have hlin : Continuous (fun y : R4 => MvPolynomial.coeff p.2 (basePoly y)) := by
          simp only [basePoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add]
          exact continuous_const.mul (continuous_const.add
            ((((continuous_apply 0).mul continuous_const).add
              ((continuous_apply 1).mul continuous_const)).add
              ((continuous_apply 2).mul continuous_const) |>.add
              ((continuous_apply 3).mul continuous_const)))
        exact hlin
    exact hbase N
  let p : MvPolynomial (Fin 4) ℝ :=
    ∑ α ∈ S, MvPolynomial.monomial α
      ((zonalNorm N)⁻¹ * ∫ y : unitSphere3, MvPolynomial.coeff α (qy y.1) * f y.1 ∂sphereMeas)
  refine ⟨p, fun x => ?_⟩
  simp only [polyApprox, p, map_sum, MvPolynomial.eval_monomial]
  have hpt : (fun y : unitSphere3 => zonalKernel N x y.1 * f y.1) =
      fun y : unitSphere3 => ∑ α ∈ S, (MvPolynomial.coeff α (qy y.1) * f y.1) * ∏ i : Fin 4, x i ^ α i := by
    funext y
    rw [heval_qy x y.1, MvPolynomial.eval_eq']
    have hsum_eq : ∑ α ∈ (qy y.1).support, MvPolynomial.coeff α (qy y.1) * ∏ i : Fin 4, x i ^ α i =
        ∑ α ∈ S, MvPolynomial.coeff α (qy y.1) * ∏ i : Fin 4, x i ^ α i :=
      Finset.sum_subset (hsupp y.1) fun α _ hnot => by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
    rw [hsum_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => by ring
  have hint : ∀ α ∈ S, Integrable (fun y : unitSphere3 =>
      (MvPolynomial.coeff α (qy y.1) * f y.1) * ∏ i : Fin 4, x i ^ α i) sphereMeas := fun α _ =>
    ((((hcont_coeff α).comp continuous_subtype_val).mul (hf.comp continuous_subtype_val)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_mul_const, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  ring

private lemma contDiff_mvPoly_eval (p : MvPolynomial (Fin 4) ℝ) :
    ContDiff ℝ ⊤ (fun x : R4 => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

private lemma polyApprox_rot_comm (N : ℕ) (a : Fin 3) (t : ℝ) (f : R4 → ℝ) (x : R4) :
    polyApprox N f (rotEquiv a t x) = polyApprox N (fun y => f (rotEquiv a t y)) x := by
  unfold polyApprox
  congr 1
  rw [← integral_ortho_comp (rotEquiv a t) (normSq4_rotEquiv a t)
    (fun y => zonalKernel N (rotEquiv a t x) y * f y)]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [zonalKernel, dot4_rotEquiv]
  have hinv : rotEquiv a (-t) (rotEquiv a t y.1) = y.1 := by
    have h := (rotEquiv a t).symm_apply_apply y.1
    exact h
  rw [hinv]

private lemma frameDeriv_polyApprox (N : ℕ) (a : Fin 3) {f : R4 → ℝ} (hf : ContDiff ℝ ⊤ f)
    {x : R4} (hx : x ∈ unitSphere3) :
    frameDeriv a (polyApprox N f) x = polyApprox N (frameDeriv a f) x := by
  obtain ⟨p, hp⟩ := polyApprox_isPoly N hf.continuous
  have hcd : ContDiff ℝ ⊤ (polyApprox N f) := by
    have heq : polyApprox N f = fun y => MvPolynomial.eval y p := funext hp
    rw [heq]; exact contDiff_mvPoly_eval p
  have hlim1 := tendsto_diffQuot_rot a hcd x
  obtain ⟨M, hM⟩ := diffQuot_rot_bound a hf
  let G : ℕ → unitSphere3 → ℝ := fun n y =>
    zonalKernel N x y.1 *
      ((f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1) - f y.1) / (1 / ((n : ℝ) + 1)))
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) sphereMeas := fun n => by
    have hzk : Continuous (fun y : unitSphere3 => zonalKernel N x y.1) :=
      (((continuous_const.add
        ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
    have hrot : Continuous (fun y : unitSphere3 => rotEquiv a (1 / ((n : ℝ) + 1)) y.1) :=
      (LinearMap.continuous_of_finiteDimensional (rotEquiv a _).toLinearMap).comp continuous_subtype_val
    have hdq : Continuous (fun y : unitSphere3 =>
        (f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1) - f y.1) / (1 / ((n : ℝ) + 1))) :=
      ((hf.continuous.comp hrot).sub (hf.continuous.comp continuous_subtype_val)).div_const _
    exact (hzk.mul hdq).aestronglyMeasurable
  have hG_bound : ∀ n, ∀ᵐ y ∂sphereMeas, ‖G n y‖ ≤ max M 0 := fun n => ae_of_all _ fun y => by
    simp only [G, norm_mul]
    have hkn : ‖zonalKernel N x y.1‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (zonalKernel_nonneg N hx y.2)]
      exact zonalKernel_le_one N hx y.2
    have hMn := le_trans (hM n y) (le_max_left M 0)
    have h0 : 0 ≤ ‖zonalKernel N x y.1‖ := norm_nonneg _
    have h1 : 0 ≤ ‖(f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1) - f y.1) / (1 / ((n : ℝ) + 1))‖ :=
      norm_nonneg _
    nlinarith only [hkn, hMn, h0, h1]
  have hG_tendsto : ∀ᵐ y ∂sphereMeas,
      Tendsto (fun n => G n y) atTop (𝓝 (zonalKernel N x y.1 * frameDeriv a f y.1)) :=
    ae_of_all _ fun y => tendsto_const_nhds.mul (tendsto_diffQuot_rot a hf y.1)
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ => max M 0) hG_meas
    (integrable_const (max M 0)) hG_bound hG_tendsto
  have hlim2 : Tendsto (fun n => (zonalNorm N)⁻¹ * ∫ y : unitSphere3, G n y ∂sphereMeas) atTop
      (𝓝 (polyApprox N (frameDeriv a f) x)) :=
    tendsto_const_nhds.mul hlim_int
  have hseq_eq : ∀ n : ℕ,
      (polyApprox N f (rotEquiv a (1 / ((n : ℝ) + 1)) x) - polyApprox N f x) /
        (1 / ((n : ℝ) + 1)) =
      (zonalNorm N)⁻¹ * ∫ y : unitSphere3, G n y ∂sphereMeas := fun n => by
    rw [polyApprox_rot_comm]
    simp only [polyApprox, G]
    have hzk : Continuous (fun y : unitSphere3 => zonalKernel N x y.1) :=
      (((continuous_const.add
        ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
    have hrot : Continuous (fun y : unitSphere3 => rotEquiv a (1 / ((n : ℝ) + 1)) y.1) :=
      (LinearMap.continuous_of_finiteDimensional (rotEquiv a _).toLinearMap).comp continuous_subtype_val
    have hi1 : Integrable (fun y : unitSphere3 =>
        zonalKernel N x y.1 * f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1)) sphereMeas :=
      (hzk.mul (hf.continuous.comp hrot)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : unitSphere3 => zonalKernel N x y.1 * f y.1) sphereMeas :=
      (hzk.mul (hf.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun y : unitSphere3 =>
        zonalKernel N x y.1 * ((f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1) - f y.1) /
          (1 / ((n : ℝ) + 1)))) =
        fun y : unitSphere3 =>
          (zonalKernel N x y.1 * f (rotEquiv a (1 / ((n : ℝ) + 1)) y.1) -
            zonalKernel N x y.1 * f y.1) / (1 / ((n : ℝ) + 1)) := by
      funext y; ring
    rw [hpt, integral_div, integral_sub hi1 hi2]
    ring
  have hlim1' : Tendsto (fun n => (zonalNorm N)⁻¹ * ∫ y : unitSphere3, G n y ∂sphereMeas) atTop
      (𝓝 (frameDeriv a (polyApprox N f) x)) :=
    hlim1.congr hseq_eq
  exact tendsto_nhds_unique hlim1' hlim2

private lemma integral_polyApprox (N : ℕ) {f : R4 → ℝ} (hf : Continuous f) :
    ∫ x : unitSphere3, polyApprox N f x.1 ∂sphereMeas =
      ∫ y : unitSphere3, f y.1 ∂sphereMeas := by
  unfold polyApprox
  rw [integral_const_mul]
  have hcont_prod : Continuous (fun p : unitSphere3 × unitSphere3 =>
      zonalKernel N p.1.1 p.2.1 * f p.2.1) := by
    have hdot : Continuous (fun p : unitSphere3 × unitSphere3 => dot4 p.1.1 p.2.1) := by
      unfold dot4
      refine ((((((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))).add
        (((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)))).add
        (((continuous_apply 2).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)))).add
        (((continuous_apply 3).comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_apply 3).comp (continuous_subtype_val.comp continuous_snd))))
    exact (((continuous_const.add hdot).div_const 2).pow N).mul
      (hf.comp (continuous_subtype_val.comp continuous_snd))
  have hint_prod : Integrable (fun p : unitSphere3 × unitSphere3 =>
      zonalKernel N p.1.1 p.2.1 * f p.2.1) (sphereMeas.prod sphereMeas) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hint_prod]
  have hinner : (fun y : unitSphere3 =>
      ∫ x : unitSphere3, zonalKernel N x.1 y.1 * f y.1 ∂sphereMeas) =
      fun y : unitSphere3 => zonalNorm N * f y.1 := by
    funext y
    rw [integral_mul_const]
    have hsym : (fun x : unitSphere3 => zonalKernel N x.1 y.1) =
        fun x : unitSphere3 => zonalKernel N y.1 x.1 := by
      funext x; simp only [zonalKernel, dot4_comm]
    rw [hsym, integral_zonalKernel N y]
  rw [hinner, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (zonalNorm_pos N).ne', one_mul]

private lemma tendsto_polyApprox_uniform {g : R4 → ℝ} (hg : Continuous g) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : unitSphere3, |polyApprox N g x.1 - g x.1| ≤ ε := by
  intro ε hε
  have huc : UniformContinuous (fun x : unitSphere3 => g x.1) :=
    CompactSpace.uniformContinuous_of_continuous (hg.comp continuous_subtype_val)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  set δ : ℝ := min (δ₀ ^ 2) 1
  have hδ_pos : 0 < δ := lt_min (sq_pos_of_pos hδ₀_pos) one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le_sq : δ ≤ δ₀ ^ 2 := min_le_left _ _
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x : unitSphere3 => g x.1) (hg.comp continuous_subtype_val).continuousOn
  set B : ℝ := max (2 * max M 0) 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg_diff_bound : ∀ x y : unitSphere3, |g y.1 - g x.1| ≤ B := fun x y => by
    have hx : |g x.1| ≤ max M 0 := le_trans (hM x trivial) (le_max_left M 0)
    have hy : |g y.1| ≤ max M 0 := le_trans (hM y trivial) (le_max_left M 0)
    have htri : |g y.1 - g x.1| ≤ |g y.1| + |g x.1| := by
      simpa [sub_eq_add_neg] using abs_add_le (g y.1) (-g x.1)
    have h2 : 2 * max M 0 ≤ B := le_max_left _ _
    linarith only [hx, hy, htri, h2]
  have hclose : ∀ x y : unitSphere3, normSq4 (x.1 - y.1) < δ → |g y.1 - g x.1| ≤ ε / 2 := by
    intro x y hns
    have hdist : dist x y < δ₀ := by
      rw [Subtype.dist_eq, dist_pi_lt_iff hδ₀_pos]
      intro i
      rw [Real.dist_eq]
      have hsq : (x.1 i - y.1 i) ^ 2 ≤ normSq4 (x.1 - y.1) := by
        unfold normSq4
        simp only [Pi.sub_apply]
        have h0 : 0 ≤ (x.1 0 - y.1 0) ^ 2 := sq_nonneg _
        have h1 : 0 ≤ (x.1 1 - y.1 1) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (x.1 2 - y.1 2) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ (x.1 3 - y.1 3) ^ 2 := sq_nonneg _
        fin_cases i
        · change (x.1 0 - y.1 0) ^ 2 ≤ _; linarith only [h0, h1, h2, h3]
        · change (x.1 1 - y.1 1) ^ 2 ≤ _; linarith only [h0, h1, h2, h3]
        · change (x.1 2 - y.1 2) ^ 2 ≤ _; linarith only [h0, h1, h2, h3]
        · change (x.1 3 - y.1 3) ^ 2 ≤ _; linarith only [h0, h1, h2, h3]
      have hlt : |x.1 i - y.1 i| ^ 2 < δ₀ ^ 2 := by
        rw [sq_abs]; exact lt_of_le_of_lt hsq (lt_of_lt_of_le hns hδ_le_sq)
      exact (sq_lt_sq₀ (abs_nonneg _) hδ₀_pos.le).mp hlt
    have hgt := hδ₀ hdist
    rw [Real.dist_eq, abs_sub_comm] at hgt
    exact hgt.le
  set W : Set unitSphere3 := {y : unitSphere3 | normSq4 (e0.1 - y.1) < δ / 2}
  have hW_open : IsOpen W := by
    have hns_cont : Continuous (fun y : unitSphere3 => normSq4 (e0.1 - y.1)) := by
      unfold normSq4
      simp only [Pi.sub_apply]
      refine (((((continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).pow 2).add
        ((continuous_const.sub ((continuous_apply 1).comp continuous_subtype_val)).pow 2)).add
        ((continuous_const.sub ((continuous_apply 2).comp continuous_subtype_val)).pow 2)).add
        ((continuous_const.sub ((continuous_apply 3).comp continuous_subtype_val)).pow 2))
    exact isOpen_lt hns_cont continuous_const
  have hW_ne : W.Nonempty := ⟨e0, by
    change normSq4 (e0.1 - e0.1) < δ / 2
    simp only [sub_self, normSq4, Pi.zero_apply]
    linarith only [hδ_pos]⟩
  have hW_pos : 0 < (sphereMeas W).toReal :=
    ENNReal.toReal_pos (sphereMeas_open_pos hW_open hW_ne).ne' (measure_ne_top _ _)
  have hZ_lb : ∀ N : ℕ, (sphereMeas W).toReal * (1 - δ / 8) ^ N ≤ zonalNorm N := fun N => by
    have hzk_cont : Continuous (fun y : unitSphere3 => zonalKernel N e0.1 y.1) :=
      (((continuous_const.add
        ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
    have hint : Integrable (fun y : unitSphere3 => zonalKernel N e0.1 y.1) sphereMeas :=
      hzk_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmono1 : ∫ _ in W, (1 - δ / 8) ^ N ∂sphereMeas ≤
        ∫ y in W, zonalKernel N e0.1 y.1 ∂sphereMeas := by
      apply setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
        hW_open.measurableSet
      intro y hy
      change normSq4 (e0.1 - y.1) < δ / 2 at hy
      have hdot : dot4 e0.1 y.1 = 1 - normSq4 (e0.1 - y.1) / 2 := by
        have hs := normSq4_sub e0.1 y.1
        have h1 : normSq4 e0.1 = 1 := e0.2
        have h2 : normSq4 y.1 = 1 := y.2
        linarith only [hs, h1, h2]
      have hbase : 1 - δ / 8 ≤ (1 + dot4 e0.1 y.1) / 2 := by linarith only [hdot, hy]
      exact pow_le_pow_left₀ (by linarith only [hδ_le1]) hbase N
    have hmono2 : ∫ y in W, zonalKernel N e0.1 y.1 ∂sphereMeas ≤ zonalNorm N :=
      setIntegral_le_integral hint (ae_of_all _ fun y => zonalKernel_nonneg N e0.2 y.2)
    have hconst : ∫ _ in W, (1 - δ / 8) ^ N ∂sphereMeas =
        (sphereMeas W).toReal * (1 - δ / 8) ^ N := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    linarith only [hmono1, hmono2, hconst]
  set r : ℝ := (1 - δ / 4) / (1 - δ / 8)
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith only [hδ_le1]) (by linarith only [hδ_le1])
  have hr_lt1 : r < 1 := by
    rw [div_lt_one (by linarith only [hδ_le1])]; linarith only [hδ_pos]
  set C : ℝ := (sphereMeas (univ : Set unitSphere3)).toReal * B / (sphereMeas W).toReal
  have hC_nonneg : 0 ≤ C := by positivity
  have hlim : Tendsto (fun N : ℕ => C * r ^ N) atTop (𝓝 (C * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1)
  rw [mul_zero] at hlim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN x => ?_⟩
  have hZ_pos := zonalNorm_pos N
  have hdiff_eq : polyApprox N g x.1 - g x.1 =
      (zonalNorm N)⁻¹ * ∫ y : unitSphere3, zonalKernel N x.1 y.1 * (g y.1 - g x.1) ∂sphereMeas := by
    unfold polyApprox
    have hzk : Continuous (fun y : unitSphere3 => zonalKernel N x.1 y.1) :=
      (((continuous_const.add
        ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
          (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
          (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
    have hi1 : Integrable (fun y : unitSphere3 => zonalKernel N x.1 y.1 * g y.1) sphereMeas :=
      (hzk.mul (hg.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y : unitSphere3 => zonalKernel N x.1 y.1 * g x.1) sphereMeas :=
      (hzk.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub : (fun y : unitSphere3 => zonalKernel N x.1 y.1 * (g y.1 - g x.1)) =
        fun y : unitSphere3 => zonalKernel N x.1 y.1 * g y.1 - zonalKernel N x.1 y.1 * g x.1 := by
      funext y; ring
    rw [hsub, integral_sub hi1 hi2, integral_mul_const, integral_zonalKernel N x, mul_sub]
    field_simp [hZ_pos.ne']
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
  have hzk : Continuous (fun y : unitSphere3 => zonalKernel N x.1 y.1) :=
    (((continuous_const.add
      ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
        (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
  have hint_abs : Integrable (fun y : unitSphere3 =>
      |zonalKernel N x.1 y.1 * (g y.1 - g x.1)|) sphereMeas :=
    ((hzk.mul ((hg.comp continuous_subtype_val).sub continuous_const)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun y : unitSphere3 =>
      zonalKernel N x.1 y.1 * (ε / 2) + (1 - δ / 4) ^ N * B) sphereMeas :=
    ((hzk.mul continuous_const).add continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt_bound : ∀ y : unitSphere3,
      |zonalKernel N x.1 y.1 * (g y.1 - g x.1)| ≤
        zonalKernel N x.1 y.1 * (ε / 2) + (1 - δ / 4) ^ N * B := fun y => by
    rw [abs_mul, abs_of_nonneg (zonalKernel_nonneg N x.2 y.2)]
    by_cases hlt : normSq4 (x.1 - y.1) < δ
    · have h1 := hclose x y hlt
      have h2 : 0 ≤ (1 - δ / 4) ^ N * B :=
        mul_nonneg (pow_nonneg (by linarith only [hδ_le1]) N) hB_pos.le
      have h3 := mul_le_mul_of_nonneg_left h1 (zonalKernel_nonneg N x.2 y.2)
      linarith only [h2, h3]
    · have hge : δ ≤ normSq4 (x.1 - y.1) := not_lt.mp hlt
      have hdot : dot4 x.1 y.1 = 1 - normSq4 (x.1 - y.1) / 2 := by
        have hs := normSq4_sub x.1 y.1
        have h1 : normSq4 x.1 = 1 := x.2
        have h2 : normSq4 y.1 = 1 := y.2
        linarith only [hs, h1, h2]
      have hkz : zonalKernel N x.1 y.1 ≤ (1 - δ / 4) ^ N := by
        unfold zonalKernel
        exact pow_le_pow_left₀ (by linarith only [(dot4_le_one x.2 y.2).1])
          (by linarith only [hdot, hge]) N
      have hgb := hg_diff_bound x y
      have h1 : zonalKernel N x.1 y.1 * |g y.1 - g x.1| ≤ (1 - δ / 4) ^ N * B :=
        mul_le_mul hkz hgb (abs_nonneg _) (pow_nonneg (by linarith only [hδ_le1]) N)
      have h2 : 0 ≤ zonalKernel N x.1 y.1 * (ε / 2) :=
        mul_nonneg (zonalKernel_nonneg N x.2 y.2) (by positivity)
      linarith only [h1, h2]
  have hint_le : |∫ y : unitSphere3, zonalKernel N x.1 y.1 * (g y.1 - g x.1) ∂sphereMeas| ≤
      zonalNorm N * (ε / 2) + (sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B) := by
    calc
      |∫ y : unitSphere3, zonalKernel N x.1 y.1 * (g y.1 - g x.1) ∂sphereMeas|
          ≤ ∫ y : unitSphere3, |zonalKernel N x.1 y.1 * (g y.1 - g x.1)| ∂sphereMeas :=
            abs_integral_le_integral_abs
      _ ≤ ∫ y : unitSphere3, (zonalKernel N x.1 y.1 * (ε / 2) + (1 - δ / 4) ^ N * B) ∂sphereMeas :=
            integral_mono hint_abs hint_rhs hpt_bound
      _ = (∫ y : unitSphere3, zonalKernel N x.1 y.1 * (ε / 2) ∂sphereMeas) +
            (∫ _ : unitSphere3, (1 - δ / 4) ^ N * B ∂sphereMeas) :=
            integral_add ((hzk.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      _ = zonalNorm N * (ε / 2) +
            (sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B) := by
            rw [integral_mul_const, integral_zonalKernel N x, integral_const, smul_eq_mul,
              Measure.real_def]
  have hstep1 :
      (zonalNorm N)⁻¹ * |∫ y : unitSphere3, zonalKernel N x.1 y.1 * (g y.1 - g x.1) ∂sphereMeas| ≤
        ε / 2 + (zonalNorm N)⁻¹ * ((sphereMeas (univ : Set unitSphere3)).toReal *
          ((1 - δ / 4) ^ N * B)) := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hZ_pos).le
    have hsimp : (zonalNorm N)⁻¹ * (zonalNorm N * (ε / 2) +
        (sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B)) =
        ε / 2 + (zonalNorm N)⁻¹ * ((sphereMeas (univ : Set unitSphere3)).toReal *
          ((1 - δ / 4) ^ N * B)) := by
      field_simp [hZ_pos.ne']
    linarith only [hmul, hsimp]
  have hden_pos : 0 < (sphereMeas W).toReal * (1 - δ / 8) ^ N :=
    mul_pos hW_pos (pow_pos (by linarith only [hδ_le1]) N)
  have hinv_le : (zonalNorm N)⁻¹ ≤ ((sphereMeas W).toReal * (1 - δ / 8) ^ N)⁻¹ :=
    inv_anti₀ hden_pos (hZ_lb N)
  have htail_le :
      (zonalNorm N)⁻¹ * ((sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B)) ≤
        C * r ^ N := by
    have hnn_fac : 0 ≤ (sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B) :=
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg
        (pow_nonneg (by linarith only [hδ_le1] : (0 : ℝ) ≤ 1 - δ / 4) N) hB_pos.le)
    have hmul := mul_le_mul_of_nonneg_right hinv_le hnn_fac
    have heq : ((sphereMeas W).toReal * (1 - δ / 8) ^ N)⁻¹ *
        ((sphereMeas (univ : Set unitSphere3)).toReal * ((1 - δ / 4) ^ N * B)) = C * r ^ N := by
      simp only [C, r, div_pow]
      field_simp [hW_pos.ne', (pow_pos (by linarith only [hδ_le1] : (0 : ℝ) < 1 - δ / 8) N).ne']
    linarith only [hmul, heq]
  have hCr : C * r ^ N < ε / 2 := by
    have hdist := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nonneg (pow_nonneg hr_nonneg N))] at hdist
    exact hdist
  linarith only [hstep1, htail_le, hCr]

-- ### Harmonic polynomial decomposition via Fischer inner product

private abbrev Poly4 : Type := MvPolynomial (Fin 4) ℝ

private def r2Poly : Poly4 :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2

private lemma eval_r2Poly {x : R4} (hx : x ∈ unitSphere3) : MvPolynomial.eval x r2Poly = 1 := by
  simp only [r2Poly, map_add, map_pow, MvPolynomial.eval_X]
  exact hx

private def homSpace (k : ℕ) : Submodule ℝ Poly4 where
  carrier := {p | ∀ α ∈ p.support, (∑ i : Fin 4, α i) = k}
  zero_mem' := by simp
  add_mem' := fun {p q} hp hq α hα => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
    · exact hp α h
    · exact hq α h
  smul_mem' := fun c {p} hp α hα => hp α (MvPolynomial.support_smul hα)

private lemma finiteDimensional_homSpace (k : ℕ) : FiniteDimensional ℝ (homSpace k) := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    (((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ
      (Finset.range (k + 1) ×ˢ Finset.range (k + 1))).image
      (fun t => Finsupp.equivFunOnFinite.symm ![t.1.1, t.1.2, t.2.1, t.2.2]))
  let gens : Finset Poly4 := S.image (fun α => MvPolynomial.monomial α (1 : ℝ))
  have hle : homSpace k ≤ Submodule.span ℝ (gens : Set Poly4) := by
    intro p hp
    rw [p.as_sum]
    apply Submodule.sum_mem
    intro α hα
    have hsum : (∑ i : Fin 4, α i) = k := hp α hα
    have hαS : α ∈ S := by
      have h0 : α 0 < k + 1 := by
        have : α 0 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      have h1 : α 1 < k + 1 := by
        have : α 1 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
        omega
      have h2 : α 2 < k + 1 := by
        have : α 2 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 2)
        omega
      have h3 : α 3 < k + 1 := by
        have : α 3 ≤ ∑ i : Fin 4, α i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 3)
        omega
      rw [Finset.mem_image]
      refine ⟨((α 0, α 1), (α 2, α 3)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]; exact ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
      · ext i; fin_cases i <;> rfl
    have hmon : MvPolynomial.monomial α (MvPolynomial.coeff α p) =
        MvPolynomial.coeff α p • MvPolynomial.monomial α (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hαS)))
  have : FiniteDimensional ℝ (Submodule.span ℝ (gens : Set Poly4)) :=
    FiniteDimensional.span_of_finite ℝ gens.finite_toSet
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def algLap : Poly4 →ₗ[ℝ] Poly4 :=
  ∑ i : Fin 4, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

private def mulR2 : Poly4 →ₗ[ℝ] Poly4 :=
  LinearMap.mulLeft ℝ r2Poly

private lemma pderiv_monomial_val (i : Fin 4) (α : Fin 4 →₀ ℕ) (c : ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - Finsupp.single i (1 : ℕ)) (c * (α i : ℝ)) := by
  rw [MvPolynomial.pderiv_monomial]

private lemma pderiv_comm_poly (i j : Fin 4) (p : Poly4) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [pderiv_monomial_val, pderiv_monomial_val, pderiv_monomial_val, pderiv_monomial_val]
    by_cases hij : i = j
    · subst hij; rfl
    · have hsub : α - Finsupp.single j 1 - Finsupp.single i (1 : ℕ) =
          α - Finsupp.single i (1 : ℕ) - Finsupp.single j 1 := by
        ext k; simp only [Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs <;> omega
      have hci : (α - Finsupp.single j (1 : ℕ)) i = α i := by
        simp [Ne.symm hij]
      have hcj : (α - Finsupp.single i (1 : ℕ)) j = α j := by
        simp [hij]
      rw [hsub, hci, hcj]
      congr 1; ring
  | add p q hp hq =>
    simp only [map_add, hp, hq]

private lemma mul_X_sq_monomial (i : Fin 4) (β : Fin 4 →₀ ℕ) (c : ℝ) :
    MvPolynomial.X i ^ 2 * MvPolynomial.monomial β c =
      MvPolynomial.monomial (β + Finsupp.single i (2 : ℕ)) c := by
  have hX2 : (MvPolynomial.X i : Poly4) ^ 2 = MvPolynomial.monomial (Finsupp.single i (2 : ℕ)) (1 : ℝ) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX2, MvPolynomial.monomial_mul, one_mul, add_comm]

private lemma mulR2_maps_hom (k : ℕ) {p : Poly4} (hp : p ∈ homSpace k) :
    mulR2 p ∈ homSpace (k + 2) := by
  have hX2_maps : ∀ i : Fin 4, MvPolynomial.X i ^ 2 * p ∈ homSpace (k + 2) := by
    intro i
    rw [p.as_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro β hβ
    rw [mul_X_sq_monomial]
    intro α hα
    have hαeq : α = β + Finsupp.single i (2 : ℕ) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
    subst hαeq
    have hsum : (∑ j : Fin 4, (β + Finsupp.single i (2 : ℕ)) j) = (∑ j : Fin 4, β j) + 2 := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hsum, hp β hβ]
  change r2Poly * p ∈ homSpace (k + 2)
  simp only [r2Poly, add_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (hX2_maps 0) (hX2_maps 1)) (hX2_maps 2)) (hX2_maps 3)

private lemma algLap_maps_hom (k : ℕ) {p : Poly4} (hp : p ∈ homSpace (k + 2)) :
    algLap p ∈ homSpace k := by
  have hpi : ∀ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) ∈ homSpace k := by
    intro i
    rw [p.as_sum, map_sum, map_sum]
    apply Submodule.sum_mem
    intro β hβ
    rw [pderiv_monomial_val, pderiv_monomial_val]
    intro α hα
    have hne : MvPolynomial.coeff β p * (β i : ℝ) * ((β - Finsupp.single i (1 : ℕ)) i : ℝ) ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hα
      simp at hα
    have hβi_ge2 : 2 ≤ β i := by
      by_contra hlt
      have hle : β i = 0 ∨ β i = 1 := by omega
      rcases hle with h0 | h1
      · simp [h0] at hne
      · have : (β - Finsupp.single i (1 : ℕ)) i = 0 := by simp [Finsupp.tsub_apply, h1]
        simp [this] at hne
    have hαeq : α = β - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ) :=
      Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
    subst hαeq
    have hsum : (∑ j : Fin 4, (β - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) j) + 2 =
        ∑ j : Fin 4, β j := by
      have h1 : ∀ j : Fin 4, (β - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)) j +
          (if j = i then 2 else 0) = β j := fun j => by
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_true]
          omega
        · simp only [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hji, if_neg (Ne.symm hji)]
          omega
      have h2 := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun j _ => h1 j
      rw [Finset.sum_add_distrib] at h2
      simpa using h2
    have hβk := hp β hβ
    omega
  change (∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) ∈ homSpace k
  exact Submodule.sum_mem _ fun i _ => hpi i

private def fischer (p q : Poly4) : ℝ :=
  ∑ α ∈ p.support, (∏ i : Fin 4, ((α i).factorial : ℝ)) *
    MvPolynomial.coeff α p * MvPolynomial.coeff α q

private lemma fischer_self_eq_zero {p : Poly4} (h : fischer p p = 0) : p = 0 := by
  by_contra hp
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨α₀, hα₀⟩ := hne
  have hpos : 0 < (∏ i : Fin 4, ((α₀ i).factorial : ℝ)) *
      MvPolynomial.coeff α₀ p * MvPolynomial.coeff α₀ p := by
    have hfac : 0 < ∏ i : Fin 4, ((α₀ i).factorial : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hc : MvPolynomial.coeff α₀ p ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀
    have hsq : 0 < MvPolynomial.coeff α₀ p * MvPolynomial.coeff α₀ p := mul_self_pos.mpr hc
    nlinarith only [hfac, hsq]
  have hnn : ∀ α ∈ p.support,
      0 ≤ (∏ i : Fin 4, ((α i).factorial : ℝ)) *
        MvPolynomial.coeff α p * MvPolynomial.coeff α p := fun α _ => by
    have hfac : 0 ≤ ∏ i : Fin 4, ((α i).factorial : ℝ) :=
      Finset.prod_nonneg fun i _ => Nat.cast_nonneg _
    have hsq : 0 ≤ MvPolynomial.coeff α p * MvPolynomial.coeff α p := mul_self_nonneg _
    nlinarith only [hfac, hsq]
  have hsum_pos : 0 < fischer p p := by
    unfold fischer
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hα₀)
  linarith only [h, hsum_pos]

private lemma fischer_eq_sum_sup (S : Finset (Fin 4 →₀ ℕ)) {p q : Poly4} (hp : p.support ⊆ S) :
    fischer p q = ∑ α ∈ S, (∏ i : Fin 4, ((α i).factorial : ℝ)) *
      MvPolynomial.coeff α p * MvPolynomial.coeff α q := by
  unfold fischer
  exact Finset.sum_subset hp fun α _ hnot => by
    rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero, zero_mul]

private lemma fischer_add_left (p₁ p₂ q : Poly4) :
    fischer (p₁ + p₂) q = fischer p₁ q + fischer p₂ q := by
  let S := p₁.support ∪ p₂.support
  rw [fischer_eq_sum_sup S MvPolynomial.support_add,
    fischer_eq_sum_sup S Finset.subset_union_left,
    fischer_eq_sum_sup S Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_add]; ring

private lemma fischer_add_right (p q₁ q₂ : Poly4) :
    fischer p (q₁ + q₂) = fischer p q₁ + fischer p q₂ := by
  unfold fischer
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_add]; ring

private lemma fischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly4) (q : Poly4) :
    fischer (∑ i ∈ s, f i) q = ∑ i ∈ s, fischer (f i) q := by
  classical
  induction s using Finset.induction with
  | empty => simp [fischer]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischer_add_left, ih, Finset.sum_insert ha]

private lemma fischer_sum_right {ι : Type*} (s : Finset ι) (p : Poly4) (g : ι → Poly4) :
    fischer p (∑ i ∈ s, g i) = ∑ i ∈ s, fischer p (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [fischer]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, fischer_add_right, ih, Finset.sum_insert ha]

private lemma fischer_monomial_monomial (α β : Fin 4 →₀ ℕ) (a b : ℝ) :
    fischer (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then (∏ i : Fin 4, ((α i).factorial : ℝ)) * a * b else 0 := by
  rw [fischer_eq_sum_sup {α} MvPolynomial.support_monomial_subset, Finset.sum_singleton]
  by_cases h : α = β
  · subst h; simp [MvPolynomial.coeff_monomial]
  · simp [MvPolynomial.coeff_monomial, h, Ne.symm h]

private lemma fischer_mul_X_sq (i : Fin 4) (q p : Poly4) :
    fischer (MvPolynomial.X i ^ 2 * q) p = fischer q (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
  rw [q.as_sum, p.as_sum, Finset.mul_sum, map_sum, map_sum,
    fischer_sum_left, fischer_sum_left]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [fischer_sum_right, fischer_sum_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_X_sq_monomial, pderiv_monomial_val, pderiv_monomial_val,
    fischer_monomial_monomial, fischer_monomial_monomial]
  by_cases h : β + Finsupp.single i (2 : ℕ) = α
  · subst h
    have hsub : β + Finsupp.single i (2 : ℕ) - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ) = β := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have h1 : (β + Finsupp.single i (2 : ℕ)) i = β i + 2 := by simp
    have h2 : (β + Finsupp.single i (2 : ℕ) - Finsupp.single i (1 : ℕ)) i = β i + 1 := by
      simp
    rw [if_pos rfl, hsub, if_pos rfl, h1, h2]
    have hprod :
        ∏ j : Fin 4, (((β + Finsupp.single i (2 : ℕ)) j).factorial : ℝ) =
          (((β i + 2 : ℕ) : ℝ) * ((β i + 1 : ℕ) : ℝ)) *
            ∏ j : Fin 4, ((β j).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, (((β + Finsupp.single i (2 : ℕ)) j).factorial : ℝ) =
            ∏ j ∈ Finset.univ.erase i, ((β j).factorial : ℝ) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          simp [Finsupp.add_apply, hne]
      rw [hrest, h1, Nat.factorial_succ (β i + 1), Nat.factorial_succ (β i)]
      push_cast; ring
    rw [hprod]; ring
  · rw [if_neg h]
    by_cases h2 : β = α - Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ)
    · rw [if_pos h2]
      have hlt : α i < 2 := by
        by_contra hge
        apply h
        ext j
        have hj := congrFun (congrArg DFunLike.coe h2) j
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ite_true] at hj ⊢
          omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            if_neg (Ne.symm hji)] at hj ⊢
          omega
      have h0 : (α i : ℝ) * ((α - Finsupp.single i (1 : ℕ)) i : ℝ) = 0 := by
        have hcases : α i = 0 ∨ α i = 1 := by omega
        rcases hcases with hc | hc
        · simp [hc]
        · have : (α - Finsupp.single i (1 : ℕ)) i = 0 := by simp [Finsupp.tsub_apply, hc]
          simp [this]
      calc
        0 = (∏ j : Fin 4, ((β j).factorial : ℝ)) * MvPolynomial.coeff β q *
            (MvPolynomial.coeff α p * ((α i : ℝ) * ((α - Finsupp.single i (1 : ℕ)) i : ℝ))) := by
          rw [h0, mul_zero, mul_zero]
        _ = (∏ j : Fin 4, ((β j).factorial : ℝ)) * MvPolynomial.coeff β q *
            (MvPolynomial.coeff α p * (α i : ℝ) * ((α - Finsupp.single i (1 : ℕ)) i : ℝ)) := by ring
    · rw [if_neg h2]

private lemma fischer_mulR2 (q p : Poly4) : fischer (mulR2 q) p = fischer q (algLap p) := by
  change fischer (r2Poly * q) p = fischer q (∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p))
  simp only [r2Poly, add_mul, fischer_add_left, Fin.sum_univ_four, fischer_add_right, fischer_mul_X_sq]

private lemma hom_harm_split (k : ℕ) (p : Poly4) (hp : p ∈ homSpace (k + 2)) :
    ∃ h q : Poly4, h ∈ homSpace (k + 2) ∧ algLap h = 0 ∧ q ∈ homSpace k ∧ p = h + r2Poly * q := by
  let M : homSpace k →ₗ[ℝ] homSpace (k + 2) :=
    { toFun := fun q => ⟨mulR2 q.1, mulR2_maps_hom k q.2⟩
      map_add' := fun x y => Subtype.ext (map_add mulR2 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul mulR2 c x.1) }
  let L : homSpace (k + 2) →ₗ[ℝ] homSpace k :=
    { toFun := fun p => ⟨algLap p.1, algLap_maps_hom k p.2⟩
      map_add' := fun x y => Subtype.ext (map_add algLap x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul algLap c x.1) }
  have hinj : Function.Injective (L.comp M) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have h0 : algLap (mulR2 q.1) = 0 := congrArg Subtype.val hq
    have hf0 : fischer (mulR2 q.1) (mulR2 q.1) = 0 := by
      rw [fischer_mulR2, h0]
      simp [fischer]
    have hmq0 : r2Poly * q.1 = 0 := fischer_self_eq_zero hf0
    have hr2_ne : r2Poly ≠ 0 := by
      intro hr0
      have h1 := eval_r2Poly e0.2
      rw [hr0, map_zero] at h1
      norm_num at h1
    exact Subtype.ext ((mul_eq_zero.mp hmq0).resolve_left hr2_ne)
  have : FiniteDimensional ℝ (homSpace k) := finiteDimensional_homSpace k
  have hsurj : Function.Surjective (L.comp M) := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨q, hq⟩ := hsurj (L ⟨p, hp⟩)
  refine ⟨p - r2Poly * q.1, q.1, Submodule.sub_mem _ hp (mulR2_maps_hom k q.2), ?_, q.2, by ring⟩
  have hL : algLap (r2Poly * q.1) = algLap p := congrArg Subtype.val hq
  change algLap (p - mulR2 q.1) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hL.symm

private lemma hom_decomp_on_sphere : ∀ (k : ℕ) (p : Poly4), p ∈ homSpace k →
    ∃ h : ℕ → Poly4, (∀ j, h j ∈ homSpace j ∧ algLap (h j) = 0) ∧
      ∀ x ∈ unitSphere3, MvPolynomial.eval x p = ∑ j ∈ Finset.range (k + 1), MvPolynomial.eval x (h j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p hp
    match k with
    | 0 =>
      refine ⟨fun j => if j = 0 then p else 0, fun j => ?_, fun x _ => by simp⟩
      dsimp only
      split_ifs with hj
      · subst hj
        refine ⟨hp, ?_⟩
        have hpd : ∀ i : Fin 4, MvPolynomial.pderiv i p = 0 := fun i => by
          rw [p.as_sum, map_sum]
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [pderiv_monomial_val]
          have hsum := hp α hα
          have hαi : α i = 0 := by
            have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          simp [hαi]
        change ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0
        simp [hpd]
      · exact ⟨Submodule.zero_mem _, map_zero _⟩
    | 1 =>
      refine ⟨fun j => if j = 1 then p else 0, fun j => ?_, fun x _ => by
        simp [Finset.sum_range_succ]⟩
      dsimp only
      split_ifs with hj
      · subst hj
        refine ⟨hp, ?_⟩
        have hpd2 : ∀ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0 := fun i => by
          rw [p.as_sum, map_sum, map_sum]
          refine Finset.sum_eq_zero fun α hα => ?_
          rw [pderiv_monomial_val, pderiv_monomial_val]
          have hsum := hp α hα
          have hαi : α i ≤ 1 := by
            have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hcases : α i = 0 ∨ α i = 1 := by omega
          rcases hcases with h0 | h1
          · simp [h0]
          · have : (α - Finsupp.single i (1 : ℕ)) i = 0 := by simp [Finsupp.tsub_apply, h1]
            simp [this]
        change ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) = 0
        simp [hpd2]
      · exact ⟨Submodule.zero_mem _, map_zero _⟩
    | k' + 2 =>
      obtain ⟨h0, q, hh0_hom, hh0_lap, hq_hom, hp_eq⟩ := hom_harm_split k' p hp
      obtain ⟨hq_seq, hq_prop, hq_eval⟩ := ih k' (by omega) q hq_hom
      let seq : ℕ → Poly4 := fun j => if j = k' + 2 then h0 else if j ≤ k' then hq_seq j else 0
      refine ⟨seq, fun j => ?_, fun x hx => ?_⟩
      · simp only [seq]
        split_ifs with h1 h2
        · subst h1; exact ⟨hh0_hom, hh0_lap⟩
        · exact hq_prop j
        · exact ⟨Submodule.zero_mem _, map_zero _⟩
      · rw [hp_eq, map_add, map_mul, eval_r2Poly hx, one_mul, hq_eval x hx]
        have hlast : seq (k' + 2) = h0 := by simp [seq]
        have hmid : seq (k' + 1) = 0 := by
          have hle : ¬ k' + 1 ≤ k' := by omega
          simp [seq, hle]
        have hpref : ∑ j ∈ Finset.range (k' + 1), MvPolynomial.eval x (seq j) =
            ∑ j ∈ Finset.range (k' + 1), MvPolynomial.eval x (hq_seq j) :=
          Finset.sum_congr rfl fun j hj => by
            have hle : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hne : j ≠ k' + 2 := by omega
            simp [seq, hle, hne]
        conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
        rw [hpref, hmid, hlast, map_zero, add_zero]
        ring

private lemma poly_decomp_on_sphere (p : Poly4) :
    ∃ (N : ℕ) (h : ℕ → Poly4), (∀ j, h j ∈ homSpace j ∧ algLap (h j) = 0) ∧
      ∀ x ∈ unitSphere3, MvPolynomial.eval x p = ∑ j ∈ Finset.range (N + 1), MvPolynomial.eval x (h j) := by
  let N := p.totalDegree
  let piece : ℕ → Poly4 := fun k =>
    ∑ α ∈ p.support.filter (fun α => (∑ i : Fin 4, α i) = k),
      MvPolynomial.monomial α (MvPolynomial.coeff α p)
  have hpiece_hom : ∀ k, piece k ∈ homSpace k := fun k => by
    apply Submodule.sum_mem
    intro α hα
    have hk := (Finset.mem_filter.mp hα).2
    intro β hβ
    have hβα : β = α := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)
    subst hβα; exact hk
  have hp_sum : p = ∑ k ∈ Finset.range (N + 1), piece k := by
    rw [p.as_sum]
    have hpart : ∀ α ∈ p.support, (∑ i : Fin 4, α i) ∈ Finset.range (N + 1) := fun α hα => by
      rw [Finset.mem_range]
      have hle : α.sum (fun _ m => m) ≤ N := Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ m => m) hα
      have heq : α.sum (fun _ m => m) = ∑ i : Fin 4, α i := Finsupp.sum_fintype _ _ (fun _ => rfl)
      omega
    exact (Finset.sum_fiberwise_of_maps_to hpart (fun α => MvPolynomial.monomial α (MvPolynomial.coeff α p))).symm
  have hchoice : ∀ k, ∃ h : ℕ → Poly4, (∀ j, h j ∈ homSpace j ∧ algLap (h j) = 0) ∧
      ∀ x ∈ unitSphere3, MvPolynomial.eval x (piece k) =
        ∑ j ∈ Finset.range (k + 1), MvPolynomial.eval x (h j) :=
    fun k => hom_decomp_on_sphere k (piece k) (hpiece_hom k)
  choose hk_seq hk_prop hk_eval using hchoice
  let H : ℕ → Poly4 := fun j =>
    ∑ k ∈ Finset.range (N + 1), if j ≤ k then hk_seq k j else 0
  refine ⟨N, H, fun j => ?_, fun x hx => ?_⟩
  · constructor
    · apply Submodule.sum_mem
      intro k _
      split_ifs
      · exact (hk_prop k j).1
      · exact Submodule.zero_mem _
    · rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs
      · exact (hk_prop k j).2
      · exact map_zero _
  · conv_lhs => rw [hp_sum]
    rw [map_sum]
    simp_rw [hk_eval _ x hx]
    have hext : ∀ k ∈ Finset.range (N + 1),
        ∑ j ∈ Finset.range (k + 1), MvPolynomial.eval x (hk_seq k j) =
          ∑ j ∈ Finset.range (N + 1), MvPolynomial.eval x (if j ≤ k then hk_seq k j else 0) := by
      intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ N + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hjk]
      · intro j _ hnot
        have hgt : ¬ j ≤ k := by
          rw [Finset.mem_range] at hnot; omega
        simp [hgt]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [H, map_sum]

-- ### Algebraic frame derivatives and spherical Laplacian eigenvalue on harmonic polynomials

private def algFrame (a : Fin 3) : Poly4 →ₗ[ℝ] Poly4 :=
  match a with
  | 0 =>
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 1)).comp (MvPolynomial.pderiv 0).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 1).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 3)).comp (MvPolynomial.pderiv 2).toLinearMap +
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 2)).comp (MvPolynomial.pderiv 3).toLinearMap
  | 1 =>
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 2)).comp (MvPolynomial.pderiv 0).toLinearMap +
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 3)).comp (MvPolynomial.pderiv 1).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 2).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 1)).comp (MvPolynomial.pderiv 3).toLinearMap
  | 2 =>
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 3)).comp (MvPolynomial.pderiv 0).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 2)).comp (MvPolynomial.pderiv 1).toLinearMap +
    (LinearMap.mulLeft ℝ (-MvPolynomial.X 1)).comp (MvPolynomial.pderiv 2).toLinearMap +
    (LinearMap.mulLeft ℝ (MvPolynomial.X 0)).comp (MvPolynomial.pderiv 3).toLinearMap

private def algEuler : Poly4 →ₗ[ℝ] Poly4 :=
  ∑ i : Fin 4, (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap

private lemma hasFDerivAt_mvPoly_eval (p : Poly4) (x : R4) :
    HasFDerivAt (fun y : R4 => MvPolynomial.eval y p)
      (∑ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hmul := hp.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
    have hclm :
        (∑ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) =
        MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j x) •
            (∑ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) := by
      ext v
      simp only [Fin.sum_univ_four, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, Pi.single_apply]
      fin_cases j <;> (simp; ring)
    rw [hclm]
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)

private lemma frameDeriv_mvPoly_eval (a : Fin 3) (p : Poly4) (x : R4) :
    frameDeriv a (fun y => MvPolynomial.eval y p) x = MvPolynomial.eval x (algFrame a p) := by
  unfold frameDeriv
  rw [(hasFDerivAt_mvPoly_eval p x).fderiv]
  fin_cases a <;>
    simp only [algFrame, frameVec, Fin.sum_univ_four, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add, map_mul, map_neg,
      MvPolynomial.eval_X] <;>
    ring

private lemma algEuler_apply (p : Poly4) :
    algEuler p = MvPolynomial.X 0 * MvPolynomial.pderiv 0 p +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 p +
      MvPolynomial.X 2 * MvPolynomial.pderiv 2 p +
      MvPolynomial.X 3 * MvPolynomial.pderiv 3 p := by
  simp only [algEuler, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe]

private lemma algLap_apply (p : Poly4) :
    algLap p = MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 p) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p) +
      MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p) +
      MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 p) := by
  simp only [algLap, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe]

private lemma algEuler_hom (k : ℕ) {p : Poly4} (hp : p ∈ homSpace k) :
    algEuler p = (k : ℝ) • p := by
  rw [p.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsum : (∑ i : Fin 4, α i) = k := hp α hα
  have hterm : ∀ i : Fin 4,
      MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial α (MvPolynomial.coeff α p)) =
        (α i : ℝ) • MvPolynomial.monomial α (MvPolynomial.coeff α p) := fun i => by
    rw [pderiv_monomial_val]
    by_cases h0 : α i = 0
    · simp [h0]
    · have hX : (MvPolynomial.X i : Poly4) = MvPolynomial.monomial (Finsupp.single i (1 : ℕ)) (1 : ℝ) := by
        rw [← pow_one (MvPolynomial.X i : Poly4), MvPolynomial.X_pow_eq_monomial]
      rw [hX, MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul]
      have hadd : Finsupp.single i (1 : ℕ) + (α - Finsupp.single i (1 : ℕ)) = α := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji
        · subst hji; omega
        · omega
      rw [hadd]; congr 1; ring
  rw [algEuler_apply, hterm 0, hterm 1, hterm 2, hterm 3]
  have hcast : ((α 0 : ℝ) + (α 1 : ℝ) + (α 2 : ℝ) + (α 3 : ℝ)) = (k : ℝ) := by
    have : α 0 + α 1 + α 2 + α 3 = k := by simpa [Fin.sum_univ_four] using hsum
    exact_mod_cast this
  rw [← hcast]
  module

private lemma algFrame_mul (a : Fin 3) (f g : Poly4) :
    algFrame a (f * g) = f * algFrame a g + g * algFrame a f := by
  fin_cases a <;>
    simp only [algFrame, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, MvPolynomial.pderiv_mul] <;>
    ring

private lemma algEuler_mul (f g : Poly4) :
    algEuler (f * g) = f * algEuler g + g * algEuler f := by
  simp only [algEuler_apply, MvPolynomial.pderiv_mul]
  ring

private lemma algSphLap_identity (p : Poly4) :
    algFrame 0 (algFrame 0 p) + algFrame 1 (algFrame 1 p) + algFrame 2 (algFrame 2 p) =
      r2Poly * algLap p - algEuler (algEuler p) - (2 : ℝ) • algEuler p := by
  have hpd := pderiv_comm_poly
  have h01 := hpd 0 1 p; have h02 := hpd 0 2 p; have h03 := hpd 0 3 p
  have h12 := hpd 1 2 p; have h13 := hpd 1 3 p; have h23 := hpd 2 3 p
  have hF0 : algFrame 0 (algFrame 0 p) =
      -algEuler p +
        (-MvPolynomial.X 1) * algFrame 0 (MvPolynomial.pderiv 0 p) +
        MvPolynomial.X 0 * algFrame 0 (MvPolynomial.pderiv 1 p) +
        MvPolynomial.X 3 * algFrame 0 (MvPolynomial.pderiv 2 p) +
        (-MvPolynomial.X 2) * algFrame 0 (MvPolynomial.pderiv 3 p) := by
    have heq : algFrame 0 p =
        (-MvPolynomial.X 1) * MvPolynomial.pderiv 0 p +
        MvPolynomial.X 0 * MvPolynomial.pderiv 1 p +
        MvPolynomial.X 3 * MvPolynomial.pderiv 2 p +
        (-MvPolynomial.X 2) * MvPolynomial.pderiv 3 p := rfl
    conv_lhs => rw [heq]
    simp only [map_add, algFrame_mul, map_neg]
    have hx0 : algFrame 0 (MvPolynomial.X 0) = -MvPolynomial.X 1 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx1 : algFrame 0 (MvPolynomial.X 1) = MvPolynomial.X 0 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx2 : algFrame 0 (MvPolynomial.X 2) = MvPolynomial.X 3 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx3 : algFrame 0 (MvPolynomial.X 3) = -MvPolynomial.X 2 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    rw [hx0, hx1, hx2, hx3, algEuler_apply]
    ring
  have hF1 : algFrame 1 (algFrame 1 p) =
      -algEuler p +
        (-MvPolynomial.X 2) * algFrame 1 (MvPolynomial.pderiv 0 p) +
        (-MvPolynomial.X 3) * algFrame 1 (MvPolynomial.pderiv 1 p) +
        MvPolynomial.X 0 * algFrame 1 (MvPolynomial.pderiv 2 p) +
        MvPolynomial.X 1 * algFrame 1 (MvPolynomial.pderiv 3 p) := by
    have heq : algFrame 1 p =
        (-MvPolynomial.X 2) * MvPolynomial.pderiv 0 p +
        (-MvPolynomial.X 3) * MvPolynomial.pderiv 1 p +
        MvPolynomial.X 0 * MvPolynomial.pderiv 2 p +
        MvPolynomial.X 1 * MvPolynomial.pderiv 3 p := rfl
    conv_lhs => rw [heq]
    simp only [map_add, algFrame_mul, map_neg]
    have hx0 : algFrame 1 (MvPolynomial.X 0) = -MvPolynomial.X 2 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx1 : algFrame 1 (MvPolynomial.X 1) = -MvPolynomial.X 3 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx2 : algFrame 1 (MvPolynomial.X 2) = MvPolynomial.X 0 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx3 : algFrame 1 (MvPolynomial.X 3) = MvPolynomial.X 1 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    rw [hx0, hx1, hx2, hx3, algEuler_apply]
    ring
  have hF2 : algFrame 2 (algFrame 2 p) =
      -algEuler p +
        (-MvPolynomial.X 3) * algFrame 2 (MvPolynomial.pderiv 0 p) +
        MvPolynomial.X 2 * algFrame 2 (MvPolynomial.pderiv 1 p) +
        (-MvPolynomial.X 1) * algFrame 2 (MvPolynomial.pderiv 2 p) +
        MvPolynomial.X 0 * algFrame 2 (MvPolynomial.pderiv 3 p) := by
    have heq : algFrame 2 p =
        (-MvPolynomial.X 3) * MvPolynomial.pderiv 0 p +
        MvPolynomial.X 2 * MvPolynomial.pderiv 1 p +
        (-MvPolynomial.X 1) * MvPolynomial.pderiv 2 p +
        MvPolynomial.X 0 * MvPolynomial.pderiv 3 p := rfl
    conv_lhs => rw [heq]
    simp only [map_add, algFrame_mul, map_neg]
    have hx0 : algFrame 2 (MvPolynomial.X 0) = -MvPolynomial.X 3 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx1 : algFrame 2 (MvPolynomial.X 1) = MvPolynomial.X 2 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx2 : algFrame 2 (MvPolynomial.X 2) = -MvPolynomial.X 1 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    have hx3 : algFrame 2 (MvPolynomial.X 3) = MvPolynomial.X 0 := by
      simp [algFrame, MvPolynomial.pderiv_X]
    rw [hx0, hx1, hx2, hx3, algEuler_apply]
    ring
  have hE2 : algEuler (algEuler p) =
      algEuler p +
        MvPolynomial.X 0 * algEuler (MvPolynomial.pderiv 0 p) +
        MvPolynomial.X 1 * algEuler (MvPolynomial.pderiv 1 p) +
        MvPolynomial.X 2 * algEuler (MvPolynomial.pderiv 2 p) +
        MvPolynomial.X 3 * algEuler (MvPolynomial.pderiv 3 p) := by
    conv_lhs => rw [algEuler_apply p]
    simp only [map_add, algEuler_mul]
    have hx : ∀ i : Fin 4, algEuler (MvPolynomial.X i) = MvPolynomial.X i := fun i => by
      rw [algEuler_apply]
      fin_cases i <;> simp [MvPolynomial.pderiv_X]
    rw [hx 0, hx 1, hx 2, hx 3, algEuler_apply p]
    ring
  rw [hF0, hF1, hF2, hE2, two_smul]
  simp only [algFrame, algEuler_apply, algLap_apply, r2Poly, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe]
  rw [← h01, ← h02, ← h03, ← h12, ← h13, ← h23]
  ring

private lemma harm_eigen_on_sphere (k : ℕ) {h : Poly4}
    (hh_hom : h ∈ homSpace k) (hh_lap : algLap h = 0) {x : R4} (_hx : x ∈ unitSphere3) :
    -d2 (d0 (fun y => MvPolynomial.eval y h)) x =
      ((k * (k + 2) : ℕ) : ℝ) * MvPolynomial.eval x h := by
  have hstep : ∀ a : Fin 3,
      frameDeriv a (frameDeriv a (fun y => MvPolynomial.eval y h)) x =
        MvPolynomial.eval x (algFrame a (algFrame a h)) := fun a => by
    have hf : frameDeriv a (fun y => MvPolynomial.eval y h) =
        fun y => MvPolynomial.eval y (algFrame a h) := funext fun y => frameDeriv_mvPoly_eval a h y
    rw [hf, frameDeriv_mvPoly_eval]
  change -(frameDeriv 0 (frameDeriv 0 (fun y => MvPolynomial.eval y h)) x +
      frameDeriv 1 (frameDeriv 1 (fun y => MvPolynomial.eval y h)) x +
      frameDeriv 2 (frameDeriv 2 (fun y => MvPolynomial.eval y h)) x) = _
  rw [hstep 0, hstep 1, hstep 2, ← map_add, ← map_add, algSphLap_identity h,
    hh_lap, mul_zero, zero_sub, algEuler_hom k hh_hom, map_smul, algEuler_hom k hh_hom,
    smul_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
  simp only [map_sub, map_neg, map_mul, MvPolynomial.eval_C]
  push_cast
  ring

private lemma harm_orthogonal {j k : ℕ} (hjk : j ≠ k) {hj hk : Poly4}
    (hj_hom : hj ∈ homSpace j) (hj_lap : algLap hj = 0)
    (hk_hom : hk ∈ homSpace k) (hk_lap : algLap hk = 0) :
    ∫ x : unitSphere3, MvPolynomial.eval x.1 hj * MvPolynomial.eval x.1 hk ∂sphereMeas = 0 := by
  have h1 := integral_scalar_ibp (contDiff_mvPoly_eval hj) (contDiff_mvPoly_eval hk)
  have h2 := integral_scalar_ibp (contDiff_mvPoly_eval hk) (contDiff_mvPoly_eval hj)
  have hsym :
      ∫ x : unitSphere3, ∑ a : Fin 3,
          frameDeriv a (fun y => MvPolynomial.eval y hj) x.1 *
          frameDeriv a (fun y => MvPolynomial.eval y hk) x.1 ∂sphereMeas =
      ∫ x : unitSphere3, ∑ a : Fin 3,
          frameDeriv a (fun y => MvPolynomial.eval y hk) x.1 *
          frameDeriv a (fun y => MvPolynomial.eval y hj) x.1 ∂sphereMeas := by
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hl1 :
      ∫ x : unitSphere3, MvPolynomial.eval x.1 hj *
          (-d2 (d0 (fun y => MvPolynomial.eval y hk)) x.1) ∂sphereMeas =
      ((k * (k + 2) : ℕ) : ℝ) *
        ∫ x : unitSphere3, MvPolynomial.eval x.1 hj * MvPolynomial.eval x.1 hk ∂sphereMeas := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [harm_eigen_on_sphere k hk_hom hk_lap x.2]; ring
  have hl2 :
      ∫ x : unitSphere3, MvPolynomial.eval x.1 hk *
          (-d2 (d0 (fun y => MvPolynomial.eval y hj)) x.1) ∂sphereMeas =
      ((j * (j + 2) : ℕ) : ℝ) *
        ∫ x : unitSphere3, MvPolynomial.eval x.1 hj * MvPolynomial.eval x.1 hk ∂sphereMeas := by
    rw [← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [harm_eigen_on_sphere j hj_hom hj_lap x.2]; ring
  have heq : (((k * (k + 2) : ℕ) : ℝ) - ((j * (j + 2) : ℕ) : ℝ)) *
      ∫ x : unitSphere3, MvPolynomial.eval x.1 hj * MvPolynomial.eval x.1 hk ∂sphereMeas = 0 := by
    linarith only [h1, h2, hsym, hl1, hl2]
  have hne : ((k * (k + 2) : ℕ) : ℝ) - ((j * (j + 2) : ℕ) : ℝ) ≠ 0 := by
    intro hz
    have hnat : k * (k + 2) = j * (j + 2) := by
      have : ((k * (k + 2) : ℕ) : ℝ) = ((j * (j + 2) : ℕ) : ℝ) := sub_eq_zero.mp hz
      exact_mod_cast this
    apply hjk
    nlinarith only [hnat]
  exact (mul_eq_zero.mp heq).resolve_left hne

private lemma poincare_poly (p : Poly4)
    (hmean : ∫ x : unitSphere3, MvPolynomial.eval x.1 p ∂sphereMeas = 0) :
    3 * (∫ x : unitSphere3, (MvPolynomial.eval x.1 p) ^ 2 ∂sphereMeas) ≤
      ∫ x : unitSphere3, ∑ a : Fin 3, (d0 (fun y => MvPolynomial.eval y p) a x.1) ^ 2 ∂sphereMeas := by
  obtain ⟨N, h, hprop, heval⟩ := poly_decomp_on_sphere p
  have h0_eq : ∀ x : R4, MvPolynomial.eval x (h 0) = MvPolynomial.coeff 0 (h 0) := fun x => by
    rw [(h 0).as_sum, map_sum]
    have hsupp : (h 0).support ⊆ {0} := fun α hα => by
      rw [Finset.mem_singleton]
      have hs := (hprop 0).1 α hα
      ext i
      have := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.zero_apply]; omega
    rw [Finset.sum_subset hsupp (fun α _ hnot => by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]),
      Finset.sum_singleton, MvPolynomial.eval_monomial]
    simp
  have h1_hom : (1 : Poly4) ∈ homSpace 0 := by
    intro α hα
    have hα0 : α = 0 := by
      have h1m : (1 : Poly4) = MvPolynomial.monomial 0 (1 : ℝ) := by
        rw [MvPolynomial.monomial_zero', map_one]
      rw [h1m] at hα
      exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)
    subst hα0; simp
  have h1_lap : algLap (1 : Poly4) = 0 := by
    change ∑ i : Fin 4, MvPolynomial.pderiv i (MvPolynomial.pderiv i (1 : Poly4)) = 0
    simp
  have hint_zero : ∀ j ≥ 1, ∫ x : unitSphere3, MvPolynomial.eval x.1 (h j) ∂sphereMeas = 0 := by
    intro j hj
    have horth := harm_orthogonal (show 0 ≠ j by omega) h1_hom h1_lap (hprop j).1 (hprop j).2
    simpa only [map_one, one_mul] using horth
  have h0_coeff : MvPolynomial.coeff 0 (h 0) = 0 := by
    have hsum : ∫ x : unitSphere3, MvPolynomial.eval x.1 p ∂sphereMeas =
        ∑ j ∈ Finset.range (N + 1), ∫ x : unitSphere3, MvPolynomial.eval x.1 (h j) ∂sphereMeas := by
      have hi : ∀ j ∈ Finset.range (N + 1),
          Integrable (fun x : unitSphere3 => MvPolynomial.eval x.1 (h j)) sphereMeas := fun j _ =>
        ((contDiff_mvPoly_eval (h j)).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_finsetSum (Finset.range (N + 1)) hi]
      exact integral_congr_ae (ae_of_all _ fun x => heval x.1 x.2)
    rw [hmean, Finset.sum_range_succ'] at hsum
    have htail : ∑ j ∈ Finset.range N,
        ∫ x : unitSphere3, MvPolynomial.eval x.1 (h (j + 1)) ∂sphereMeas = 0 :=
      Finset.sum_eq_zero fun j _ => hint_zero (j + 1) (by omega)
    rw [htail, zero_add] at hsum
    have hconst : ∫ x : unitSphere3, MvPolynomial.eval x.1 (h 0) ∂sphereMeas =
        (sphereMeas (univ : Set unitSphere3)).toReal * MvPolynomial.coeff 0 (h 0) := by
      simp_rw [h0_eq, integral_const, smul_eq_mul, Measure.real_def]
    rw [hconst] at hsum
    have hmeas_pos : 0 < (sphereMeas (univ : Set unitSphere3)).toReal :=
      ENNReal.toReal_pos (sphereMeas_open_pos isOpen_univ ⟨e0, trivial⟩).ne' (measure_ne_top _ _)
    exact (mul_eq_zero.mp hsum.symm).resolve_left hmeas_pos.ne'
  have h0_val : ∀ x : R4, MvPolynomial.eval x (h 0) = 0 := fun x => by
    rw [h0_eq, h0_coeff]
  let q : Poly4 := ∑ j ∈ Finset.range (N + 1), h j
  have hpq_sphere : ∀ x ∈ unitSphere3, MvPolynomial.eval x p = MvPolynomial.eval x q := fun x hx => by
    simp only [q, map_sum]; exact heval x hx
  have hdiff_grad : ∀ a : Fin 3, ∀ x ∈ unitSphere3,
      frameDeriv a (fun y => MvPolynomial.eval y p) x =
        frameDeriv a (fun y => MvPolynomial.eval y q) x := fun a x hx => by
    have hlim1 := tendsto_diffQuot_rot a (contDiff_mvPoly_eval p) x
    have hlim2 := tendsto_diffQuot_rot a (contDiff_mvPoly_eval q) x
    have hcongr : ∀ n : ℕ,
        (MvPolynomial.eval (rotEquiv a (1 / ((n : ℝ) + 1)) x) p - MvPolynomial.eval x p) /
          (1 / ((n : ℝ) + 1)) =
        (MvPolynomial.eval (rotEquiv a (1 / ((n : ℝ) + 1)) x) q - MvPolynomial.eval x q) /
          (1 / ((n : ℝ) + 1)) := fun n => by
      have hrot_mem : rotEquiv a (1 / ((n : ℝ) + 1)) x ∈ unitSphere3 := by
        change normSq4 (rotEquiv a _ x) = 1
        rw [normSq4_rotEquiv]; exact hx
      rw [hpq_sphere _ hrot_mem, hpq_sphere _ hx]
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hcongr n).symm)
  have hlhs_eq :
      ∫ x : unitSphere3, (MvPolynomial.eval x.1 p) ^ 2 ∂sphereMeas =
        ∑ j ∈ Finset.range (N + 1),
          ∫ x : unitSphere3, (MvPolynomial.eval x.1 (h j)) ^ 2 ∂sphereMeas := by
    have hpt : (fun x : unitSphere3 => (MvPolynomial.eval x.1 p) ^ 2) =
        fun x : unitSphere3 => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k) := by
      funext x
      rw [heval x.1 x.2, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    have hi_outer : ∀ j ∈ Finset.range (N + 1),
        Integrable (fun x : unitSphere3 => ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k)) sphereMeas := fun j _ =>
      (continuous_finsetSum _ fun k _ =>
        ((contDiff_mvPoly_eval (h j)).continuous.comp continuous_subtype_val).mul
          ((contDiff_mvPoly_eval (h k)).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_finsetSum (Finset.range (N + 1)) hi_outer]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi_inner : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun x : unitSphere3 =>
          MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k)) sphereMeas := fun k _ =>
      (((contDiff_mvPoly_eval (h j)).continuous.comp continuous_subtype_val).mul
        ((contDiff_mvPoly_eval (h k)).continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum (Finset.range (N + 1)) hi_inner]
    rw [Finset.sum_eq_single j]
    · simp_rw [sq]
    · intro k _ hkj
      exact harm_orthogonal (Ne.symm hkj) (hprop j).1 (hprop j).2 (hprop k).1 (hprop k).2
    · intro hnot; exact absurd hj hnot
  have hrhs_eq :
      ∫ x : unitSphere3, ∑ a : Fin 3, (d0 (fun y => MvPolynomial.eval y p) a x.1) ^ 2 ∂sphereMeas =
        ∑ j ∈ Finset.range (N + 1), ((j * (j + 2) : ℕ) : ℝ) *
          ∫ x : unitSphere3, (MvPolynomial.eval x.1 (h j)) ^ 2 ∂sphereMeas := by
    have hq_grad :
        ∫ x : unitSphere3, ∑ a : Fin 3, (d0 (fun y => MvPolynomial.eval y p) a x.1) ^ 2 ∂sphereMeas =
          ∫ x : unitSphere3, MvPolynomial.eval x.1 q *
            (-d2 (d0 (fun y => MvPolynomial.eval y q)) x.1) ∂sphereMeas := by
      rw [integral_scalar_ibp (contDiff_mvPoly_eval q) (contDiff_mvPoly_eval q)]
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      change (frameDeriv a (fun y => MvPolynomial.eval y p) x.1) ^ 2 = _
      rw [hdiff_grad a x.1 x.2, sq]
    rw [hq_grad]
    have hd2_q : ∀ x ∈ unitSphere3,
        -d2 (d0 (fun y => MvPolynomial.eval y q)) x =
          ∑ k ∈ Finset.range (N + 1), ((k * (k + 2) : ℕ) : ℝ) * MvPolynomial.eval x (h k) := by
      intro x hx
      have hfd_sum : ∀ a : Fin 3,
          frameDeriv a (frameDeriv a (fun y => MvPolynomial.eval y q)) x =
            ∑ k ∈ Finset.range (N + 1),
              frameDeriv a (frameDeriv a (fun y => MvPolynomial.eval y (h k))) x := fun a => by
        have h1 : frameDeriv a (fun y => MvPolynomial.eval y q) =
            fun y => MvPolynomial.eval y (algFrame a q) := funext fun y => frameDeriv_mvPoly_eval a q y
        rw [h1, frameDeriv_mvPoly_eval a (algFrame a q) x]
        simp only [q, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2 : frameDeriv a (fun y => MvPolynomial.eval y (h k)) =
            fun y => MvPolynomial.eval y (algFrame a (h k)) :=
          funext fun y => frameDeriv_mvPoly_eval a (h k) y
        rw [h2, frameDeriv_mvPoly_eval]
      change -(frameDeriv 0 (frameDeriv 0 (fun y => MvPolynomial.eval y q)) x +
          frameDeriv 1 (frameDeriv 1 (fun y => MvPolynomial.eval y q)) x +
          frameDeriv 2 (frameDeriv 2 (fun y => MvPolynomial.eval y q)) x) = _
      rw [hfd_sum 0, hfd_sum 1, hfd_sum 2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact harm_eigen_on_sphere k (hprop k).1 (hprop k).2 hx
    have hpt : (fun x : unitSphere3 =>
        MvPolynomial.eval x.1 q * (-d2 (d0 (fun y => MvPolynomial.eval y q)) x.1)) =
        fun x : unitSphere3 => ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          ((k * (k + 2) : ℕ) : ℝ) * (MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k)) := by
      funext x
      rw [hd2_q x.1 x.2]
      simp only [q, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hi_outer : ∀ j ∈ Finset.range (N + 1),
        Integrable (fun x : unitSphere3 => ∑ k ∈ Finset.range (N + 1),
          ((k * (k + 2) : ℕ) : ℝ) * (MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k))) sphereMeas :=
      fun j _ =>
        (continuous_finsetSum _ fun k _ =>
          continuous_const.mul
            (((contDiff_mvPoly_eval (h j)).continuous.comp continuous_subtype_val).mul
              ((contDiff_mvPoly_eval (h k)).continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_finsetSum (Finset.range (N + 1)) hi_outer]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hi_inner : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun x : unitSphere3 =>
          ((k * (k + 2) : ℕ) : ℝ) * (MvPolynomial.eval x.1 (h j) * MvPolynomial.eval x.1 (h k))) sphereMeas :=
      fun k _ =>
        (continuous_const.mul
          (((contDiff_mvPoly_eval (h j)).continuous.comp continuous_subtype_val).mul
            ((contDiff_mvPoly_eval (h k)).continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum (Finset.range (N + 1)) hi_inner]
    rw [Finset.sum_eq_single j]
    · rw [integral_const_mul]; simp_rw [sq]
    · intro k _ hkj
      rw [integral_const_mul,
        harm_orthogonal (Ne.symm hkj) (hprop j).1 (hprop j).2 (hprop k).1 (hprop k).2, mul_zero]
    · intro hnot; exact absurd hj hnot
  rw [hlhs_eq, hrhs_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj0 : j = 0
  · subst hj0
    simp_rw [h0_val, zero_pow (by norm_num : 2 ≠ 0), integral_zero, mul_zero]
    exact le_rfl
  · have hge3 : (3 : ℝ) ≤ ((j * (j + 2) : ℕ) : ℝ) := by
      have hnat : 3 ≤ j * (j + 2) := by
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        nlinarith only [hj1]
      exact_mod_cast hnat
    have hnn : 0 ≤ ∫ x : unitSphere3, (MvPolynomial.eval x.1 (h j)) ^ 2 ∂sphereMeas :=
      integral_nonneg fun x => sq_nonneg _
    exact mul_le_mul_of_nonneg_right hge3 hnn

private lemma tendsto_integral_sq_of_uniform {g : R4 → ℝ} (hg : Continuous g) :
    Tendsto (fun N : ℕ => ∫ x : unitSphere3, (polyApprox N g x.1) ^ 2 ∂sphereMeas)
      atTop (𝓝 (∫ x : unitSphere3, (g x.1) ^ 2 ∂sphereMeas)) := by
  have hunif := tendsto_polyApprox_uniform hg
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x : unitSphere3 => g x.1) (hg.comp continuous_subtype_val).continuousOn
  have hB : ∀ N (x : unitSphere3), ‖(polyApprox N g x.1) ^ 2‖ ≤ (max M 0) ^ 2 := fun N x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |polyApprox N g x.1| ≤ max M 0 := by
      unfold polyApprox
      have hZ_pos := zonalNorm_pos N
      rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
      have hzk : Continuous (fun y : unitSphere3 => zonalKernel N x.1 y.1) :=
        (((continuous_const.add
          ((((continuous_const.mul ((continuous_apply 0).comp continuous_subtype_val)).add
            (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).add
            (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val))).add
            (continuous_const.mul ((continuous_apply 3).comp continuous_subtype_val)))).div_const 2).pow N)
      have hint_abs : Integrable (fun y : unitSphere3 =>
          |zonalKernel N x.1 y.1 * g y.1|) sphereMeas :=
        ((hzk.mul (hg.comp continuous_subtype_val)).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun y : unitSphere3 =>
          zonalKernel N x.1 y.1 * max M 0) sphereMeas :=
        (hzk.mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hle : |∫ y : unitSphere3, zonalKernel N x.1 y.1 * g y.1 ∂sphereMeas| ≤
          zonalNorm N * max M 0 := by
        calc
          |∫ y : unitSphere3, zonalKernel N x.1 y.1 * g y.1 ∂sphereMeas|
              ≤ ∫ y : unitSphere3, |zonalKernel N x.1 y.1 * g y.1| ∂sphereMeas :=
                abs_integral_le_integral_abs
          _ ≤ ∫ y : unitSphere3, zonalKernel N x.1 y.1 * max M 0 ∂sphereMeas :=
                integral_mono hint_abs hint_rhs fun y => by
                  rw [abs_mul, abs_of_nonneg (zonalKernel_nonneg N x.2 y.2)]
                  exact mul_le_mul_of_nonneg_left (le_trans (hM y trivial) (le_max_left M 0))
                    (zonalKernel_nonneg N x.2 y.2)
          _ = zonalNorm N * max M 0 := by rw [integral_mul_const, integral_zonalKernel N x]
      have hmul := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hZ_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hZ_pos.ne', one_mul] at hmul
    have hnn_abs : 0 ≤ |polyApprox N g x.1| := abs_nonneg _
    nlinarith only [habs, sq_abs (polyApprox N g x.1), hnn_abs, le_max_right M 0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (max M 0) ^ 2) ?_
    (integrable_const _) (fun N => ae_of_all _ (hB N)) ?_
  · intro N
    obtain ⟨p, hp⟩ := polyApprox_isPoly N hg
    have heq : (fun x : unitSphere3 => (polyApprox N g x.1) ^ 2) =
        fun x : unitSphere3 => (MvPolynomial.eval x.1 p) ^ 2 := funext fun x => by rw [hp]
    rw [heq]
    exact (((contDiff_mvPoly_eval p).continuous.comp continuous_subtype_val).pow 2).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    have hpt : Tendsto (fun N : ℕ => polyApprox N g x.1) atTop (𝓝 (g x.1)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hunif (ε / 2) (by positivity)
      refine ⟨N₀, fun N hN => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hN₀ N hN x) (by linarith only [hε])
    exact hpt.pow 2

theorem OMA.solution : OMA.R_mo_452089_R1.H2 := by
  refine ⟨sphereMeas, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro f hf ⟨x₀, hx₀, hne⟩
    refine integral_pos_of_cont_nonneg
      ((hf.continuous.comp continuous_subtype_val).pow 2)
      (fun x => sq_nonneg _)
      (x₀ := ⟨x₀, hx₀⟩) (sq_pos_of_ne_zero hne)
  · intro ω hω
    have hpt : (fun x : unitSphere3 => d2 ω x.1) =
        fun x : unitSphere3 => frameDeriv 0 (ω 0) x.1 + frameDeriv 1 (ω 1) x.1 +
          frameDeriv 2 (ω 2) x.1 := rfl
    rw [hpt]
    have hi0 : Integrable (fun x : unitSphere3 => frameDeriv 0 (ω 0) x.1) sphereMeas :=
      ((contDiff_frameDeriv 0 (hω 0)).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun x : unitSphere3 => frameDeriv 1 (ω 1) x.1) sphereMeas :=
      ((contDiff_frameDeriv 1 (hω 1)).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : unitSphere3 => frameDeriv 2 (ω 2) x.1) sphereMeas :=
      ((contDiff_frameDeriv 2 (hω 2)).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi01 : Integrable (fun x : unitSphere3 =>
        frameDeriv 0 (ω 0) x.1 + frameDeriv 1 (ω 1) x.1) sphereMeas := hi0.add hi1
    rw [integral_add hi01 hi2, integral_add hi0 hi1,
      integral_frameDeriv_eq_zero 0 (hω 0), integral_frameDeriv_eq_zero 1 (hω 1),
      integral_frameDeriv_eq_zero 2 (hω 2)]
    ring
  · intro f hf
    rw [integral_scalar_ibp hf hf]
    apply integral_congr_ae (ae_of_all _ fun x => ?_)
    refine Finset.sum_congr rfl fun a _ => by simp only [d0, sq]
  · intro f hf hmean
    have hbound : ∀ N : ℕ,
        3 * (∫ x : unitSphere3, (polyApprox N f x.1) ^ 2 ∂sphereMeas) ≤
          ∑ a : Fin 3, ∫ x : unitSphere3, (polyApprox N (frameDeriv a f) x.1) ^ 2 ∂sphereMeas := by
      intro N
      obtain ⟨p, hp⟩ := polyApprox_isPoly N hf.continuous
      have hp_mean : ∫ x : unitSphere3, MvPolynomial.eval x.1 p ∂sphereMeas = 0 := by
        have h1 : (fun x : unitSphere3 => MvPolynomial.eval x.1 p) =
            fun x : unitSphere3 => polyApprox N f x.1 := funext fun x => (hp x.1).symm
        rw [h1, integral_polyApprox N hf.continuous, hmean]
      have hpoinc := poincare_poly p hp_mean
      have hlhs : ∫ x : unitSphere3, (MvPolynomial.eval x.1 p) ^ 2 ∂sphereMeas =
          ∫ x : unitSphere3, (polyApprox N f x.1) ^ 2 ∂sphereMeas :=
        integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← hp x.1])
      have hrhs : ∫ x : unitSphere3, ∑ a : Fin 3,
            (d0 (fun y => MvPolynomial.eval y p) a x.1) ^ 2 ∂sphereMeas =
          ∑ a : Fin 3, ∫ x : unitSphere3, (polyApprox N (frameDeriv a f) x.1) ^ 2 ∂sphereMeas := by
        have hi_a : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
            Integrable (fun x : unitSphere3 => (d0 (fun y => MvPolynomial.eval y p) a x.1) ^ 2) sphereMeas :=
          fun a _ =>
            (((contDiff_frameDeriv a (contDiff_mvPoly_eval p)).continuous.comp
              continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        rw [integral_finsetSum Finset.univ hi_a]
        refine Finset.sum_congr rfl fun a _ => ?_
        apply integral_congr_ae (ae_of_all _ fun x => ?_)
        have heq : (fun y => MvPolynomial.eval y p) = polyApprox N f := funext fun y => (hp y).symm
        change (frameDeriv a (fun y => MvPolynomial.eval y p) x.1) ^ 2 = _
        rw [heq, frameDeriv_polyApprox N a hf x.2]
      linarith only [hpoinc, hlhs, hrhs]
    have hlimL : Tendsto (fun N : ℕ => 3 * ∫ x : unitSphere3, (polyApprox N f x.1) ^ 2 ∂sphereMeas)
        atTop (𝓝 (3 * ∫ x : unitSphere3, (f x.1) ^ 2 ∂sphereMeas)) :=
      tendsto_const_nhds.mul (tendsto_integral_sq_of_uniform hf.continuous)
    have hlimR : Tendsto (fun N : ℕ =>
          ∑ a : Fin 3, ∫ x : unitSphere3, (polyApprox N (frameDeriv a f) x.1) ^ 2 ∂sphereMeas)
        atTop (𝓝 (∑ a : Fin 3, ∫ x : unitSphere3, (frameDeriv a f x.1) ^ 2 ∂sphereMeas)) :=
      tendsto_finsetSum _ fun a _ => tendsto_integral_sq_of_uniform (contDiff_frameDeriv a hf).continuous
    have hle := le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall hbound)
    have hrhs_eq :
        ∫ x : unitSphere3, ∑ a : Fin 3, (d0 f a x.1) ^ 2 ∂sphereMeas =
          ∑ a : Fin 3, ∫ x : unitSphere3, (frameDeriv a f x.1) ^ 2 ∂sphereMeas := by
      have hi_a : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun x : unitSphere3 => (d0 f a x.1) ^ 2) sphereMeas := fun a _ =>
        (((contDiff_frameDeriv a hf).continuous.comp continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum Finset.univ hi_a]
      rfl
    linarith only [hle, hrhs_eq]

