import OMAStatements.S_mo_365847

-- Problem: Approximation in fractional Sobolev space
-- Credit: @magician-blue

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace OMA.S_mo_365847

private def unitBall (d : ℕ) : Opens (Space d) :=
  ⟨ball 0 1, isOpen_ball⟩

private theorem unitBall_hasLipschitzBoundary (d : ℕ) : HasLipschitzBoundary (unitBall d) := by
  intro a ha
  change a ∈ frontier (ball (0 : Space d) 1) at ha
  rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at ha
  let R (w : Space d) := min ‖w‖ (1 / 2)
  let S (w : Space d) := Real.sqrt (1 - R w ^ 2)
  have hR₀ (w) : 0 ≤ R w := le_min (norm_nonneg _) (by norm_num)
  have hR₁ (w) : R w ≤ 1 / 2 := min_le_right _ _
  have hSsq (w) : S w ^ 2 = 1 - R w ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [hR₀ w, hR₁ w, mul_nonneg (hR₀ w) (sub_nonneg.mpr (hR₁ w))]
  have hS₀ (w) : 0 ≤ S w := Real.sqrt_nonneg _
  have hS₁ (w) : 1 / 2 ≤ S w := by
    by_contra! h
    nlinarith [hSsq w, hS₀ w, hR₀ w, hR₁ w,
      mul_nonneg (hR₀ w) (sub_nonneg.mpr (hR₁ w)),
      mul_nonneg (hS₀ w) (sub_nonneg.mpr h.le)]
  have hRlip : LipschitzWith 1 R := by
    simpa [R] using (lipschitzWith_one_norm (E := Space d)).min
      (LipschitzWith.const (α := Space d) (1 / 2 : ℝ))
  let g (w : Space d) := 1 - S w
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g, dist_eq_norm, sub_sub_sub_cancel_left, Real.norm_eq_abs, abs_sub_comm (S y),
      NNReal.coe_one, one_mul]
    calc
      |S x - S y| ≤ |S x - S y| * (S x + S y) := by
        have := hS₁ x
        have := hS₁ y
        nlinarith [abs_nonneg (S x - S y)]
      _ = |R x - R y| * (R x + R y) := by
        rw [← abs_of_nonneg (add_nonneg (hS₀ x) (hS₀ y)), ← abs_mul,
            ← abs_of_nonneg (add_nonneg (hR₀ x) (hR₀ y)), ← abs_mul]
        rw [show (S x - S y) * (S x + S y) = -((R x - R y) * (R x + R y)) by
          nlinarith [hSsq x, hSsq y], abs_neg]
      _ ≤ |R x - R y| := by
        have := hR₁ x
        have := hR₁ y
        nlinarith [abs_nonneg (R x - R y)]
      _ ≤ ‖x - y‖ := by simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul]
        using hRlip.dist_le_mul x y
  refine ⟨-a, 1 / 2, 1, g, by simpa only [norm_neg] using ha, by norm_num, hg, ?_, ?_⟩
  · norm_num [g, S, R]
  intro x hx
  let z := x - a
  let t := ⟪z, (-a)⟫
  let w := z - t • (-a)
  change x ∈ ball (0 : Space d) 1 ↔ g w < t
  rw [mem_ball, dist_zero_right]
  have hz : ‖z‖ < 1 / 2 := by simpa only [mem_ball, dist_eq_norm, z] using hx
  have ht : |t| ≤ ‖z‖ := by
    simpa only [t, norm_neg, ha, mul_one] using abs_real_inner_le_norm z (-a)
  have hw : ‖w‖ ^ 2 = ‖z‖ ^ 2 - t ^ 2 := by
    dsimp only [w]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_neg, ha, mul_one,
      Real.norm_eq_abs, sq_abs]
    change ‖z‖ ^ 2 - 2 * (t * t) + t ^ 2 = _
    ring
  have hwlt : ‖w‖ < 1 / 2 := by
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    nlinarith [hw, (sq_lt_sq₀ (norm_nonneg z) (by norm_num)).mpr hz, sq_nonneg t]
  have hP : ‖x‖ ^ 2 = ‖w‖ ^ 2 + (1 - t) ^ 2 := by
    have hi : ⟪z, a⟫ = -t := by simp [t]
    have hzx : z + a = x := sub_add_cancel x a
    rw [← hzx, norm_add_sq_real, hi, ha, hw]
    ring
  have hSq : S w ^ 2 = 1 - ‖w‖ ^ 2 := by
    simpa only [R, min_eq_left hwlt.le] using hSsq w
  have htm : 0 ≤ 1 - t := by linarith [le_abs_self t]
  rw [show g w < t ↔ 1 - t < S w by dsimp [g]; constructor <;> intro h <;> linarith,
    ← sq_lt_sq₀ htm (hS₀ w), ← sq_lt_sq₀ (norm_nonneg x) zero_le_one, hP, hSq]
  constructor <;> intro h <;> nlinarith


private theorem endpoint_inner_eq_top {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    {f : Space d → ℝ} {x : Space d} (hx : x ∈ Ω)
    {A : Space d →L[ℝ] ℝ} (hA : HasFDerivAt f A x) (hA0 : A ≠ 0) :
    (∫⁻ y in (Ω : Set (Space d)), ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ (d + 1))) = ⊤ := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA0 (ContinuousLinearMap.ext h)
  let a := |A v|
  have ha : 0 < a := abs_pos.mpr hv
  let η := a / (4 * (‖A‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let B := ‖v‖ + η
  have hB : 0 < B := by dsimp [B]; positivity
  have hAη : ‖A‖ * η ≤ a / 4 := by
    dsimp [η]
    have hden : 0 < 4 * (‖A‖ + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have herr : ∀ᶠ y in 𝓝 x, |f y - f x - A (y - x)| ≤ (a / (4 * B)) * ‖y - x‖ := by
    simpa only [Real.norm_eq_abs] using
      (hasFDerivAt_iff_isLittleO.mp hA).bound (show 0 < a / (4 * B) by positivity)
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp (herr.and (Ω.isOpen.mem_nhds hx))
  let D (t : ℝ) := ball (x + t • v) (t * η)
  have hgeom {t : ℝ} (ht : 0 < t) {y : Space d} (hy : y ∈ D t) :
      ‖y - x‖ ≤ B * t ∧ ‖y - x - t • v‖ ≤ t * η := by
    have hy' : ‖y - x - t • v‖ < t * η := by
      simpa only [D, mem_ball, dist_eq_norm, sub_sub] using hy
    refine ⟨?_, hy'.le⟩
    calc
      ‖y - x‖ = ‖(y - x - t • v) + t • v‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x - t • v‖ + ‖t • v‖ := norm_add_le ..
      _ ≤ B * t := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        dsimp [B]
        linarith [hy'.le]
  let K (y : Space d) := ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ (d + 1))
  let c := a / (2 * B ^ (d + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hbnd {t : ℝ} (ht : 0 < t) (htr : t < r / B) {y : Space d} (hy : y ∈ D t) :
      y ∈ Ω ∧ ENNReal.ofReal (c / t ^ d) ≤ K y := by
    obtain ⟨hyx, hyv⟩ := hgeom ht hy
    have hyr : y ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      exact hyx.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hB).mp htr)
    obtain ⟨he, hyΩ⟩ := hrSub hyr
    refine ⟨hyΩ, ENNReal.ofReal_le_ofReal ?_⟩
    have he' : |f y - f x - A (y - x)| ≤ (a / 4) * t := by
      calc
        _ ≤ (a / (4 * B)) * ‖y - x‖ := he
        _ ≤ (a / (4 * B)) * (B * t) := by gcongr
        _ = (a / 4) * t := by field_simp
    have hv' : |A (y - x) - t * A v| ≤ (a / 4) * t := by
      rw [← smul_eq_mul, ← map_smul, ← map_sub, ← Real.norm_eq_abs]
      calc
        ‖A (y - x - t • v)‖ ≤ ‖A‖ * ‖y - x - t • v‖ := A.le_opNorm _
        _ ≤ ‖A‖ * (t * η) := by gcongr
        _ = (‖A‖ * η) * t := by ring
        _ ≤ (a / 4) * t := by gcongr
    have hnum : a / 2 * t ≤ |f x - f y| := by
      have hsum : t * a ≤ |f y - f x| + |f y - f x - A (y - x)| + |A (y - x) - t * A v| := by
        calc
          t * a = |t * A v| := by rw [abs_mul, abs_of_pos ht]
          _ = |(f y - f x) - (f y - f x - A (y - x)) - (A (y - x) - t * A v)| := by
            congr 1
            ring
          _ ≤ |(f y - f x) - (f y - f x - A (y - x))| + |A (y - x) - t * A v| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le ((f y - f x) - (f y - f x - A (y - x))) 0 (A (y - x) - t * A v))
          _ ≤ _ := by
            gcongr
            simpa only [sub_zero, zero_sub, abs_neg] using
              (abs_sub_le (f y - f x) 0 (f y - f x - A (y - x)))
      rw [abs_sub_comm]
      linarith
    have hyne : x ≠ y := by
      rintro rfl
      simp only [sub_self, abs_zero] at hnum
      exact (not_le_of_gt (by positivity : 0 < a / 2 * t)) hnum
    calc
      c / t ^ d = (a / 2 * t) / (B * t) ^ (d + 1) := by
        dsimp [c]
        rw [mul_pow, pow_succ t, pow_succ B]
        field_simp
      _ ≤ |f x - f y| / ‖x - y‖ ^ (d + 1) := by
        have hnorm : ‖x - y‖ ≤ B * t := by simpa only [norm_sub_rev] using hyx
        exact div_le_div₀ (abs_nonneg _) hnum
          (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyne)) _)
          (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
  let V := volume (ball (0 : Space d) 1)
  have hV : 0 < V := measure_ball_pos _ _ zero_lt_one
  have hVtop : V ≠ ⊤ := measure_ball_lt_top.ne
  have hvol (t : ℝ) (ht : 0 < t) :
      volume (D t) = ENNReal.ofReal ((t * η) ^ d) * V := by
    simpa only [D, V, finrank_euclideanSpace, Fintype.card_fin] using
      (Measure.addHaar_ball_of_pos (volume : Measure (Space d)) (x + t • v)
        (mul_pos ht hη))
  let e := ENNReal.ofReal (c * η ^ d) * V
  have he : 0 < e := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hV.ne'
  by_contra hn
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hn he.ne'
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal ((t * η) ^ d) * V) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => (t * η) ^ d) := by fun_prop
    have hlim' := (ENNReal.continuous_ofReal.comp hcont).tendsto 0
    have hlim'' := ENNReal.Tendsto.mul_const hlim' (Or.inr hVtop)
    simpa [zero_pow hd.ne'] using hlim''
  have hsmallBall : ∀ᶠ t : ℝ in 𝓝[>] 0, volume (D t) < δ := by
    filter_upwards [(hlim.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht0
    rwa [hvol t ht0]
  obtain ⟨t, ⟨htδ, htr⟩, ht⟩ := (((hsmallBall.and
    ((gt_mem_nhds (div_pos hr hB)).filter_mono nhdsWithin_le_nhds)).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0))).exists
  have hsub : D t ⊆ (Ω : Set (Space d)) := fun y hy => (hbnd ht htr hy).1
  have hres : (volume.restrict (Ω : Set (Space d))).restrict (D t) = volume.restrict (D t) := by
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hsub]
  have hlow : e ≤ ∫⁻ y in D t, K y := calc
    e = ENNReal.ofReal (c / t ^ d) * volume (D t) := by
      dsimp only [e]
      rw [hvol t ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_pow]
      field_simp
    _ = ∫⁻ _ in D t, ENNReal.ofReal (c / t ^ d) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in D t, K y := setLIntegral_mono' measurableSet_ball fun y hy => (hbnd ht htr hy).2
  have htδ' : (volume.restrict (Ω : Set (Space d))) (D t) < δ := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub]
    exact htδ
  have hs := hsmall (D t) htδ'
  rw [hres] at hs
  exact not_lt_of_ge hlow hs

/-- At order one a smooth function of finite regional energy has zero derivative. -/
private theorem endpoint_fderiv_eq_zero {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hfin : seminormPow Ω 1 1 f < ⊤)
    {x : Space d} (hx : x ∈ Ω) : fderiv ℝ f x = 0 := by
  by_contra h
  let U : Set (Space d) := (Ω : Set (Space d)) ∩ {x | fderiv ℝ f x ≠ 0}
  have hU : IsOpen U := Ω.isOpen.inter
    (isOpen_ne_fun (hf.continuous_fderiv (by norm_num)) continuous_const)
  have hUpos : 0 < volume U := hU.measure_pos volume ⟨x, hx, h⟩
  have hd' : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by simp
  unfold seminormPow at hfin
  simp only [mul_one, Real.rpow_one, hd', Real.rpow_natCast] at hfin
  refine hfin.not_ge ?_
  calc
    ⊤ = ∫⁻ _ in U, (⊤ : ℝ≥0∞) := by rw [setLIntegral_const, ENNReal.top_mul hUpos.ne']
    _ ≤ ∫⁻ z in U, ∫⁻ y in (Ω : Set (Space d)), ENNReal.ofReal (|f z - f y| / ‖z - y‖ ^ (d + 1)) :=
      setLIntegral_mono' hU.measurableSet fun z hz =>
        (endpoint_inner_eq_top hd hz.1 (hf.differentiable (by norm_num) z).hasFDerivAt hz.2).ge
    _ ≤ _ := lintegral_mono_set inter_subset_left

private theorem unitBall_not_testFunctionsDense {d : ℕ} (hd : 0 < d) :
    ¬ TestFunctionsDense (unitBall d) 1 1 := by
  let S : Set (Space d) := ball 0 1
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [S] using
    (measure_ball_lt_top (μ := (volume : Measure (Space d))) (x := (0 : Space d)) (r := 1))⟩
  have hSpos : 0 < volume S := measure_ball_pos _ _ zero_lt_one
  intro h
  have hu : MemW (unitBall d) 1 1 (fun _ => 1) := by
    refine ⟨?_, ?_⟩
    · change MemLp (fun _ : Space d => (1 : ℝ)) (ENNReal.ofReal 1) (volume.restrict S)
      simpa only [ENNReal.ofReal_one] using
        (memLp_const (μ := volume.restrict S) (p := (1 : ℝ≥0∞)) (1 : ℝ))
    · simp [seminormPow, Real.rpow_one]
  obtain ⟨φ, hφ, hε⟩ := h (fun _ => 1) hu (volume S) hSpos
  have hdiff : ContDiff ℝ 1 φ := φ.contDiff.of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))
  have hder (x) (hx : x ∈ S) : fderiv ℝ φ x = 0 :=
    endpoint_fderiv_eq_zero hd hdiff hφ.2 hx
  have hconst : EqOn (φ : Space d → ℝ) (fun _ => φ 0) S := by
    intro x hx
    refine (convex_ball (0 : Space d) 1).is_const_of_fderivWithin_eq_zero
      (hdiff.differentiable (by norm_num)).differentiableOn (fun y hy => ?_) hx (mem_ball_self zero_lt_one)
    rw [fderivWithin_of_isOpen isOpen_ball hy, hder y hy]
  let z : Space d := PiLp.single 2 (⟨0, hd⟩ : Fin d) (1 : ℝ)
  have hz : ‖z‖ = 1 := by simp [z, PiLp.norm_single]
  have hzcl : z ∈ closure S := by
    rw [show S = ball 0 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right, hz]
  have hzout : z ∉ (unitBall d : Set (Space d)) := by
    change z ∉ ball (0 : Space d) 1
    simp [mem_ball, hz]
  have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzout (φ.tsupport_subset h))
  have hφ0 : φ 0 = 0 := (hconst.closure φ.continuous continuous_const hzcl).symm.trans hφz
  have hL : (∫⁻ x in S, ENNReal.ofReal (|1 - φ x| ^ (1 : ℝ))) = volume S := by
    calc
      _ = ∫⁻ _ in S, (1 : ℝ≥0∞) := setLIntegral_congr_fun isOpen_ball.measurableSet
        (fun x hx => by simp [hconst hx, hφ0])
      _ = _ := by simp
  exact (lt_irrefl (volume S)) (calc
    volume S = ∫⁻ x in S, ENNReal.ofReal (|1 - φ x| ^ (1 : ℝ)) := hL.symm
    _ ≤ _ := le_self_add
    _ < volume S := hε)

theorem universal_density_only_if {d : ℕ} (hd : 0 < d) {p s : ℝ}
    (hp : 1 ≤ p) (hsp : s ≤ 1 / p)
    (h : ∀ Ω : Opens (Space d), HasLipschitzBoundary Ω → TestFunctionsDense Ω s p) :
    s < 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hsle : s ≤ 1 := hsp.trans ((div_le_iff₀ hp0).mpr (by simpa using hp))
  by_contra! hns
  have hs : s = 1 := le_antisymm hsle hns
  subst s
  have hp' : p = 1 := le_antisymm (by simpa using (le_div_iff₀ hp0).mp hsp) hp
  subst p
  exact unitBall_not_testFunctionsDense hd (h _ (unitBall_hasLipschitzBoundary d))


private noncomputable def energyDensity {d : ℕ} (s p : ℝ) (f : Space d → ℝ)
    (z : Space d × Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (|f z.1 - f z.2| ^ p / ‖z.1 - z.2‖ ^ ((d : ℝ) + s * p))

private theorem aemeasurable_energyDensity {d : ℕ} {μ : Measure (Space d)} [SFinite μ]
    {f : Space d → ℝ} (hf : AEMeasurable f μ) (s p : ℝ) :
    AEMeasurable (energyDensity s p f) (μ.prod μ) := by
  have hf₁ := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := μ))
  have hf₂ := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ))
  unfold energyDensity
  fun_prop

private theorem seminormPow_eq_lintegral_prod {d : ℕ} {Ω : Opens (Space d)} {f : Space d → ℝ}
    (hf : AEMeasurable f (volume.restrict (Ω : Set (Space d)))) (s p : ℝ) :
    seminormPow Ω s p f =
      ∫⁻ z, energyDensity s p f z ∂(volume.restrict (Ω : Set (Space d))).prod (volume.restrict (Ω : Set (Space d))) :=
  (lintegral_prod _ (aemeasurable_energyDensity hf s p)).symm

private theorem energyDensity_comp_le {d : ℕ} {s p : ℝ} (hp : 0 ≤ p) {R : ℝ → ℝ}
    (hR : LipschitzWith 1 R) (f : Space d → ℝ) (z : Space d × Space d) :
    energyDensity s p (R ∘ f) z ≤ energyDensity s p f z := by
  have h := hR.dist_le_mul (f z.1) (f z.2)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) h hp) (by positivity))

private theorem memW_comp_contraction {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ}
    (hp : 0 ≤ p) {f : Space d → ℝ} (hf : MemW Ω s p f)
    {R : ℝ → ℝ} (hR : LipschitzWith 1 R) (hR₀ : R 0 = 0) :
    MemW Ω s p (R ∘ f) := by
  have hmeas : AEStronglyMeasurable (R ∘ f) (volume.restrict (Ω : Set (Space d))) :=
    hR.continuous.comp_aestronglyMeasurable hf.1.1
  refine ⟨hf.1.mono hmeas ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    have h := hR.dist_le_mul (f x) 0
    simpa [dist_eq_norm, hR₀] using h
  · have hf' := hf.2
    rw [seminormPow_eq_lintegral_prod hmeas.aemeasurable]
    rw [seminormPow_eq_lintegral_prod hf.1.1.aemeasurable] at hf'
    exact (lintegral_mono (energyDensity_comp_le hp hR f)).trans_lt hf'

private theorem abs_clip_le (N : ℕ) (r : ℝ) :
    |max (-(N : ℝ)) (min (N : ℝ) r)| ≤ N := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [show (0 : ℝ) ≤ N by positivity]) (min_le_left _ _)⟩

private theorem clip_eq_of_abs_le (N : ℕ) {r : ℝ} (h : |r| ≤ N) :
    max (-(N : ℝ)) (min (N : ℝ) r) = r := by
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem lipschitz_residual_of_monotone {R : ℝ → ℝ}
    (hR : LipschitzWith 1 R) (hm : Monotone R) :
    LipschitzWith 1 (fun x => x - R x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  have h {u v : ℝ} (huv : u ≤ v) : |(v - R v) - (u - R u)| ≤ |v - u| := by
    have hL := hR.dist_le_mul v u
    simp only [Real.dist_eq, NNReal.coe_one, one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hm huv)), abs_of_nonneg (sub_nonneg.mpr huv)] at hL
    have hR' := hm huv
    have h₀ : 0 ≤ (v - R v) - (u - R u) := by linarith
    rw [abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith
  rcases le_total y x with hxy | hyx
  · exact h hxy
  · rw [abs_sub_comm (x - R x), abs_sub_comm x]
    exact h hyx

/-- Truncation of the range approximates any member in the two defining integrals. -/
private theorem exists_bounded_approx {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ}
    (hp : 0 < p) {f : Space d → ℝ} (hf : MemW Ω s p f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Space d → ℝ, MemW Ω s p g ∧ (∃ C : ℝ, ∀ x, |g x| ≤ C) ∧
      (∫⁻ x in (Ω : Set (Space d)), ENNReal.ofReal (|f x - g x| ^ p)) +
        seminormPow Ω s p (fun x => f x - g x) < ε := by
  let μ := volume.restrict (Ω : Set (Space d))
  let T (N : ℕ) (r : ℝ) := max (-(N : ℝ)) (min (N : ℝ) r)
  let R (N : ℕ) (r : ℝ) := r - T N r
  have hT (N : ℕ) : LipschitzWith 1 (T N) := by
    simpa only [T, id_eq, min_comm] using
      (LipschitzWith.id.min_const (N : ℝ)).const_max (-(N : ℝ))
  have hR (N : ℕ) : LipschitzWith 1 (R N) := lipschitz_residual_of_monotone (hT N)
    (fun _ _ h => max_le_max_left _ (min_le_min_left _ h))
  have hT₀ (N : ℕ) : T N 0 = 0 := clip_eq_of_abs_le N (by simp)
  have hR₀ (N : ℕ) : R N 0 = 0 := by simp [R, hT₀]
  have hRabs (N : ℕ) (r : ℝ) : |R N r| ≤ |r| := by
    simpa [Real.dist_eq, hR₀] using (hR N).dist_le_mul r 0
  have hRzero (r : ℝ) : ∀ᶠ N : ℕ in atTop, R N r = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge |r|
    filter_upwards [eventually_ge_atTop N] with M hM
    dsimp only [R, T]
    rw [clip_eq_of_abs_le M (hN.trans (by exact_mod_cast hM)), sub_self]
  have hRmeas (N : ℕ) : AEMeasurable (R N ∘ f) μ :=
    (hR N).continuous.measurable.comp_aemeasurable hf.1.1.aemeasurable
  have hL1 : Tendsto (fun N => ∫⁻ x, ENNReal.ofReal (|R N (f x)| ^ p) ∂μ) atTop (𝓝 0) := by
    have hfin : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) ≠ ⊤ := by
      have hpow := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.1.2
      simpa only [ENNReal.toReal_ofReal hp.le, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] using hpow.ne
    simpa only [Function.comp_apply, lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ)
        (f := fun _ => 0) (fun x => ENNReal.ofReal (|f x| ^ p))
        (fun n => (show Measurable (fun r : ℝ => ENNReal.ofReal (|r| ^ p)) by
          fun_prop).comp_aemeasurable (hRmeas n))
        (fun n => Eventually.of_forall fun x =>
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hRabs n _) hp.le))
        hfin (Eventually.of_forall fun x =>
          tendsto_const_nhds.congr' ((hRzero (f x)).mono fun n hn => by simp [hn, Real.zero_rpow hp.ne'])))
  have hL2 : Tendsto (fun N => seminormPow Ω s p (R N ∘ f)) atTop (𝓝 0) := by
    simp_rw [seminormPow_eq_lintegral_prod (hRmeas _)]
    have hfin : (∫⁻ z, energyDensity s p f z ∂μ.prod μ) ≠ ⊤ :=
      ((seminormPow_eq_lintegral_prod hf.1.1.aemeasurable s p).symm ▸ hf.2).ne
    simpa only [Function.comp_apply, lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ.prod μ)
        (f := fun _ => 0) (energyDensity s p f)
        (fun N => aemeasurable_energyDensity (hRmeas N) s p)
        (fun N => Eventually.of_forall (energyDensity_comp_le hp.le (hR N) f)) hfin
        (Eventually.of_forall fun z =>
          tendsto_const_nhds.congr' (((hRzero (f z.1)).and (hRzero (f z.2))).mono
            fun n hn => by simp [energyDensity, hn.1, hn.2, Real.zero_rpow hp.ne'])))
  have ht := hL1.add hL2
  rw [zero_add] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨T N ∘ f, memW_comp_contraction hp.le hf (hT N) (hT₀ N),
    ⟨N, fun x => abs_clip_le N (f x)⟩, hN⟩


/-- An integrable radial bound with positive excess exponents at the origin and infinity. -/
private theorem integrable_radial_kernel {d : ℕ} (hd : 0 < d) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : Space d => if ‖x‖ ≤ 1 then ‖x‖ ^ (a - d) else ‖x‖ ^ (-b - d)) := by
  have hd' : 0 < Module.finrank ℝ (Space d) := by simpa using hd
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos hd'
  let F (r : ℝ) := if r ≤ 1 then r ^ (a - d) else r ^ (-b - d)
  change Integrable (fun x : Space d => F ‖x‖)
  rw [integrable_fun_norm_addHaar (volume : Measure (Space d)) (f := F), finrank_euclideanSpace, Fintype.card_fin]
  have hd₁ : 1 ≤ d := hd
  have hnear : IntegrableOn (fun r : ℝ => r ^ (d - 1 : ℕ) • F r) (Ioc 0 1) := by
    have h' : IntegrableOn (fun r : ℝ => r ^ (a - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)).1
    refine h'.congr_fun (fun r hr => ?_) measurableSet_Ioc
    dsimp only [F]
    rw [if_pos hr.2, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hr.1]
    congr 1
    rw [Nat.cast_sub hd₁, Nat.cast_one]
    ring
  have hfar : IntegrableOn (fun r : ℝ => r ^ (d - 1 : ℕ) • F r) (Ioi 1) := by
    have h' := integrableOn_Ioi_rpow_of_lt (a := -b - 1) (c := 1) (by linarith) zero_lt_one
    refine h'.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr' : 0 < r := zero_lt_one.trans hr
    dsimp only [F]
    rw [if_neg hr.not_ge, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hr']
    congr 1
    rw [Nat.cast_sub hd₁, Nat.cast_one]
    ring
  refine (hnear.union hfar).mono_set ?_
  intro r hr
  rcases le_or_gt r 1 with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr h

private noncomputable def fractionalKernel {d : ℕ} (s p : ℝ) (z : Space d) : ℝ :=
  (min ‖z‖ 1) ^ p / ‖z‖ ^ ((d : ℝ) + s * p)

private theorem fractionalKernel_nonneg {d : ℕ} (s p : ℝ) (z : Space d) :
    0 ≤ fractionalKernel s p z := by unfold fractionalKernel; positivity

private theorem measurable_fractionalKernel {d : ℕ} (s p : ℝ) :
    Measurable (fractionalKernel s p : Space d → ℝ) := by
  unfold fractionalKernel
  fun_prop

private theorem integrable_fractionalKernel {d : ℕ} (hd : 0 < d) {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p) :
    Integrable (fractionalKernel s p : Space d → ℝ) := by
  have hd' : 0 < Module.finrank ℝ (Space d) := by simpa using hd
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos hd'
  refine (integrable_radial_kernel hd (a := (1 - s) * p) (b := s * p)
    (mul_pos (sub_pos.mpr hs₁) hp) (mul_pos hs hp)).congr ?_
  have hzero : ∀ᵐ z ∂(volume : Measure (Space d)), z ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hzero] with z hz
  unfold fractionalKernel
  by_cases h : ‖z‖ ≤ 1
  · rw [if_pos h, min_eq_left h, ← Real.rpow_sub (norm_pos_iff.mpr hz)]
    congr 1
    ring
  · rw [if_neg h, min_eq_right (le_of_not_ge h), Real.one_rpow, one_div,
      show -(s * p) - d = -((d : ℝ) + s * p) by ring, Real.rpow_neg (norm_nonneg _)]

/-- Compactly supported Lipschitz functions belong to the regional space when (0<s<1). -/
private theorem memW_of_lipschitz_hasCompactSupport {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    {f : Space d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (hfc : HasCompactSupport f) :
    MemW Ω s p f := by
  classical
  refine ⟨hf.continuous.memLp_of_hasCompactSupport hfc, ?_⟩
  let S := tsupport f
  have hS : MeasurableSet S := isClosed_closure.measurableSet
  have hSfin : volume S < ⊤ := hfc.measure_lt_top
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  let C := max (L : ℝ) (2 * M)
  have hC₀ : 0 ≤ C := L.coe_nonneg.trans (le_max_left _ _)
  let k (z : Space d) := ENNReal.ofReal (fractionalKernel s p z)
  have hk : Measurable k := (measurable_fractionalKernel s p).ennreal_ofReal
  have hkfin : (∫⁻ z, k z) < ⊤ := (integrable_fractionalKernel hd hs hs₁ hp).lintegral_lt_top
  let I : Space d → ℝ≥0∞ := S.indicator (fun _ => ENNReal.ofReal (C ^ p))
  have hI : Measurable I := measurable_const.indicator hS
  let B (x y : Space d) := I x * k (x - y)
  have hB : Measurable (Function.uncurry B) := by
    exact (hI.comp measurable_fst).mul (hk.comp (measurable_fst.sub measurable_snd))
  have hBfin : (∫⁻ x, ∫⁻ y, B x y) < ⊤ := by
    have hInner (x : Space d) : (∫⁻ y, B x y) = I x * (∫⁻ z, k z) := by
      dsimp only [B]
      have hm : Measurable (fun y : Space d => k (x - y)) :=
        hk.comp (show Measurable (fun y : Space d => x - y) by fun_prop)
      rw [lintegral_const_mul _ hm, lintegral_sub_left_eq_self]
    simp_rw [hInner]
    rw [lintegral_mul_const'' _ hI.aemeasurable, show I = S.indicator (fun _ => ENNReal.ofReal (C ^ p)) from rfl,
      lintegral_indicator hS, setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSfin) hkfin
  have hdiff (x y : Space d) : |f x - f y| ≤ C * min ‖x - y‖ 1 := by
    by_cases h : ‖x - y‖ ≤ 1
    · rw [min_eq_left h]
      have hh := hf.dist_le_mul x y
      rw [Real.dist_eq, dist_eq_norm] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [min_eq_right (le_of_not_ge h), mul_one]
      have hh : |f x - f y| ≤ |f x| + |f y| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (f x) 0 (f y)
      exact hh.trans ((show |f x| + |f y| ≤ 2 * M by
        linarith [hM x, hM y, Real.norm_eq_abs (f x), Real.norm_eq_abs (f y)]).trans (le_max_right _ _))
  let E (x y : Space d) := ENNReal.ofReal (|f x - f y| ^ p / ‖x - y‖ ^ ((d : ℝ) + s * p))
  have hE (x y : Space d) : E x y ≤ ENNReal.ofReal (C ^ p) * k (x - y) := by
    have hpow := Real.rpow_le_rpow (abs_nonneg _) (hdiff x y) hp.le
    rw [Real.mul_rpow hC₀ (le_min (norm_nonneg _) zero_le_one)] at hpow
    dsimp only [E, k, fractionalKernel]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC₀ _), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hpow (by positivity))
  have hMajor (x y : Space d) : E x y ≤ B x y + B y x := by
    by_cases hx : x ∈ S
    · exact (hE x y).trans (by simpa only [B, I, indicator_of_mem hx] using
        (le_self_add : B x y ≤ B x y + B y x))
    · by_cases hy : y ∈ S
      · have hsym : E x y = E y x := by simp only [E, abs_sub_comm (f x), norm_sub_rev x y]
        rw [hsym]
        exact (hE y x).trans (by simpa only [B, I, indicator_of_mem hy] using
          (le_add_self : B y x ≤ B x y + B y x))
      · have h₁ := image_eq_zero_of_notMem_tsupport (f := f) hx
        have h₂ := image_eq_zero_of_notMem_tsupport (f := f) hy
        simp [E, h₁, h₂, Real.zero_rpow hp.ne']
  have hfl : (∫⁻ x, ∫⁻ y, E x y) < ⊤ := by
    apply (lintegral_mono fun x => lintegral_mono (hMajor x)).trans_lt
    have hsplit (x : Space d) : (∫⁻ y, B x y + B y x) = (∫⁻ y, B x y) + (∫⁻ y, B y x) :=
      lintegral_add_left (hB.comp (measurable_const.prodMk measurable_id)) _
    simp_rw [hsplit]
    rw [lintegral_add_left, ← lintegral_lintegral_swap hB.aemeasurable]
    · exact ENNReal.add_lt_top.mpr ⟨hBfin, hBfin⟩
    · exact hB.lintegral_prod_right
  exact (lintegral_mono' Measure.restrict_le_self
    (fun x => lintegral_mono' Measure.restrict_le_self le_rfl)).trans_lt hfl

private theorem testFunction_memW {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p) (φ : TestFunction Ω ℝ ⊤) :
    MemW Ω s p φ := by
  obtain ⟨L, hL⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  exact memW_of_lipschitz_hasCompactSupport hd hs hs₁ hp hL φ.hasCompactSupport

private theorem lintegral_abs_rpow_lt_top {d : ℕ} {μ : Measure (Space d)} {p : ℝ}
    (hp : 0 < p) {f : Space d → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ) < ⊤ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.2
  simpa only [ENNReal.toReal_ofReal hp.le, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le] using h

private theorem rpow_add_bound {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  calc
    (a + b) ^ p ≤ (2 * max a b) ^ p := by
      apply Real.rpow_le_rpow (add_nonneg ha hb) _ hp
      linarith [le_max_left a b, le_max_right a b]
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)

private theorem energyDensity_cutoff_le {d : ℕ} {s p : ℝ} (hp : 0 ≤ p)
    (u : Space d → ℝ) {χ : Space d → ℝ} (hχ : LipschitzWith 1 χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) (z : Space d × Space d) :
    energyDensity s p (fun x => χ x * u x) z ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (energyDensity s p u z +
        ENNReal.ofReal (fractionalKernel s p (z.1 - z.2)) * ENNReal.ofReal (|u z.2| ^ p)) := by
  let x := z.1
  let y := z.2
  let δ := min ‖x - y‖ 1
  have hδ : 0 ≤ δ := le_min (norm_nonneg _) zero_le_one
  have hdiff : |χ x - χ y| ≤ δ := by
    apply le_min
    · simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using hχ.dist_le_mul x y
    · rw [abs_le]
      constructor <;> linarith [hχ₀ x, hχ₀ y, hχ₁ x, hχ₁ y]
  have h : |χ x * u x - χ y * u y| ≤ |u x - u y| + δ * |u y| := by
    rw [show χ x * u x - χ y * u y = χ x * (u x - u y) + (χ x - χ y) * u y by ring]
    calc
      _ ≤ |χ x * (u x - u y)| + |(χ x - χ y) * u y| := abs_add_le ..
      _ ≤ _ := by
        simp only [abs_mul, abs_of_nonneg (hχ₀ x)]
        exact add_le_add (by calc
          χ x * |u x - u y| ≤ 1 * |u x - u y| :=
            mul_le_mul_of_nonneg_right (hχ₁ x) (abs_nonneg _)
          _ = _ := one_mul _) (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
  let D := ‖x - y‖ ^ ((d : ℝ) + s * p)
  have hp' : |χ x * u x - χ y * u y| ^ p ≤ (2 : ℝ) ^ p *
      (|u x - u y| ^ p + δ ^ p * |u y| ^ p) := by
    rw [← Real.mul_rpow hδ (abs_nonneg _)]
    exact (Real.rpow_le_rpow (abs_nonneg _) h hp).trans (rpow_add_bound hp (abs_nonneg _) (by positivity))
  change ENNReal.ofReal (|χ x * u x - χ y * u y| ^ p / D) ≤
    ENNReal.ofReal ((2 : ℝ) ^ p) * (ENNReal.ofReal (|u x - u y| ^ p / D) +
      ENNReal.ofReal (δ ^ p / D) * ENNReal.ofReal (|u y| ^ p))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← add_div, ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hp' (by positivity))

private theorem cutoff_domination_finite {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p) {u : Space d → ℝ}
    (hu : MemW Ω s p u) :
    let μ := volume.restrict (Ω : Set (Space d))
    let D (z : Space d × Space d) := ENNReal.ofReal ((2 : ℝ) ^ p) *
      (energyDensity s p u z +
        ENNReal.ofReal (fractionalKernel s p (z.1 - z.2)) * ENNReal.ofReal (|u z.2| ^ p))
    (∫⁻ z, D z ∂μ.prod μ) < ⊤ := by
  dsimp only
  let μ := volume.restrict (Ω : Set (Space d))
  let k (x : Space d) := ENNReal.ofReal (fractionalKernel s p x)
  let a (x : Space d) := ENNReal.ofReal (|u x| ^ p)
  let B (z : Space d × Space d) := k (z.1 - z.2) * a (z.2)
  have hk : Measurable k := (measurable_fractionalKernel s p).ennreal_ofReal
  have hK : (∫⁻ x, k x) < ⊤ := (integrable_fractionalKernel hd hs hs₁ hp).lintegral_lt_top
  have hA : AEMeasurable a μ := (show Measurable (fun x : ℝ => ENNReal.ofReal (|x| ^ p)) by
    fun_prop).comp_aemeasurable hu.1.1.aemeasurable
  have hB : AEMeasurable B (μ.prod μ) :=
    (hk.comp (measurable_fst.sub measurable_snd)).aemeasurable.mul
      (hA.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ)))
  have hBfin : (∫⁻ z, B z ∂μ.prod μ) < ⊤ := by
    rw [lintegral_prod_symm _ hB]
    have hInner (y : Space d) : (∫⁻ x, B (x, y) ∂μ) ≤ (∫⁻ x, k x) * a y := by
      calc
        _ ≤ ∫⁻ x, B (x, y) := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = (∫⁻ x, k x) * a y := by
          dsimp only [B]
          have hm : Measurable (fun x : Space d => k (x - y)) :=
            hk.comp (show Measurable (fun x : Space d => x - y) by fun_prop)
          rw [lintegral_mul_const _ hm, lintegral_sub_right_eq_self]
    refine (lintegral_mono hInner).trans_lt ?_
    rw [lintegral_const_mul'' _ hA]
    exact ENNReal.mul_lt_top hK (lintegral_abs_rpow_lt_top hp hu.1)
  have hE := aemeasurable_energyDensity hu.1.1.aemeasurable s p
  change (∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p) * (energyDensity s p u z + B z) ∂μ.prod μ) < ⊤
  have hsum : AEMeasurable (fun z => energyDensity s p u z + B z) (μ.prod μ) := hE.add hB
  rw [lintegral_const_mul'' _ hsum, lintegral_add_left' hE,
    ← seminormPow_eq_lintegral_prod hu.1.1.aemeasurable]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hu.2, hBfin⟩)

private theorem cutoff_mul_memW {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)} {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    {u : Space d → ℝ} (hu : MemW Ω s p u) {χ : Space d → ℝ}
    (hχ : LipschitzWith 1 χ) (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) :
    MemW Ω s p (fun x => χ x * u x) := by
  have hm : AEStronglyMeasurable (fun x => χ x * u x) (volume.restrict (Ω : Set (Space d))) :=
    hχ.continuous.aestronglyMeasurable.mul hu.1.1
  refine ⟨hu.1.mono hm (Eventually.of_forall fun x => ?_), ?_⟩
  · rw [norm_mul, Real.norm_of_nonneg (hχ₀ x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x)
  · rw [seminormPow_eq_lintegral_prod hm.aemeasurable]
    exact (lintegral_mono (energyDensity_cutoff_le hp.le u hχ hχ₀ hχ₁)).trans_lt
      (cutoff_domination_finite hd hs hs₁ hp hu)

private theorem tendsto_cutoff_mul_error {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)} {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    {u : Space d → ℝ} (hu : MemW Ω s p u) {χ : ℕ → Space d → ℝ}
    (hχ : ∀ n, LipschitzWith 1 (χ n)) (hχ₀ : ∀ n x, 0 ≤ χ n x) (hχ₁ : ∀ n x, χ n x ≤ 1)
    (hχzero : ∀ x, ∀ᶠ n in atTop, χ n x = 0) :
    Tendsto (fun n => (∫⁻ x in (Ω : Set (Space d)), ENNReal.ofReal (|χ n x * u x| ^ p)) +
      seminormPow Ω s p (fun x => χ n x * u x)) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (Space d))
  let v (n : ℕ) (x : Space d) := χ n x * u x
  have hv (n : ℕ) : AEMeasurable (v n) μ :=
    (hχ n).continuous.measurable.aemeasurable.mul hu.1.1.aemeasurable
  have hvzero (x : Space d) : ∀ᶠ n in atTop, v n x = 0 :=
    (hχzero x).mono (fun n hn => by simp [v, hn])
  have hL1 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (|v n x| ^ p) ∂μ) atTop (𝓝 0) := by
    have hMeas : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (|v n x| ^ p)) μ :=
      fun n => (hv n).abs.pow_const p |>.ennreal_ofReal
    have hBound : ∀ n, ∀ x, ENNReal.ofReal (|v n x| ^ p) ≤ ENNReal.ofReal (|u x| ^ p) := by
      intro n x
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
      simp only [v, abs_mul, abs_of_nonneg (hχ₀ n x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ₁ n x)
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ) (f := fun _ => 0)
        (fun x => ENNReal.ofReal (|u x| ^ p)) hMeas (fun n => Eventually.of_forall (hBound n))
        (lintegral_abs_rpow_lt_top hp hu.1).ne (Eventually.of_forall fun x =>
          tendsto_const_nhds.congr' ((hvzero x).mono fun n hn => by simp [hn, Real.zero_rpow hp.ne'])))
  have hL2 : Tendsto (fun n => seminormPow Ω s p (v n)) atTop (𝓝 0) := by
    simp_rw [seminormPow_eq_lintegral_prod (hv _)]
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ.prod μ) (f := fun _ => 0) _
        (fun n => aemeasurable_energyDensity (hv n) s p)
        (fun n => Eventually.of_forall (energyDensity_cutoff_le hp.le u (hχ n) (hχ₀ n) (hχ₁ n)))
        (cutoff_domination_finite hd hs hs₁ hp hu).ne
        (Eventually.of_forall fun z =>
          tendsto_const_nhds.congr' (((hvzero z.1).and (hvzero z.2)).mono fun n hn => by
            simp [energyDensity, hn.1, hn.2, Real.zero_rpow hp.ne'])))
  simpa only [zero_add] using hL1.add hL2

private theorem lipschitzWith_const_sub_real {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (c : ℝ) :
    LipschitzWith L (fun x => c - f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm (f y)] using hf.dist_le_mul x y

/-- Multiplication by cutoffs on increasing balls gives ambient compact support. -/
private theorem exists_ambientCompact_approx {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)} {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    {u : Space d → ℝ} (hu : MemW Ω s p u) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Space d → ℝ, MemW Ω s p g ∧ HasCompactSupport g ∧
      (∀ x, |g x| ≤ |u x|) ∧
      (∫⁻ x in (Ω : Set (Space d)), ENNReal.ofReal (|u x - g x| ^ p)) +
        seminormPow Ω s p (fun x => u x - g x) < ε := by
  let χ (n : ℕ) (x : Space d) := min (max 0 ((n : ℝ) + 1 - ‖x‖)) 1
  have hχ (n : ℕ) : LipschitzWith 1 (χ n) :=
    ((lipschitzWith_const_sub_real lipschitzWith_one_norm ((n : ℝ) + 1)).const_max 0).min_const 1
  have hχ₀ (n : ℕ) (x : Space d) : 0 ≤ χ n x := le_min (le_max_left _ _) zero_le_one
  have hχ₁ (n : ℕ) (x : Space d) : χ n x ≤ 1 := min_le_right _ _
  let ψ (n : ℕ) (x : Space d) := 1 - χ n x
  have hψzero (x : Space d) : ∀ᶠ n in atTop, ψ n x = 0 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx : ‖x‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    dsimp only [ψ, χ]
    rw [min_eq_right (le_trans (by linarith : (1 : ℝ) ≤ n + 1 - ‖x‖) (le_max_right _ _)),
      sub_self]
  have ht := tendsto_cutoff_mul_error hd hs hs₁ hp hu
    (fun n => lipschitzWith_const_sub_real (hχ n) 1)
    (fun n x => sub_nonneg.mpr (hχ₁ n x))
    (fun n x => sub_le_self _ (hχ₀ n x)) hψzero
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨fun x => χ n x * u x, cutoff_mul_memW hd hs hs₁ hp hu (hχ n) (hχ₀ n) (hχ₁ n),
    ?_, ?_, ?_⟩
  · apply (isCompact_closedBall (0 : Space d) ((n : ℝ) + 1)).of_isClosed_subset isClosed_closure
    apply closure_minimal (Function.support_subset_iff'.mpr ?_) isClosed_closedBall
    intro x hx
    have hx' : (n : ℝ) + 1 < ‖x‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    have hzero : χ n x = 0 := by
      dsimp only [χ]
      rw [max_eq_left (sub_nonpos.mpr hx'.le), min_eq_left zero_le_one]
    simp [hzero]
  · intro x
    rw [abs_mul, abs_of_nonneg (hχ₀ n x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχ₁ n x)
  · simpa only [ψ, sub_mul, one_mul] using hn

private noncomputable def wspError {d : ℕ} (Ω : Opens (Space d)) (s p : ℝ)
    (u v : Space d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in (Ω : Set (Space d)), ENNReal.ofReal (|u x - v x| ^ p)) +
    seminormPow Ω s p (fun x => u x - v x)

private theorem abs_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp).trans
    (rpow_add_bound hp (abs_nonneg _) (abs_nonneg _))

private theorem wspError_triangle {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 ≤ p)
    {u v w : Space d → ℝ} (hu : MemW Ω s p u) (hv : MemW Ω s p v) (hw : MemW Ω s p w) :
    wspError Ω s p u w ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (wspError Ω s p u v + wspError Ω s p v w) := by
  let μ := volume.restrict (Ω : Set (Space d))
  let A (x : Space d) := u x - v x
  let B (x : Space d) := v x - w x
  let D (x : Space d) := u x - w x
  let c := ENNReal.ofReal ((2 : ℝ) ^ p)
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA : AEMeasurable A μ := hu.1.1.aemeasurable.sub hv.1.1.aemeasurable
  have hB : AEMeasurable B μ := hv.1.1.aemeasurable.sub hw.1.1.aemeasurable
  have hD : AEMeasurable D μ := hu.1.1.aemeasurable.sub hw.1.1.aemeasurable
  let mass (f : Space d → ℝ) := ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ
  have hm : mass D ≤ c * (mass A + mass B) := by
    have hMeas : AEMeasurable (fun x => ENNReal.ofReal (|A x| ^ p)) μ :=
      (hA.abs.pow_const p).ennreal_ofReal
    dsimp only [mass]
    rw [← lintegral_add_left' hMeas, ← lintegral_const_mul' _ _ hct]
    apply lintegral_mono
    intro x
    dsimp only
    have hx : D x = A x + B x := by dsimp [D, A, B]; ring
    rw [hx, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
    exact ENNReal.ofReal_le_ofReal (abs_add_rpow_le hp (A x) (B x))
  have he : seminormPow Ω s p D ≤ c * (seminormPow Ω s p A + seminormPow Ω s p B) := by
    rw [seminormPow_eq_lintegral_prod hA, seminormPow_eq_lintegral_prod hB,
      seminormPow_eq_lintegral_prod hD, ← lintegral_add_left' (aemeasurable_energyDensity hA s p),
      ← lintegral_const_mul' _ _ hct]
    apply lintegral_mono
    intro z
    let den := ‖z.1 - z.2‖ ^ ((d : ℝ) + s * p)
    let a := A z.1 - A z.2
    let b := B z.1 - B z.2
    have hz : D z.1 - D z.2 = a + b := by dsimp [D, a, b, A, B]; ring
    change ENNReal.ofReal (|D z.1 - D z.2| ^ p / den) ≤ c *
      (ENNReal.ofReal (|a| ^ p / den) + ENNReal.ofReal (|b| ^ p / den))
    rw [hz, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_rpow_le hp a b) (by positivity))
  change mass D + seminormPow Ω s p D ≤ c *
    ((mass A + seminormPow Ω s p A) + (mass B + seminormPow Ω s p B))
  exact (add_le_add hm he).trans_eq (by rw [← mul_add]; congr 1; ac_rfl)

private theorem wspError_trans_lt {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 ≤ p)
    {u v w : Space d → ℝ} (hu : MemW Ω s p u) (hv : MemW Ω s p v) (hw : MemW Ω s p w)
    {ε : ℝ≥0∞}
    (h₁ : wspError Ω s p u v < ε / (2 * ENNReal.ofReal ((2 : ℝ) ^ p)))
    (h₂ : wspError Ω s p v w < ε / (2 * ENNReal.ofReal ((2 : ℝ) ^ p))) :
    wspError Ω s p u w < ε := by
  let c := ENNReal.ofReal ((2 : ℝ) ^ p)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul₀ : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hc
  have hmult : 2 * c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hct
  refine (wspError_triangle hp hu hv hw).trans_lt ?_
  calc
    c * (wspError Ω s p u v + wspError Ω s p v w) <
      c * (ε / (2 * c) + ε / (2 * c)) :=
      (ENNReal.mul_lt_mul_iff_right hc hct).mpr (ENNReal.add_lt_add h₁ h₂)
    _ = ε := by
      rw [← two_mul, ← mul_assoc, mul_comm c 2, ENNReal.mul_div_cancel hmul₀ hmult]

private theorem testFunctionsDense_of_bounded_ambientCompact {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Space d)} {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    (h : ∀ u : Space d → ℝ, MemW Ω s p u → HasCompactSupport u →
      (∃ C : ℝ, ∀ x, |u x| ≤ C) →
      ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ φ : TestFunction Ω ℝ ⊤, MemW Ω s p φ ∧ wspError Ω s p u φ < ε) :
    TestFunctionsDense Ω s p := by
  intro u hu ε hε
  let c := 2 * ENNReal.ofReal ((2 : ℝ) ^ p)
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  let δ := ε / c
  have hδ : 0 < δ := ENNReal.div_pos_iff.mpr ⟨hε.ne', hct⟩
  let δ' := δ / c
  have hδ' : 0 < δ' := ENNReal.div_pos_iff.mpr ⟨hδ.ne', hct⟩
  obtain ⟨g, hg, hgb, hgu⟩ := exists_bounded_approx hp hu hδ
  obtain ⟨v, hv, hvc, hvg, hgv⟩ := exists_ambientCompact_approx hd hs hs₁ hp hg hδ'
  have hvb : ∃ C : ℝ, ∀ x, |v x| ≤ C := by
    obtain ⟨C, hC⟩ := hgb
    exact ⟨C, fun x => (hvg x).trans (hC x)⟩
  obtain ⟨φ, hφ, hvφ⟩ := h v hv hvc hvb δ' hδ'
  have hgφ : wspError Ω s p g φ < δ := wspError_trans_lt hp.le hg hv hφ hgv hvφ
  exact ⟨φ, hφ, wspError_trans_lt hp.le hu hg hφ hgu hgφ⟩

/-- The radial kernel for a cutoff of slope (1/r) scales by (r^{-sp}). -/
private theorem lintegral_fractionalKernel_scale {d : ℕ} (s p : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Space d, ENNReal.ofReal
      ((min (‖z‖ / r) 1) ^ p / ‖z‖ ^ ((d : ℝ) + s * p))) =
      ENNReal.ofReal (r ^ (-(s * p))) *
        ∫⁻ z : Space d, ENNReal.ofReal (fractionalKernel s p z) := by
  let q := (d : ℝ) + s * p
  let K (z : Space d) := ENNReal.ofReal (fractionalKernel s p z)
  have hK : Measurable K := (measurable_fractionalKernel s p).ennreal_ofReal
  let F (z : Space d) := ENNReal.ofReal ((min (‖z‖ / r) 1) ^ p / ‖z‖ ^ q)
  have hsc (z : Space d) : F z = ENNReal.ofReal (r ^ (-q)) * K (r⁻¹ • z) := by
    dsimp only [F, K, fractionalKernel]
    change ENNReal.ofReal ((min (‖z‖ / r) 1) ^ p / ‖z‖ ^ q) =
      ENNReal.ofReal (r ^ (-q)) *
        ENNReal.ofReal ((min ‖r⁻¹ • z‖ 1) ^ p / ‖r⁻¹ • z‖ ^ q)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div,
      Real.div_rpow (norm_nonneg _) hr.le, div_div_eq_mul_div, Real.rpow_neg hr.le, ← mul_div_assoc]
    rw [mul_left_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr q).ne', mul_one]
  have hm : Measurable (fun z : Space d => r⁻¹ • z) := measurable_const_smul _
  change (∫⁻ z, F z) = ENNReal.ofReal (r ^ (-(s * p))) * ∫⁻ z, K z
  calc
    (∫⁻ z, F z) = ENNReal.ofReal (r ^ (-q)) * (∫⁻ z, K (r⁻¹ • z)) := by
      simp_rw [hsc]
      exact lintegral_const_mul _ (hK.comp hm)
    _ = ENNReal.ofReal (r ^ (-q)) * (ENNReal.ofReal (r ^ d) * ∫⁻ z, K z) := by
      rw [← lintegral_map hK hm, Measure.map_addHaar_smul (volume : Measure (Space d)) (inv_ne_zero hr.ne'),
        lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]
      simp [inv_pow, abs_of_nonneg hr.le]
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_natCast,
        ← Real.rpow_add hr]
      simp only [q, neg_add_rev, neg_add_cancel_right]


private noncomputable def graphHeight {d : ℕ} (a v : Space d) (g : Space d → ℝ) (x : Space d) : ℝ :=
  ⟪x - a, v⟫ - g (x - a - ⟪x - a, v⟫ • v)

private theorem graphHeight_sub_smul {d : ℕ} {a v : Space d} (hv : ‖v‖ = 1)
    (g : Space d → ℝ) (x : Space d) (t : ℝ) :
    graphHeight a v g (x - t • v) = graphHeight a v g x - t := by
  have hx : x - t • v - a = (x - a) - t • v := by abel
  have hIn : ⟪x - t • v - a, v⟫ = ⟪x - a, v⟫ - t := by
    rw [hx, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring
  have hProj :
      x - t • v - a - ⟪x - t • v - a, v⟫ • v = x - a - ⟪x - a, v⟫ • v := by
    rw [hIn, hx, sub_smul]
    abel
  unfold graphHeight
  rw [hProj, hIn]
  ring

/-- Translate a strip vertically into disjoint strips of the same volume. -/
private theorem volume_graphStrip_le {d : ℕ} {a v : Space d} (hv : ‖v‖ = 1)
    {g : Space d → ℝ} (hg : Continuous g) (R : ℝ) {A : ℝ} (hA : 0 < A) {n : ℕ} (hn : 0 < n) :
    volume (ball a R ∩ (graphHeight a v g) ⁻¹' Ioo 0 (A / n)) ≤
      volume (ball a (R + A)) / n := by
  classical
  let H := graphHeight a v g
  let δ := A / (n : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := div_pos hA hnR
  have hδn : δ * n = A := div_mul_cancel₀ _ hnR.ne'
  let S := ball a R ∩ H ⁻¹' Ioo 0 δ
  have hH : Continuous H := by unfold H graphHeight; fun_prop
  have hS : MeasurableSet S := measurableSet_ball.inter (hH.measurable measurableSet_Ioo)
  let T (i : Fin n) := (fun x : Space d => x - ((i : ℕ) * δ) • v) ⁻¹' S
  have hT (i : Fin n) : MeasurableSet (T i) :=
    (show Measurable (fun x : Space d => x - ((i : ℕ) * δ) • v) by fun_prop) hS
  have hvol (i : Fin n) : volume (T i) = volume S := by
    unfold T
    simp only [sub_eq_add_neg, measure_preimage_add_right]
  have hheight (i : Fin n) {x : Space d} (hx : x ∈ T i) :
      ((i : ℕ) : ℝ) * δ < H x ∧ H x < (((i : ℕ) : ℝ) + 1) * δ := by
    have hmem : H (x - ((i : ℕ) * δ) • v) ∈ Ioo 0 δ := hx.2
    change graphHeight a v g (x - ((i : ℕ) * δ) • v) ∈ Ioo 0 δ at hmem
    rw [graphHeight_sub_smul hv g x (((i : ℕ) : ℝ) * δ)] at hmem
    change H x - ((i : ℕ) : ℝ) * δ ∈ Ioo 0 δ at hmem
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hdis : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    rcases lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with hij' | hji'
    · have hijR : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt hij'
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hijR hδ.le))
        ((hheight j hj).1.trans (hheight i hi).2)
    · have hjiR : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt hji'
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hjiR hδ.le))
        ((hheight i hi).1.trans (hheight j hj).2)
  have hsub (i : Fin n) : T i ⊆ ball a (R + A) := by
    intro x hx
    let s := ((i : ℕ) * δ) • v
    have hxs : ‖x - s - a‖ < R := by
      have : x - s ∈ ball a R := hx.1
      simpa only [mem_ball, dist_eq_norm] using this
    have hs : ‖s‖ < A := by
      have hi : ((i : ℕ) : ℝ) < n := by exact_mod_cast i.isLt
      have hi₀ : 0 ≤ ((i : ℕ) : ℝ) := by positivity
      dsimp only [s]
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (mul_nonneg hi₀ hδ.le)]
      nlinarith [mul_lt_mul_of_pos_right hi hδ, hδn]
    rw [mem_ball, dist_eq_norm, show x - a = (x - s - a) + s by abel]
    exact (norm_add_le _ _).trans_lt (add_lt_add hxs hs)
  have hsum : (n : ℝ≥0∞) * volume S ≤ volume (ball a (R + A)) := by
    calc
      _ = ∑' i, volume (T i) := by simp [hvol, tsum_fintype, nsmul_eq_mul]
      _ = volume (⋃ i, T i) := (measure_iUnion hdis hT).symm
      _ ≤ _ := measure_mono (iUnion_subset hsub)
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  exact (ENNReal.le_div_iff_mul_le (Or.inl hn₀) (Or.inl hnt)).mpr (by simpa only [mul_comm] using hsum)

private theorem graphHeight_continuous {d : ℕ} {a v : Space d} {g : Space d → ℝ}
    (hg : Continuous g) : Continuous (graphHeight a v g) := by
  unfold graphHeight
  fun_prop

private theorem graphHeight_abs_sub_le {d : ℕ} {a v : Space d} (hv : ‖v‖ = 1)
    {g : Space d → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (x y : Space d) :
    |graphHeight a v g x - graphHeight a v g y| ≤ (1 + 2 * (L : ℝ)) * ‖x - y‖ := by
  let t (z : Space d) := ⟪z - a, v⟫
  let P (z : Space d) := z - a - t z • v
  have ht : |t x - t y| ≤ ‖x - y‖ := by
    dsimp only [t]
    rw [← inner_sub_left, show x - a - (y - a) = x - y by abel]
    simpa only [hv, mul_one] using abs_real_inner_le_norm (x - y) v
  have hP : ‖P x - P y‖ ≤ 2 * ‖x - y‖ := calc
    _ = ‖x - y - (t x - t y) • v‖ := by
      dsimp only [P]
      rw [sub_smul]
      congr 1
      abel
    _ ≤ ‖x - y‖ + ‖(t x - t y) • v‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x - y‖ := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
      linarith
  have hgP : |g (P x) - g (P y)| ≤ (L : ℝ) * ‖P x - P y‖ := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hg.dist_le_mul (P x) (P y)
  change |(t x - g (P x)) - (t y - g (P y))| ≤ _
  rw [show (t x - g (P x)) - (t y - g (P y)) = (t x - t y) - (g (P x) - g (P y)) by ring]
  calc
    _ ≤ |t x - t y| + |g (P x) - g (P y)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (t x - t y) 0 (g (P x) - g (P y))
    _ ≤ ‖x - y‖ + (L : ℝ) * (2 * ‖x - y‖) := add_le_add ht
      (hgP.trans (mul_le_mul_of_nonneg_left hP L.coe_nonneg))
    _ = _ := by ring

private theorem graphHeight_eq_zero_of_mem_frontier {d : ℕ} {Ω : Opens (Space d)}
    {a v : Space d} {g : Space d → ℝ} (hg : Continuous g) {r : ℝ}
    (hchart : ∀ x ∈ ball a r, x ∈ Ω ↔ 0 < graphHeight a v g x)
    {x : Space d} (hx : x ∈ frontier (Ω : Set (Space d))) (hxb : x ∈ ball a r) :
    graphHeight a v g x = 0 := by
  rw [frontier, Ω.isOpen.interior_eq] at hx
  refine le_antisymm (le_of_not_gt fun h => hx.2 ((hchart x hxb).mpr h)) ?_
  have hcl : x ∈ closure ((Ω : Set (Space d)) ∩ ball a r) := by
    apply mem_closure_iff_frequently.mpr
    exact (mem_closure_iff_frequently.mp hx.1).and_eventually (isOpen_ball.mem_nhds hxb)
  refine closure_minimal (t := {x | 0 ≤ graphHeight a v g x})
    (fun y hy => ((hchart y hy.2).mp hy.1).le)
    (isClosed_le continuous_const (graphHeight_continuous hg)) hcl

/-- On each bounded region the inner boundary layer of thickness 2 / n has volume O(1 / n). -/
private theorem bounded_boundary_layer_volume {d : ℕ} {Ω : Opens (Space d)}
    (hΩ : HasLipschitzBoundary Ω) (hΩproper : (Ω : Set (Space d)) ≠ univ) (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      volume (ball (0 : Space d) R ∩ ((Ω : Set (Space d)) ∩
        {x | infDist x (Ω : Set (Space d))ᶜ < 2 / (n : ℝ)})) ≤ C / n := by
  classical
  let K := closedBall (0 : Space d) (R + 1) ∩ frontier (Ω : Set (Space d))
  have hK : IsCompact K := (isCompact_closedBall (0 : Space d) (R + 1)).inter_right isClosed_frontier
  have hChart (i : K) := hΩ i.1 i.2.2
  choose v r L g hv hr hL hg₀ hchart using hChart
  let U (i : K) := ball (i : Space d) (r i / 2)
  have hKcov : K ⊆ ⋃ i, U i := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr ⟨x, hx⟩))⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hKcov
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ t, (2 : ℝ) / n < r i / 2 :=
    (eventually_all_finset t).mpr fun i _ => hlim.eventually (gt_mem_nhds (half_pos (hr i)))
  let A (i : K) := (1 + 2 * (L i : ℝ)) * 2
  have hA (i : K) : 0 < A i := by dsimp [A]; positivity
  let F (i : K) (n : ℕ) := ball (i : Space d) (r i) ∩
    (graphHeight i.1 (v i) (g i)) ⁻¹' Ioo 0 (A i / (n : ℝ))
  let C (i : K) := volume (ball (i : Space d) (r i + A i))
  refine ⟨∑ i ∈ t, C i, ENNReal.sum_lt_top.mpr (fun i _ => measure_ball_lt_top), ?_⟩
  filter_upwards [hsmall, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with n hnsmall hn₁ hn
  have hsub : ball (0 : Space d) R ∩ ((Ω : Set (Space d)) ∩
    {x | infDist x (Ω : Set (Space d))ᶜ < 2 / (n : ℝ)}) ⊆ ⋃ i ∈ t, F i n := by
    intro x hx
    obtain ⟨y, hyv, hyx⟩ := exists_mem_frontier_infDist_compl_eq_dist hx.2.1 hΩproper
    have hdist : dist x y < 2 / (n : ℝ) := by
      rw [← hyx]
      exact hx.2.2
    have hyK : y ∈ K := by
      refine ⟨?_, hyv⟩
      apply mem_closedBall.mpr
      have hxr : dist x 0 < R := hx.1
      exact (dist_triangle y x 0).trans (by rw [dist_comm y x]; linarith)
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hyK)
    have hxi : x ∈ ball (i : Space d) (r i) := by
      have hyi' : dist y i.1 < r i / 2 := hyi
      exact mem_ball.mpr ((dist_triangle x y i.1).trans_lt (by linarith [hnsmall i hi]))
    have hchart' (z : Space d) (hz : z ∈ ball (i : Space d) (r i)) :
        z ∈ Ω ↔ 0 < graphHeight i.1 (v i) (g i) z := by
      simpa only [graphHeight, sub_pos] using hchart i z hz
    have hy₀ : graphHeight i.1 (v i) (g i) y = 0 := graphHeight_eq_zero_of_mem_frontier
      (hL i).continuous hchart' hyv (ball_subset_ball (by linarith [hr i]) hyi)
    apply mem_iUnion₂.mpr
    refine ⟨i, hi, hxi, (hchart' x hxi).mp hx.2.1, ?_⟩
    have hG := graphHeight_abs_sub_le (a := i.1) (hv i) (hL i) x y
    rw [hy₀, sub_zero, abs_of_nonneg ((hchart' x hxi).mp hx.2.1).le, ← dist_eq_norm] at hG
    refine hG.trans_lt ?_
    dsimp only [A]
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hdist (by positivity)
  calc
    _ ≤ volume (⋃ i ∈ t, F i n) := measure_mono hsub
    _ ≤ ∑ i ∈ t, volume (F i n) := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ t, C i / n := Finset.sum_le_sum (fun i _ =>
      volume_graphStrip_le (hv i) (hL i).continuous (r i) (hA i) hn)
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

/-- A cutoff bounded by one pays at most the radial kernel times twice the volume of its support. -/
private theorem seminormPow_cutoff_le {d : ℕ} {Ω : Opens (Space d)} {s p r : ℝ}
    (hp : 0 < p) (hr : 0 < r) {χ : Space d → ℝ}
    (hχ : LipschitzWith (Real.toNNReal (1 / r)) χ)
    (hχ₀ : ∀ x, 0 ≤ χ x) (hχ₁ : ∀ x, χ x ≤ 1) :
    seminormPow Ω s p χ ≤
      2 * (volume.restrict (Ω : Set (Space d))) (Function.support χ) *
        ENNReal.ofReal (r ^ (-(s * p))) *
        ∫⁻ z : Space d, ENNReal.ofReal (fractionalKernel s p z) := by
  classical
  let μ := volume.restrict (Ω : Set (Space d))
  let S := Function.support χ
  let K (z : Space d) := ENNReal.ofReal ((min (‖z‖ / r) 1) ^ p / ‖z‖ ^ ((d : ℝ) + s * p))
  have hK : Measurable K := by unfold K; fun_prop
  have hS : MeasurableSet S := (isOpen_ne_fun hχ.continuous continuous_const).measurableSet
  have hDiff (x y : Space d) : |χ x - χ y| ≤ min (‖x - y‖ / r) 1 := by
    apply le_min
    · have hco : (Real.toNNReal (1 / r) : ℝ) = 1 / r := Real.coe_toNNReal _ (by positivity)
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, hco,
        one_div_mul_eq_div] using (hχ.dist_le_mul x y)
    · rw [abs_le]
      constructor <;> linarith [hχ₀ x, hχ₀ y, hχ₁ x, hχ₁ y]
  have hMajor (x y : Space d) : energyDensity s p χ (x, y) ≤ K (x - y) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hDiff x y) hp.le) (by positivity))
  let I : Space d → ℝ≥0∞ := S.indicator (fun _ => 1)
  let B (x y : Space d) := I x * K (x - y)
  have hI : Measurable I := measurable_const.indicator hS
  have hBmeas : Measurable (Function.uncurry B) :=
    (hI.comp measurable_fst).mul (hK.comp (measurable_fst.sub measurable_snd))
  have hEn (x y : Space d) : energyDensity s p χ (x, y) ≤ B x y + B y x := by
    by_cases hx : x ∈ S
    · exact (hMajor x y).trans (by simpa only [B, I, indicator_of_mem hx, one_mul] using
        (le_self_add : B x y ≤ B x y + B y x))
    · by_cases hy : y ∈ S
      · have hsym : energyDensity s p χ (x, y) = energyDensity s p χ (y, x) := by
          simp only [energyDensity, abs_sub_comm (χ x), norm_sub_rev x y]
        rw [hsym]
        exact (hMajor y x).trans (by simpa only [B, I, indicator_of_mem hy, one_mul] using
          (le_add_self : B y x ≤ B x y + B y x))
      · have hx' : χ x = 0 := by simpa [S, Function.mem_support] using hx
        have hy' : χ y = 0 := by simpa [S, Function.mem_support] using hy
        simp [energyDensity, hx', hy', Real.zero_rpow hp.ne']
  have hBx (x : Space d) : (∫⁻ y, B x y ∂μ) ≤ I x * ∫⁻ y, K y := by
    calc
      _ ≤ ∫⁻ y, B x y := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        dsimp only [B]
        have hm : Measurable (fun y => K (x - y)) :=
          hK.comp (show Measurable (fun y : Space d => x - y) by fun_prop)
        rw [lintegral_const_mul _ hm, lintegral_sub_left_eq_self]
  have hBtotal : (∫⁻ x, ∫⁻ y, B x y ∂μ ∂μ) ≤ μ S * (∫⁻ y, K y) := by
    refine (lintegral_mono hBx).trans_eq ?_
    rw [lintegral_mul_const'' _ hI.aemeasurable,
      show I = S.indicator (fun _ => 1) from rfl, lintegral_indicator hS, setLIntegral_const, one_mul]
  have hE : seminormPow Ω s p χ ≤ (∫⁻ x, ∫⁻ y, B x y + B y x ∂μ ∂μ) :=
    lintegral_mono fun x => lintegral_mono (hEn x)
  have hsplit (x : Space d) : (∫⁻ y, B x y + B y x ∂μ) =
      (∫⁻ y, B x y ∂μ) + (∫⁻ y, B y x ∂μ) :=
    lintegral_add_left (hBmeas.comp (measurable_const.prodMk measurable_id)) _
  simp_rw [hsplit] at hE
  rw [lintegral_add_left hBmeas.lintegral_prod_right, ← lintegral_lintegral_swap hBmeas.aemeasurable] at hE
  refine (hE.trans (add_le_add hBtotal hBtotal)).trans_eq ?_
  change μ S * (∫⁻ y, K y) + μ S * (∫⁻ y, K y) =
    2 * μ S * ENNReal.ofReal (r ^ (-(s * p))) *
      ∫⁻ y : Space d, ENNReal.ofReal (fractionalKernel s p y)
  rw [show (∫⁻ y, K y) = ENNReal.ofReal (r ^ (-(s * p))) *
    ∫⁻ y : Space d, ENNReal.ofReal (fractionalKernel s p y) from lintegral_fractionalKernel_scale s p hr,
    ← two_mul]
  ac_rfl

private theorem energyDensity_mul_le {d : ℕ} {s p : ℝ} (hp : 0 ≤ p)
    (χ u : Space d → ℝ) (z : Space d × Space d) :
    energyDensity s p (fun x => χ x * u x) z ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (ENNReal.ofReal (|χ z.1| ^ p) * energyDensity s p u z +
        ENNReal.ofReal (|u z.2| ^ p) * energyDensity s p χ z) := by
  let x := z.1
  let y := z.2
  let D := ‖x - y‖ ^ ((d : ℝ) + s * p)
  have heq : χ x * u x - χ y * u y = χ x * (u x - u y) + u y * (χ x - χ y) := by ring
  change ENNReal.ofReal (|χ x * u x - χ y * u y| ^ p / D) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
    (ENNReal.ofReal (|χ x| ^ p) * ENNReal.ofReal (|u x - u y| ^ p / D) +
      ENNReal.ofReal (|u y| ^ p) * ENNReal.ofReal (|χ x - χ y| ^ p / D))
  rw [heq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ |χ x| ^ p),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ |u y| ^ p),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_div_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using
    abs_add_rpow_le hp (χ x * (u x - u y)) (u y * (χ x - χ y))

private def unitClip (t : ℝ) : ℝ := min (max 0 t) 1

private theorem unitClip_nonneg (t : ℝ) : 0 ≤ unitClip t :=
  le_min (le_max_left _ _) zero_le_one

private theorem unitClip_le_one (t : ℝ) : unitClip t ≤ 1 := min_le_right _ _

private theorem unitClip_eq_zero {t : ℝ} (h : t ≤ 0) : unitClip t = 0 := by
  rw [unitClip, max_eq_left h, min_eq_left zero_le_one]

private theorem unitClip_eq_one {t : ℝ} (h : 1 ≤ t) : unitClip t = 1 :=
  min_eq_right (h.trans (le_max_right _ _))

private theorem lipschitzWith_unitClip : LipschitzWith 1 unitClip := by
  change LipschitzWith 1 (fun x : ℝ => min (max 0 x) 1)
  exact (LipschitzWith.id.const_max (0 : ℝ)).min_const 1

private noncomputable def boundaryResidue {d : ℕ} (Ω : Opens (Space d)) (n : ℕ) (x : Space d) : ℝ :=
  unitClip (2 - (n : ℝ) * infDist x (Ω : Set (Space d))ᶜ)

private noncomputable def localizedBoundaryCutoff {d : ℕ} (Ω : Opens (Space d)) (R : ℝ)
    (n : ℕ) (x : Space d) : ℝ :=
  unitClip (R + 1 - ‖x‖) * boundaryResidue Ω n x

private theorem lipschitzWith_boundaryResidue {d : ℕ} (Ω : Opens (Space d)) (n : ℕ) :
    LipschitzWith n (boundaryResidue Ω n) := by
  have hd : LipschitzWith n (fun x : Space d => (n : ℝ) * infDist x (Ω : Set (Space d))ᶜ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (lipschitz_infDist_pt ((Ω : Set (Space d))ᶜ)).dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  change LipschitzWith n (unitClip ∘ fun x => 2 - (n : ℝ) * infDist x (Ω : Set (Space d))ᶜ)
  simpa only [one_mul] using lipschitzWith_unitClip.comp (lipschitzWith_const_sub_real hd 2)

private theorem localizedBoundaryCutoff_nonneg {d : ℕ} (Ω : Opens (Space d)) (R : ℝ)
    (n : ℕ) (x : Space d) : 0 ≤ localizedBoundaryCutoff Ω R n x :=
  mul_nonneg (unitClip_nonneg _) (unitClip_nonneg _)

private theorem localizedBoundaryCutoff_le_one {d : ℕ} (Ω : Opens (Space d)) (R : ℝ)
    (n : ℕ) (x : Space d) : localizedBoundaryCutoff Ω R n x ≤ 1 :=
  mul_le_one₀ (unitClip_le_one _) (unitClip_nonneg _) (unitClip_le_one _)

private theorem lipschitzWith_localizedBoundaryCutoff {d : ℕ} (Ω : Opens (Space d)) (R : ℝ)
    (n : ℕ) (hn : 0 < n) : LipschitzWith (Real.toNNReal (1 / (1 / (2 * (n : ℝ)))))
      (localizedBoundaryCutoff Ω R n) := by
  let f (x : Space d) := unitClip (R + 1 - ‖x‖)
  let g := boundaryResidue Ω n
  have hf : LipschitzWith 1 f := by
    change LipschitzWith 1 (unitClip ∘ fun x : Space d => R + 1 - ‖x‖)
    simpa only [one_mul] using lipschitzWith_unitClip.comp
      (lipschitzWith_const_sub_real (lipschitzWith_one_norm (E := Space d)) (R + 1))
  have hg : LipschitzWith n g := lipschitzWith_boundaryResidue Ω n
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x * g x) (f y * g y) ≤ _
  have hf' : |f x - f y| ≤ dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hf.dist_le_mul x y
  have hg' : |g x - g y| ≤ (n : ℝ) * dist x y := by
    simpa only [Real.dist_eq, NNReal.coe_natCast] using hg.dist_le_mul x y
  have h0 (z : Space d) : 0 ≤ f z := unitClip_nonneg _
  have h1 (z : Space d) : 0 ≤ g z := unitClip_nonneg _
  have h2 (z : Space d) : f z ≤ 1 := unitClip_le_one _
  have h3 (z : Space d) : g z ≤ 1 := unitClip_le_one _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.dist_eq, show f x * g x - f y * g y =
    (f x - f y) * g x + f y * (g x - g y) by ring]
  calc
    _ ≤ |(f x - f y) * g x| + |f y * (g x - g y)| := abs_add_le ..
    _ ≤ dist x y + (n : ℝ) * dist x y := by
      simp only [abs_mul, abs_of_nonneg (h1 x), abs_of_nonneg (h0 y)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (h3 x)).trans hf')
        ((mul_le_of_le_one_left (abs_nonneg _) (h2 y)).trans hg')
    _ ≤ (2 * (n : ℝ)) * dist x y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (dist_nonneg (x := x) (y := y))]
    _ = _ := by simp [one_div, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 * n)]

private theorem localizedBoundaryCutoff_support {d : ℕ} (Ω : Opens (Space d)) (R : ℝ)
    {n : ℕ} (hn : 0 < n) :
    Function.support (localizedBoundaryCutoff Ω R n) ∩ (Ω : Set (Space d)) ⊆
      ball (0 : Space d) (R + 1) ∩ ((Ω : Set (Space d)) ∩
        {x | infDist x (Ω : Set (Space d))ᶜ < 2 / (n : ℝ)}) := by
  intro x hx
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnz : unitClip (R + 1 - ‖x‖) * boundaryResidue Ω n x ≠ 0 := hx.1
  rw [mul_ne_zero_iff] at hnz
  refine ⟨?_, hx.2, ?_⟩
  · rw [mem_ball, dist_zero_right]
    by_contra! h
    exact hnz.1 (unitClip_eq_zero (sub_nonpos.mpr h))
  · apply (lt_div_iff₀ hn').mpr
    rw [mul_comm]
    by_contra! h
    exact hnz.2 (unitClip_eq_zero (sub_nonpos.mpr h))

private theorem eventually_localizedBoundaryCutoff_energy_le {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    (hΩ : HasLipschitzBoundary Ω) (hΩproper : (Ω : Set (Space d)) ≠ univ) {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p) (R : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
      seminormPow Ω s p (localizedBoundaryCutoff Ω R n) ≤
        C * ENNReal.ofReal ((n : ℝ) ^ (s * p - 1)) := by
  obtain ⟨C, hC, hvol⟩ := bounded_boundary_layer_volume hΩ hΩproper (R + 1)
  let K := ∫⁻ z : Space d, ENNReal.ofReal (fractionalKernel s p z)
  have hK : K < ⊤ := (integrable_fractionalKernel hd hs hs₁ hp).lintegral_lt_top
  refine ⟨2 * C * ENNReal.ofReal ((2 : ℝ) ^ (s * p)) * K,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hC) ENNReal.ofReal_lt_top) hK, ?_⟩
  filter_upwards [hvol, eventually_ge_atTop (1 : ℕ)] with n hVol hn
  let χ := localizedBoundaryCutoff Ω R n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hχ := lipschitzWith_localizedBoundaryCutoff Ω R n hn
  have hSm : MeasurableSet (Function.support χ) :=
    (isOpen_ne_fun hχ.continuous continuous_const).measurableSet
  have hSupport : (volume.restrict (Ω : Set (Space d))) (Function.support χ) ≤ C / n := by
    rw [Measure.restrict_apply hSm]
    exact (measure_mono (localizedBoundaryCutoff_support Ω R hn)).trans hVol
  have hsc : (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 / (2 * (n : ℝ))) ^ (-(s * p))) =
      ENNReal.ofReal ((2 : ℝ) ^ (s * p)) * ENNReal.ofReal ((n : ℝ) ^ (s * p - 1)) := by
    rw [show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) by simp, ← ENNReal.ofReal_inv_of_pos hn',
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hn'.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow (by norm_num) hn'.le, mul_left_comm, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn']
    congr 2
    ring
  calc
    seminormPow Ω s p χ ≤ 2 * (C / n) *
        ENNReal.ofReal ((1 / (2 * (n : ℝ))) ^ (-(s * p))) * K := by
      refine (seminormPow_cutoff_le hp (r := 1 / (2 * (n : ℝ))) (by positivity) hχ
        (localizedBoundaryCutoff_nonneg Ω R n) (localizedBoundaryCutoff_le_one Ω R n)).trans ?_
      gcongr
    _ = _ := by
      rw [div_eq_mul_inv C (n : ℝ≥0∞)]
      calc
        2 * (C * (n : ℝ≥0∞)⁻¹) * ENNReal.ofReal ((1 / (2 * (n : ℝ))) ^ (-(s * p))) * K =
            2 * C * ((n : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((1 / (2 * (n : ℝ))) ^ (-(s * p)))) * K := by
          ac_rfl
        _ = _ := by rw [hsc]; ac_rfl

private theorem tendsto_localizedBoundaryCutoff_energy {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    (hΩ : HasLipschitzBoundary Ω) (hΩproper : (Ω : Set (Space d)) ≠ univ) {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p) (hsp : s * p < 1) (R : ℝ) :
    Tendsto (fun n => seminormPow Ω s p (localizedBoundaryCutoff Ω R n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hCE⟩ := eventually_localizedBoundaryCutoff_energy_le hd hΩ hΩproper hs hs₁ hp R
  have heq : -(1 - s * p) = s * p - 1 := by ring
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (s * p - 1)) atTop (𝓝 0) := by
    rw [← heq]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hsp)).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (s * p - 1))) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => (n : ℝ) ^ (s * p - 1)) atTop (𝓝 0)
    have h' := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hr
    rw [ENNReal.ofReal_zero] at h'
    exact h'
  have hCE' : Tendsto (fun n : ℕ => C * ENNReal.ofReal ((n : ℝ) ^ (s * p - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul he (Or.inr hC.ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCE'
    (Eventually.of_forall fun _ => zero_le) hCE

private theorem eventually_localizedBoundaryCutoff_eq_zero {d : ℕ} {Ω : Opens (Space d)}
    (hΩproper : (Ω : Set (Space d)) ≠ univ) (R : ℝ) {x : Space d} (hx : x ∈ Ω) :
    ∀ᶠ n : ℕ in atTop, localizedBoundaryCutoff Ω R n x = 0 := by
  have hx' : 0 < infDist x (Ω : Set (Space d))ᶜ :=
    (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos
      (nonempty_compl.mpr hΩproper)).mp (by simpa using hx)
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  filter_upwards [ht.eventually (gt_mem_nhds hx'), eventually_ge_atTop (1 : ℕ)] with n hn hn'
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn'
  have h := (div_lt_iff₀ hnp).mp hn
  have hz : boundaryResidue Ω n x = 0 := unitClip_eq_zero (by linarith)
  simp [localizedBoundaryCutoff, hz]

private theorem hasCompactSupport_cut_inside {d : ℕ} {Ω : Opens (Space d)}
    {u : Space d → ℝ} (huc : HasCompactSupport u) {R : ℝ}
    (hR : ∀ x ∈ tsupport u, ‖x‖ ≤ R) {n : ℕ} (hn : 0 < n) :
    HasCompactSupport (fun x => (1 - localizedBoundaryCutoff Ω R n x) * u x) ∧
      tsupport (fun x => (1 - localizedBoundaryCutoff Ω R n x) * u x) ⊆ (Ω : Set (Space d)) := by
  let g (x : Space d) := (1 - localizedBoundaryCutoff Ω R n x) * u x
  let S : Set (Space d) := tsupport u ∩ {x | 1 / (n : ℝ) ≤ infDist x (Ω : Set (Space d))ᶜ}
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hClosed : IsClosed S := isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt _))
  have hS : tsupport g ⊆ S := by
    apply closure_minimal (Function.support_subset_iff'.mpr ?_) hClosed
    intro x hx
    by_cases hxu : x ∈ tsupport u
    · have hd : infDist x (Ω : Set (Space d))ᶜ < 1 / (n : ℝ) :=
        lt_of_not_ge (fun h => hx ⟨hxu, h⟩)
      have hnd := (lt_div_iff₀ hnp).mp hd
      have hb : boundaryResidue Ω n x = 1 := unitClip_eq_one (by linarith)
      have hw : unitClip (R + 1 - ‖x‖) = 1 := unitClip_eq_one (by linarith [hR x hxu])
      simp [g, localizedBoundaryCutoff, hb, hw]
    · simp [g, image_eq_zero_of_notMem_tsupport hxu]
  refine ⟨huc.of_isClosed_subset isClosed_closure (hS.trans inter_subset_left), hS.trans ?_⟩
  intro x hx
  by_contra h
  have hz := infDist_zero_of_mem (show x ∈ (Ω : Set (Space d))ᶜ from h)
  have hle : 1 / (n : ℝ) ≤ infDist x (Ω : Set (Space d))ᶜ := hx.2
  rw [hz] at hle
  exact (not_le_of_gt (one_div_pos.mpr hnp)) hle

private noncomputable def weightedEnergy {d : ℕ} (Ω : Opens (Space d)) (s p : ℝ)
    (χ u : Space d → ℝ) : ℝ≥0∞ :=
  let μ := volume.restrict (Ω : Set (Space d))
  ∫⁻ z, ENNReal.ofReal (|χ z.1| ^ p) * energyDensity s p u z ∂μ.prod μ

private theorem ofReal_abs_rpow_le_one {p r : ℝ} (hp : 0 ≤ p) (hr : |r| ≤ 1) :
    ENNReal.ofReal (|r| ^ p) ≤ 1 := by
  rw [← ENNReal.ofReal_one, ← Real.one_rpow p]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hr hp)

private theorem weightedEnergy_le {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 ≤ p)
    {χ u : Space d → ℝ} (hu : MemW Ω s p u) (hχ : ∀ x, |χ x| ≤ 1) :
    weightedEnergy Ω s p χ u ≤ seminormPow Ω s p u := by
  rw [seminormPow_eq_lintegral_prod hu.1.1.aemeasurable]
  exact lintegral_mono fun z => mul_le_of_le_one_left' (ofReal_abs_rpow_le_one hp (hχ z.1))

private theorem seminormPow_mul_bound {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 ≤ p)
    {χ u : Space d → ℝ} (hu : MemW Ω s p u) (hχ : Measurable χ) {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    seminormPow Ω s p (fun x => χ x * u x) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (weightedEnergy Ω s p χ u + ENNReal.ofReal (M ^ p) * seminormPow Ω s p χ) := by
  let μ := volume.restrict (Ω : Set (Space d))
  let A (z : Space d × Space d) := ENNReal.ofReal (|χ z.1| ^ p) * energyDensity s p u z
  let B (z : Space d × Space d) := ENNReal.ofReal (M ^ p) * energyDensity s p χ z
  have huA := hu.1.1.aemeasurable
  have hχA : AEMeasurable χ μ := hχ.aemeasurable
  have hmul : AEMeasurable (fun x => χ x * u x) μ := hχA.mul huA
  have hAe : AEMeasurable A (μ.prod μ) :=
    ((((hχ.comp measurable_fst).abs.pow_const p).ennreal_ofReal).aemeasurable).mul
      (aemeasurable_energyDensity huA s p)
  rw [seminormPow_eq_lintegral_prod hmul]
  refine (lintegral_mono (g := fun z => ENNReal.ofReal ((2 : ℝ) ^ p) * (A z + B z))
    fun z => (energyDensity_mul_le hp χ u z).trans ?_).trans_eq ?_
  · change _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p) * (A z + B z)
    dsimp only [A, B]
    gcongr
    exact hM z.2
  · change (∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ p) * (A z + B z) ∂μ.prod μ) = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hAe]
    have hB : (∫⁻ z, B z ∂μ.prod μ) = ENNReal.ofReal (M ^ p) * seminormPow Ω s p χ := by
      dsimp only [B]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, seminormPow_eq_lintegral_prod hχA]
    rw [hB]
    rfl

private theorem memW_mul_bounded_factor {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 ≤ p)
    {χ u : Space d → ℝ} (hu : MemW Ω s p u) (hχ : Measurable χ) {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hE : seminormPow Ω s p χ < ⊤) :
    MemW Ω s p (fun x => χ x * u x) := by
  refine ⟨hu.1.mono (hχ.aestronglyMeasurable.mul hu.1.1) (Eventually.of_forall fun x => ?_), ?_⟩
  · rw [norm_mul, Real.norm_eq_abs (χ x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₁ x)
  · refine (seminormPow_mul_bound hp hu hχ hM).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact ENNReal.add_lt_top.mpr ⟨(weightedEnergy_le hp hu hχ₁).trans_lt hu.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE⟩

private theorem tendsto_weightedEnergy {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 < p)
    {χ : ℕ → Space d → ℝ} {u : Space d → ℝ} (hu : MemW Ω s p u)
    (hχ : ∀ n, Measurable (χ n)) (hχ₁ : ∀ n x, |χ n x| ≤ 1)
    (hz : ∀ x ∈ Ω, ∀ᶠ n in atTop, χ n x = 0) :
    Tendsto (fun n => weightedEnergy Ω s p (χ n) u) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (Space d))
  have hmeas := aemeasurable_energyDensity hu.1.1.aemeasurable s p
  have hfin : (∫⁻ z, energyDensity s p u z ∂μ.prod μ) ≠ ⊤ :=
    ((seminormPow_eq_lintegral_prod hu.1.1.aemeasurable s p).symm ▸ hu.2).ne
  have hΩae : ∀ᵐ z ∂μ.prod μ, z.1 ∈ Ω :=
    (Measure.quasiMeasurePreserving_fst (ν := μ)).ae (self_mem_ae_restrict Ω.isOpen.measurableSet)
  simpa only [weightedEnergy, Function.comp_apply, Pi.mul_apply, lintegral_zero] using
    (tendsto_lintegral_of_dominated_convergence' (μ := μ.prod μ) (f := fun _ => 0)
      (energyDensity s p u)
      (fun n => ((((hχ n).comp measurable_fst).abs.pow_const p).ennreal_ofReal).aemeasurable.mul hmeas)
      (fun n => Eventually.of_forall fun z =>
        mul_le_of_le_one_left' (ofReal_abs_rpow_le_one hp.le (hχ₁ n z.1)))
      hfin (hΩae.mono fun z hz' =>
        tendsto_const_nhds.congr' ((hz z.1 hz').mono fun n hn => by simp [hn, Real.zero_rpow hp.ne'])))

private theorem tendsto_wspError_mul {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ} (hp : 0 < p)
    {χ : ℕ → Space d → ℝ} {u : Space d → ℝ} {M : ℝ}
    (hu : MemW Ω s p u) (hM : ∀ x, |u x| ≤ M)
    (hχ : ∀ n, Measurable (χ n)) (hχ₁ : ∀ n x, |χ n x| ≤ 1)
    (hz : ∀ x ∈ Ω, ∀ᶠ n in atTop, χ n x = 0)
    (hE : Tendsto (fun n => seminormPow Ω s p (χ n)) atTop (𝓝 0)) :
    Tendsto (fun n => wspError Ω s p u (fun x => (1 - χ n x) * u x)) atTop (𝓝 0) := by
  let μ := volume.restrict (Ω : Set (Space d))
  have hErr (n : ℕ) (x : Space d) : u x - (1 - χ n x) * u x = χ n x * u x := by ring
  simp only [wspError, hErr]
  have h1 : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (|χ n x * u x| ^ p) ∂μ) atTop (𝓝 0) := by
    have hMul (n : ℕ) : AEMeasurable (fun x => χ n x * u x) μ :=
      (hχ n).aemeasurable.mul hu.1.1.aemeasurable
    have hbound (n : ℕ) (x : Space d) :
        ENNReal.ofReal (|χ n x * u x| ^ p) ≤ ENNReal.ofReal (|u x| ^ p) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ₁ n x)
    have hΩae : ∀ᵐ x ∂μ, x ∈ Ω := self_mem_ae_restrict Ω.isOpen.measurableSet
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ) (f := fun _ => 0)
        (fun x => ENNReal.ofReal (|u x| ^ p))
        (fun n => ((hMul n).abs.pow_const p).ennreal_ofReal)
        (fun n => Eventually.of_forall (hbound n)) (lintegral_abs_rpow_lt_top hp hu.1).ne
        (hΩae.mono fun x hx =>
          tendsto_const_nhds.congr' ((hz x hx).mono fun n hn => by simp [hn, Real.zero_rpow hp.ne'])))
  have hA := tendsto_weightedEnergy hp hu hχ hχ₁ hz
  have hB : Tendsto (fun n => ENNReal.ofReal (M ^ p) * seminormPow Ω s p (χ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hE (Or.inr ENNReal.ofReal_ne_top)
  have hAB := ENNReal.Tendsto.const_mul (hA.add hB) (a := ENNReal.ofReal ((2 : ℝ) ^ p))
    (Or.inr ENNReal.ofReal_ne_top)
  have hUpper : Tendsto (fun n => ENNReal.ofReal ((2 : ℝ) ^ p) *
      (weightedEnergy Ω s p (χ n) u + ENNReal.ofReal (M ^ p) * seminormPow Ω s p (χ n)))
      atTop (𝓝 0) := by simpa only [zero_add, mul_zero] using hAB
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ => zero_le) (fun n => seminormPow_mul_bound hp.le hu (hχ n) hM)
  simpa only [zero_add] using h1.add h2

/-- For subcritical orders the bounded compactly supported representative can be cut off inside the domain. -/
private theorem exists_interiorCompact_approx_subcritical {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    (hΩ : HasLipschitzBoundary Ω) {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    (hsp : s * p < 1) {u : Space d → ℝ} (hu : MemW Ω s p u) (huc : HasCompactSupport u)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Space d → ℝ, MemW Ω s p g ∧ HasCompactSupport g ∧
      tsupport g ⊆ (Ω : Set (Space d)) ∧ wspError Ω s p u g < ε := by
  by_cases hproper : (Ω : Set (Space d)) ≠ univ
  · obtain ⟨R, hRpos, hR⟩ := huc.isBounded.exists_pos_norm_lt
    let χ := localizedBoundaryCutoff Ω R
    have hχ (n : ℕ) : Measurable (χ n) := by
      have hW := lipschitzWith_const_sub_real (lipschitzWith_one_norm (E := Space d)) (R + 1)
      exact (lipschitzWith_unitClip.continuous.comp hW.continuous).measurable.mul
        (lipschitzWith_boundaryResidue Ω n).continuous.measurable
    have hχ₀ (n : ℕ) (x : Space d) : 0 ≤ χ n x := localizedBoundaryCutoff_nonneg Ω R n x
    have hχ₁ (n : ℕ) (x : Space d) : χ n x ≤ 1 := localizedBoundaryCutoff_le_one Ω R n x
    have hχabs (n : ℕ) (x : Space d) : |χ n x| ≤ 1 := by
      rw [abs_of_nonneg (hχ₀ n x)]
      exact hχ₁ n x
    have hE := tendsto_localizedBoundaryCutoff_energy hd hΩ hproper hs hs₁ hp hsp R
    have ht := tendsto_wspError_mul hp hu hM hχ hχabs
      (fun x hx => eventually_localizedBoundaryCutoff_eq_zero hproper R hx) hE
    obtain ⟨n, ⟨hn, hEfin⟩, hnerr⟩ := (((eventually_ge_atTop (1 : ℕ)).and
      (hE.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp)))).and
        (ht.eventually (gt_mem_nhds hε))).exists
    let ψ (x : Space d) := 1 - χ n x
    have hψ : Measurable ψ := measurable_const.sub (hχ n)
    have hψabs (x : Space d) : |ψ x| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hχ₁ n x))]
      exact sub_le_self _ (hχ₀ n x)
    have hEψ : seminormPow Ω s p ψ = seminormPow Ω s p (χ n) := by
      unfold seminormPow
      congr with x
      congr with y
      rw [show ψ x - ψ y = χ n y - χ n x by dsimp [ψ]; ring, abs_sub_comm]
    have hψW := memW_mul_bounded_factor hp.le hu hψ hM hψabs (hEψ ▸ hEfin)
    obtain ⟨hc, hInside⟩ := hasCompactSupport_cut_inside huc (fun x hx => (hR x hx).le) hn
    exact ⟨fun x => ψ x * u x, hψW, hc, hInside, hnerr⟩
  · have hΩeq : (Ω : Set (Space d)) = univ := not_ne_iff.mp hproper
    exact ⟨u, hu, huc, by rw [hΩeq]; exact subset_univ _, by
      simpa [wspError, seminormPow, Real.zero_rpow hp.ne'] using hε⟩

/-- Taking the Lp norm of this linear difference quotient gives the regional seminorm. -/
private noncomputable def energyQuotient {d : ℕ} (s p : ℝ) (u : Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((d : ℝ) + s * p) / p)

private theorem aemeasurable_energyQuotient {d : ℕ} {μ : Measure (Space d)}
    {u : Space d → ℝ} (hu : AEMeasurable u μ) (s p : ℝ) :
    AEMeasurable (energyQuotient s p u) (μ.prod μ) := by
  have hu₁ := hu.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := μ))
  have hu₂ := hu.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd (μ := μ))
  unfold energyQuotient
  fun_prop

private theorem energyDensity_eq_enorm_rpow {d : ℕ} {s p : ℝ} (hp : 0 < p)
    (u : Space d → ℝ) (z : Space d × Space d) :
    energyDensity s p u z = ‖energyQuotient s p u z‖ₑ ^ p := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (energyQuotient s p u z)) hp.le]
  simp only [energyDensity, energyQuotient, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), div_mul_cancel₀ _ hp.ne']

private theorem seminormPow_eq_eLpNorm_energyQuotient {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ}
    (hp : 0 < p) {u : Space d → ℝ} (hu : AEMeasurable u (volume.restrict (Ω : Set (Space d)))) :
    seminormPow Ω s p u =
      (eLpNorm (energyQuotient s p u) (ENNReal.ofReal p)
        ((volume.restrict (Ω : Set (Space d))).prod (volume.restrict (Ω : Set (Space d))))) ^ p := by
  rw [seminormPow_eq_lintegral_prod hu]
  simp_rw [energyDensity_eq_enorm_rpow hp]
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  exact lintegral_rpow_enorm_eq_rpow_eLpNorm' hp

private theorem memLp_energyQuotient {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ}
    (hp : 0 < p) {u : Space d → ℝ} (hu : MemW Ω s p u) :
    MemLp (energyQuotient s p u) (ENNReal.ofReal p)
      ((volume.restrict (Ω : Set (Space d))).prod (volume.restrict (Ω : Set (Space d)))) := by
  refine ⟨(aemeasurable_energyQuotient hu.1.aemeasurable s p).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [← energyDensity_eq_enorm_rpow hp, ← seminormPow_eq_lintegral_prod hu.1.aemeasurable]
  exact hu.2

private theorem energyQuotient_sub {d : ℕ} (s p : ℝ) (u v : Space d → ℝ) :
    energyQuotient s p (fun x => u x - v x) = energyQuotient s p u - energyQuotient s p v := by
  funext z
  simp only [energyQuotient, Pi.sub_apply, ← sub_div]
  congr 1
  ring

private theorem energyQuotient_translate {d : ℕ} (s p : ℝ) (u : Space d → ℝ) (h : Space d) :
    energyQuotient s p (fun x => u (x + h)) = fun z => energyQuotient s p u (z + (h, h)) := by
  funext z
  simp only [energyQuotient, Prod.fst_add, Prod.snd_add, show ∀ x y : Space d, x + h - (y + h) = x - y
    from fun x y => by abel]

/-- Finite regional energy extends to the ambient space when the support is compactly contained. -/
private theorem memW_univ_of_interior_support {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)} {s p : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hp : 0 < p)
    {u : Space d → ℝ} (hu : MemW Ω s p u) (huc : HasCompactSupport u)
    (hInside : tsupport u ⊆ (Ω : Set (Space d))) : MemW (⊤ : Opens (Space d)) s p u := by
  let S := (Ω : Set (Space d))
  let μ : Measure (Space d) := volume.restrict S
  let ν : Measure (Space d) := volume.restrict Sᶜ
  have hS : MeasurableSet S := Ω.isOpen.measurableSet
  have hzero {x : Space d} (hx : x ∈ Sᶜ) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hInside h))
  have hi : S.indicator u = u := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hzero hx]
  have hMem : MemLp u (ENNReal.ofReal p) volume := by
    rw [← hi, memLp_indicator_iff_restrict hS]
    exact hu.1
  refine ⟨by simpa only [Opens.coe_top, Measure.restrict_univ] using hMem, ?_⟩
  obtain ⟨r, hr, hsep⟩ := exists_pos_forall_lt_edist huc Ω.isOpen.isClosed_compl
    (disjoint_left.mpr (fun _ hy hx => hx (hInside hy)))
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  let K (z : Space d) := ENNReal.ofReal ((min (‖z‖ / (r : ℝ)) 1) ^ p / ‖z‖ ^ ((d : ℝ) + s * p))
  have hK : Measurable K := by unfold K; fun_prop
  have hKfin : (∫⁻ z, K z) < ⊤ := by
    change (∫⁻ z : Space d, ENNReal.ofReal
      ((min (‖z‖ / (r : ℝ)) 1) ^ p / ‖z‖ ^ ((d : ℝ) + s * p))) < ⊤
    rw [lintegral_fractionalKernel_scale s p hr']
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (integrable_fractionalKernel hd hs hs₁ hp).lintegral_lt_top
  let E (x y : Space d) := energyDensity s p u (x, y)
  let m (x : Space d) := ENNReal.ofReal (|u x| ^ p)
  have hm : AEMeasurable m μ := (hu.1.aemeasurable.abs.pow_const p).ennreal_ofReal
  have hE (x y : Space d) (hy : y ∈ Sᶜ) : E x y ≤ m x * K (x - y) := by
    by_cases hx : x ∈ tsupport u
    · have hdxy : (r : ℝ) < ‖x - y‖ := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top x y)).mpr (hsep x hx y hy)
        simpa only [ENNReal.coe_toReal, edist_dist, dist_eq_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using h
      have hmin : min (‖x - y‖ / (r : ℝ)) 1 = 1 := min_eq_right ((le_div_iff₀ hr').mpr (by simpa using hdxy.le))
      dsimp only [E, energyDensity, m, K, Prod.mk.eta]
      rw [hzero hy, sub_zero, hmin, Real.one_rpow, ← ENNReal.ofReal_mul (by positivity),
        ← mul_div_assoc, mul_one]
    · simp [E, energyDensity, image_eq_zero_of_notMem_tsupport hx, hzero hy, Real.zero_rpow hp.ne']
  have hInner (x : Space d) : (∫⁻ y, E x y ∂ν) ≤ m x * (∫⁻ y, K y) := by
    calc
      _ ≤ ∫⁻ y, m x * K (x - y) ∂ν := setLIntegral_mono' hS.compl fun y hy => hE x y hy
      _ ≤ ∫⁻ y, m x * K (x - y) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        have hKt : Measurable (fun y => K (x - y)) :=
          hK.comp (show Measurable (fun y : Space d => x - y) by fun_prop)
        rw [lintegral_const_mul _ hKt, lintegral_sub_left_eq_self]
  have hCross : (∫⁻ x, ∫⁻ y, E x y ∂ν ∂μ) < ⊤ := by
    refine (lintegral_mono hInner).trans_lt ?_
    rw [lintegral_mul_const'' _ hm]
    exact ENNReal.mul_lt_top (lintegral_abs_rpow_lt_top hp hu.1) hKfin
  have hAE : AEMeasurable (Function.uncurry E) ((volume : Measure (Space d)).prod volume) :=
    aemeasurable_energyDensity hMem.aemeasurable s p
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hν : ν ≤ volume := Measure.restrict_le_self
  have hCross' : (∫⁻ y, ∫⁻ x, E y x ∂μ ∂ν) < ⊤ := by
    have hsym (y x : Space d) : E y x = E x y := by
      simp only [E, energyDensity, abs_sub_comm (u y), norm_sub_rev y x]
    calc
      _ = ∫⁻ y, ∫⁻ x, E x y ∂μ ∂ν := by
        apply lintegral_congr fun y => lintegral_congr fun x => hsym y x
      _ = ∫⁻ x, ∫⁻ y, E x y ∂ν ∂μ :=
        (lintegral_lintegral_swap (hAE.mono_measure (Measure.prod_mono hμ hν))).symm
      _ < ⊤ := hCross
  have hBoth : (∫⁻ x, ∫⁻ y, E x y ∂ν ∂ν) = 0 := by
    calc
      _ = ∫⁻ _, (0 : ℝ≥0∞) ∂ν := setLIntegral_congr_fun hS.compl fun x hx =>
        calc
          _ = ∫⁻ _, (0 : ℝ≥0∞) ∂ν := setLIntegral_congr_fun hS.compl fun y hy => by
            simp [E, energyDensity, hzero hx, hzero hy, Real.zero_rpow hp.ne']
          _ = 0 := lintegral_zero
      _ = 0 := lintegral_zero
  have hsum : μ + ν = (volume : Measure (Space d)) := Measure.restrict_add_restrict_compl hS
  change (∫⁻ x, ∫⁻ y, E x y ∂(volume.restrict ((⊤ : Opens (Space d)) : Set (Space d)))
      ∂(volume.restrict ((⊤ : Opens (Space d)) : Set (Space d)))) < ⊤
  rw [Opens.coe_top, Measure.restrict_univ, ← hsum]
  simp_rw [lintegral_add_measure]
  rw [lintegral_add_left' ((hAE.mono_measure (Measure.prod_mono hμ hμ)).lintegral_prod_right),
    lintegral_add_left' ((hAE.mono_measure (Measure.prod_mono hν hμ)).lintegral_prod_right),
    hBoth, add_zero]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hu.2, hCross⟩, hCross'⟩

open scoped Pointwise in
-- Source: https://github.com/google-deepmind/formal-papers-2021/blob/main/arxiv/2109.03206/Papers/arxiv_2109_03206/AgeImmunityNGO.lean#L562
private theorem tendsto_eLpNorm_translate_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} [μ.Regular] [μ.IsAddRightInvariant]
    {q : ℝ} (hq : 1 ≤ q) {G : E → F} (hG : MemLp G (ENNReal.ofReal q) μ) :
    Tendsto (fun h : E ↦ eLpNorm (fun x ↦ G (x + h) - G x) (ENNReal.ofReal q) μ)
      (𝓝 0) (𝓝 0) := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp_ne_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_one : 1 ≤ p := ENNReal.one_le_ofReal.mpr hq
  have hp_toReal : p.toReal = q := ENNReal.toReal_ofReal hq_pos.le
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 3) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
  have hδ_ne_top : δ ≠ ∞ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have h3δ : δ + δ + δ ≤ ε := by
    have h1 : δ ≤ ε / 3 := min_le_left _ _
    calc
      δ + δ + δ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 h1) h1
      _ = ε := ENNReal.add_thirds ε
  obtain ⟨g, hg_supp, hg_approx, hg_cont, hg_mem⟩ :=
    hG.exists_hasCompactSupport_eLpNorm_sub_le hp_ne_top hδ_pos.ne'
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  let S : Set E := tsupport g + Metric.closedBall (0 : E) 1
  have hS_cpt : IsCompact S := hg_supp.isCompact.add (isCompact_closedBall 0 1)
  have hμS_lt : μ S < ∞ := hS_cpt.measure_lt_top
  let M : ℝ := (μ S).toReal ^ (1 / q)
  have hM_pos : 0 < M + 1 := by positivity
  let η : ℝ := δ.toReal / (M + 1)
  have hη_pos : 0 < η := div_pos (ENNReal.toReal_pos hδ_pos.ne' hδ_ne_top) hM_pos
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨r, hr_pos, hr_bound⟩ := hg_uc η hη_pos
  have h_nhds : Metric.ball (0 : E) (min r 1) ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds 0 (lt_min hr_pos zero_lt_one)
  filter_upwards [h_nhds] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_lt_r : ‖h‖ < r := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_le_one : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_right _ _)).le
  have hshift_eq : eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ = eLpNorm (G - g) p μ := by
    have hmap : Measure.map (fun x : E ↦ x + h) μ = μ := map_add_right_eq_self μ h
    have hmeas_map : AEStronglyMeasurable (G - g) (Measure.map (fun x : E ↦ x + h) μ) := by
      rw [hmap]; exact (hG.sub hg_mem).aestronglyMeasurable
    calc
      eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ =
          eLpNorm ((G - g) ∘ fun x : E ↦ x + h) p μ := rfl
      _ = eLpNorm (G - g) p (Measure.map (fun x : E ↦ x + h) μ) :=
          (eLpNorm_map_measure hmeas_map (measurable_add_const h).aemeasurable).symm
      _ = eLpNorm (G - g) p μ := by rw [hmap]
  have hg_diff_le : eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤ δ := by
    have hsupp_sub : ∀ x ∉ S, g (x + h) - g x = 0 := by
      intro x hxS
      have hx_not : x ∉ tsupport g := fun hxt ↦
        hxS ⟨x, hxt, 0, Metric.mem_closedBall_self zero_le_one, add_zero x⟩
      have hxh_not : x + h ∉ tsupport g := fun hxht ↦ by
        apply hxS
        refine ⟨x + h, hxht, -h, ?_, add_neg_cancel_right x h⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
        exact hh_le_one
      rw [image_eq_zero_of_notMem_tsupport hxh_not, image_eq_zero_of_notMem_tsupport hx_not,
        sub_zero]
    have hpt : ∀ x : E, ‖g (x + h) - g x‖ ≤ ‖S.indicator (fun _ : E ↦ η) x‖ := by
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hη_pos.le, ← dist_eq_norm]
        exact (hr_bound (a := x + h) (b := x) (by simpa [dist_eq_norm] using hh_lt_r)).le
      · simp [hsupp_sub x hx, Set.indicator_of_notMem hx]
    have hmono : eLpNorm (fun x ↦ g (x + h) - g x) p μ ≤
        eLpNorm (S.indicator (fun _ : E ↦ η)) p μ :=
      eLpNorm_mono hpt
    have hind := eLpNorm_indicator_const_le (μ := μ) (s := S) η p
    have hnorm_η : ‖η‖ₑ = ENNReal.ofReal η := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_pos hη_pos]
    rw [hnorm_η, hp_toReal] at hind
    have hpow : (μ S) ^ (1 / q) = ENNReal.ofReal M := by
      dsimp only [M]
      rw [← ENNReal.ofReal_toReal hμS_lt.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      simp [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [hpow, ← ENNReal.ofReal_mul hη_pos.le] at hind
    have hηM : η * M ≤ δ.toReal := by
      dsimp only [η]
      calc
        δ.toReal / (M + 1) * M ≤ δ.toReal / (M + 1) * (M + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
            (div_nonneg ENNReal.toReal_nonneg hM_pos.le)
        _ = δ.toReal := div_mul_cancel₀ _ hM_pos.ne'
    exact (hmono.trans hind).trans
      ((ENNReal.ofReal_le_ofReal hηM).trans_eq (ENNReal.ofReal_toReal hδ_ne_top))
  have hdecomp : (fun x : E ↦ G (x + h) - G x) =
      (fun x ↦ G (x + h) - g (x + h)) + ((fun x ↦ g (x + h) - g x) + (g - G)) := by
    ext x; dsimp; abel
  have hG_shift_mem : MemLp (fun x : E ↦ G (x + h) - g (x + h)) p μ := by
    rw [← memLp_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)]
    exact (hG.sub hg_mem).comp_measurePreserving
      ⟨measurable_add_const h, map_add_right_eq_self μ h⟩
  have hg_diff_mem : MemLp (fun x : E ↦ g (x + h) - g x) p μ :=
    (hg_mem.comp_measurePreserving
      ⟨measurable_add_const h, map_add_right_eq_self μ h⟩).sub hg_mem
  have h_aesm1 : AEStronglyMeasurable (fun x : E ↦ G (x + h) - g (x + h)) μ :=
    hG_shift_mem.aestronglyMeasurable
  have h_aesm2 : AEStronglyMeasurable (fun x : E ↦ g (x + h) - g x) μ :=
    hg_diff_mem.aestronglyMeasurable
  have h_aesm3 : AEStronglyMeasurable (g - G) μ := (hg_mem.sub hG).aestronglyMeasurable
  rw [hdecomp]
  calc
    eLpNorm ((fun x ↦ G (x + h) - g (x + h)) +
        ((fun x ↦ g (x + h) - g x) + (g - G))) p μ ≤
        eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ +
          eLpNorm ((fun x ↦ g (x + h) - g x) + (g - G)) p μ :=
      eLpNorm_add_le h_aesm1 (h_aesm2.add h_aesm3) hp_one
    _ ≤ eLpNorm (fun x ↦ G (x + h) - g (x + h)) p μ +
          (eLpNorm (fun x ↦ g (x + h) - g x) p μ + eLpNorm (g - G) p μ) :=
      add_le_add le_rfl (eLpNorm_add_le h_aesm2 h_aesm3 hp_one)
    _ ≤ δ + (δ + δ) := by
      rw [hshift_eq, ← neg_sub G g, eLpNorm_neg]
      exact add_le_add hg_approx (add_le_add hg_diff_le hg_approx)
    _ = δ + δ + δ := (add_assoc _ _ _).symm
    _ ≤ ε := h3δ

/-- Translation goes to the identity in the full fractional norm on the ambient space. -/
private theorem tendsto_wspError_translate_univ {d : ℕ} {s p : ℝ} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemW (⊤ : Opens (Space d)) s p u) :
    Tendsto (fun h : Space d => wspError (⊤ : Opens (Space d)) s p (fun x => u (x + h)) u)
      (𝓝 0) (𝓝 0) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp').ne'
  have hM : MemLp u (ENNReal.ofReal p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu.1
  have hQ : MemLp (energyQuotient s p u) (ENNReal.ofReal p) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ, Measure.volume_eq_prod]
      using memLp_energyQuotient hp' hu
  let diff (h x : Space d) := u (x + h) - u x
  have hdiff (h : Space d) : AEMeasurable (diff h) volume := by
    have hmp : MeasurePreserving (fun x : Space d => x + h) volume volume :=
      ⟨measurable_add_const h, map_add_right_eq_self volume h⟩
    exact (hM.comp_measurePreserving hmp).aemeasurable.sub hM.aemeasurable
  have hL (h : Space d) :
      (∫⁻ x, ENNReal.ofReal (|diff h x| ^ p)) = eLpNorm (diff h) (ENNReal.ofReal p) volume ^ p := by
    rw [eLpNorm_eq_eLpNorm' hp₀ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'.le,
      ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hp']
    simp_rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'.le]
  have hE (h : Space d) : seminormPow (⊤ : Opens (Space d)) s p (diff h) =
      eLpNorm (fun z => energyQuotient s p u (z + (h, h)) - energyQuotient s p u z)
        (ENNReal.ofReal p) volume ^ p := by
    have hm : AEMeasurable (diff h) (volume.restrict ((⊤ : Opens (Space d)) : Set (Space d))) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hdiff h
    rw [seminormPow_eq_eLpNorm_energyQuotient hp' hm, Opens.coe_top, Measure.restrict_univ,
      Measure.volume_eq_prod (Space d) (Space d)]
    simp only [diff, energyQuotient_sub, energyQuotient_translate]
    rfl
  have ht₁ : Tendsto (fun h => eLpNorm (diff h) (ENNReal.ofReal p) volume ^ p) (𝓝 0) (𝓝 0) := by
    simpa only [diff, ENNReal.zero_rpow_of_pos hp'] using
      (tendsto_eLpNorm_translate_zero hp hM).ennrpow_const p
  have hdiag : Tendsto (fun h : Space d => (h, h)) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.zero_eq_mk] using (show Continuous (fun h : Space d => (h, h)) by fun_prop).tendsto 0
  have ht₂ : Tendsto (fun h : Space d => eLpNorm
      (fun z => energyQuotient s p u (z + (h, h)) - energyQuotient s p u z)
      (ENNReal.ofReal p) volume ^ p) (𝓝 0) (𝓝 0) := by
    have : (volume : Measure (Space d × Space d)).IsAddRightInvariant := by
      rw [Measure.volume_eq_prod (Space d) (Space d)]
      infer_instance
    have hh := ((tendsto_eLpNorm_translate_zero hp hQ).comp hdiag).ennrpow_const p
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp'] using hh
  change Tendsto (fun h => (∫⁻ x in ((⊤ : Opens (Space d)) : Set (Space d)),
    ENNReal.ofReal (|diff h x| ^ p)) + seminormPow (⊤ : Opens (Space d)) s p (diff h)) (𝓝 0) (𝓝 0)
  simp_rw [Opens.coe_top, Measure.restrict_univ, hL, hE]
  simpa only [zero_add] using ht₁.add ht₂


private theorem wspError_mono_open {d : ℕ} {Ω₁ Ω₂ : Opens (Space d)}
    (hΩ : Ω₁ ≤ Ω₂) (s p : ℝ) (u v : Space d → ℝ) :
    wspError Ω₁ s p u v ≤ wspError Ω₂ s p u v := by
  have hm : (volume : Measure (Space d)).restrict (Ω₁ : Set (Space d)) ≤
      volume.restrict (Ω₂ : Set (Space d)) := Measure.restrict_mono hΩ le_rfl
  unfold wspError seminormPow
  exact add_le_add (lintegral_mono_set hΩ)
    (lintegral_mono' hm (fun x => lintegral_mono' hm le_rfl))

open scoped Pointwise Convolution in
private theorem exists_testFunction_normedBump {d : ℕ} {Ω : Opens (Space d)} {u : Space d → ℝ}
    (hu : LocallyIntegrable u volume) (huc : HasCompactSupport u)
    (hInside : tsupport u ⊆ (Ω : Set (Space d))) :
    ∃ r > (0 : ℝ), ∀ b : ContDiffBump (0 : Space d), b.rOut ≤ r →
      ∃ φ : TestFunction Ω ℝ ⊤, (φ : Space d → ℝ) = b.normed volume ⋆ u := by
  obtain ⟨r, hr, hsep⟩ := exists_pos_forall_lt_edist huc Ω.isOpen.isClosed_compl
    (disjoint_left.mpr (fun _ hy hx => hx (hInside hy)))
  refine ⟨(r : ℝ), by exact_mod_cast hr, ?_⟩
  intro b hb
  let k := b.normed volume
  have hk : HasCompactSupport k := b.hasCompactSupport_normed
  let f := k ⋆ u
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hk.contDiff_convolution_left _ b.contDiff_normed hu
  have hfc : HasCompactSupport f := hk.convolution _ huc
  have hsum : IsCompact (tsupport u + tsupport k) := huc.isCompact.add hk.isCompact
  have hSub : tsupport f ⊆ tsupport u + tsupport k :=
    closure_minimal ((support_convolution_subset_swap _).trans
      (add_subset_add subset_closure subset_closure)) hsum.isClosed
  have hΩ : tsupport u + tsupport k ⊆ (Ω : Set (Space d)) := by
    rintro x ⟨y, hy, z, hz, rfl⟩
    by_contra hOut
    have hdist := hsep y hy (y + z) hOut
    have hz' : z ∈ closedBall (0 : Space d) b.rOut := by
      change z ∈ tsupport (b.normed volume) at hz
      rwa [b.tsupport_normed_eq] at hz
    rw [mem_closedBall, dist_zero_right] at hz'
    have hzR : ‖z‖ ≤ (r : ℝ) := hz'.trans hb
    have hle : edist y (y + z) ≤ (r : ℝ≥0∞) := by
      rw [edist_dist, dist_comm y (y + z), dist_eq_norm, show y + z - y = z by abel, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hzR
    exact hdist.not_ge hle
  exact ⟨⟨f, hf, hfc, hSub.trans hΩ⟩, rfl⟩

private theorem ofReal_abs_rpow_integral_le {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 ≤ p)
    {f : X → ℝ} (hf : AEMeasurable f ν) :
    ENNReal.ofReal (|∫ x, f x ∂ν| ^ p) ≤ ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂ν := by
  by_cases hfin : (∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂ν) = ∞
  · rw [hfin]; exact le_top
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpp : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hpn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀).ne'
  have hmem : MemLp f (ENNReal.ofReal p) ν := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hpn ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp₀.le]
    simpa only [Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le] using (lt_top_iff_ne_top.mpr hfin)
  have hI : Integrable f ν := hmem.integrable hpp
  have hIp : Integrable (fun x => |f x| ^ p) ν := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp₀.le] using
      hmem.integrable_norm_rpow hpn ENNReal.ofReal_ne_top
  have hJ := (convexOn_rpow hp).map_integral_le
    (continuousOn_id.rpow_const (by intro x hx; exact Or.inr hp₀.le)) isClosed_Ici
    (Filter.Eventually.of_forall (fun x => abs_nonneg (f x)))
    (by simpa only [Real.norm_eq_abs] using hI.norm) hIp
  rw [← ofReal_integral_eq_lintegral_ofReal hIp (Filter.Eventually.of_forall fun _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow (abs_nonneg _) ?_ hp₀.le).trans hJ
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private theorem lintegral_abs_rpow_integral_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 ≤ p) {F : X → Y → ℝ}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν))
    (hsec : ∀ x, AEMeasurable (F x) ν) :
    (∫⁻ x, ENNReal.ofReal (|∫ y, F x y ∂ν| ^ p) ∂μ) ≤
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (|F x y| ^ p) ∂μ ∂ν := by
  rw [← lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (|F x y| ^ p))]
  · exact lintegral_mono fun x => ofReal_abs_rpow_integral_le hp (hsec x)
  · exact (hF.abs.pow_const p).ennreal_ofReal

private theorem aemeasurable_sub_parameter {d : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ν : Measure (Space d)} [SFinite ν] (hν : ν ≪ volume)
    {u : Space d → ℝ} (hu : AEMeasurable u volume) {proj : X → Space d}
    (hproj : Measurable proj) :
    AEMeasurable (fun z : X × Space d => u (proj z.1 - z.2)) (μ.prod ν) := by
  apply hu.comp_quasiMeasurePreserving
  have hm : Measurable (fun z : X × Space d => proj z.1 - z.2) :=
    (hproj.comp measurable_fst).sub measurable_snd
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun S hS hSnull => ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x => ?_)
  change ν ((fun h : Space d => proj x - h) ⁻¹' S) = 0
  apply hν
  have hpres := (volume : Measure (Space d)).measurePreserving_sub_left (proj x)
  rwa [← Measure.map_apply hpres.measurable hS, hpres.map_eq]

open scoped Convolution in
private theorem wspError_normedBump_le {d : ℕ} {s p : ℝ} (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemLp u (ENNReal.ofReal p) volume)
    (b : ContDiffBump (0 : Space d)) {δ : ℝ≥0∞}
    (herr : ∀ h ∈ ball (0 : Space d) b.rOut,
      wspError (⊤ : Opens (Space d)) s p (fun x => u (x - h)) u ≤ δ) :
    wspError (⊤ : Opens (Space d)) s p u (b.normed volume ⋆ u) ≤ δ := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let k := b.normed volume
  let ρ (h : Space d) := ENNReal.ofReal (k h)
  let ν := (volume : Measure (Space d)).withDensity ρ
  have hρ : Measurable ρ := b.continuous_normed.measurable.ennreal_ofReal
  have hρfin : ∀ᵐ h ∂(volume : Measure (Space d)), ρ h < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = volume.withDensity ρ by rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal b.integrable_normed
        (Filter.Eventually.of_forall b.nonneg_normed), b.integral_normed, ENNReal.ofReal_one]
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hνball : ∀ᵐ h ∂ν, h ∈ ball (0 : Space d) b.rOut := by
    rw [ae_iff, show {h | h ∉ ball (0 : Space d) b.rOut} = (ball 0 b.rOut)ᶜ by rfl,
      show ν = volume.withDensity ρ by rfl, withDensity_apply _ measurableSet_ball.compl]
    refine setLIntegral_eq_zero measurableSet_ball.compl fun h hh => ?_
    have hn : h ∉ Function.support k := by rwa [b.support_normed_eq]
    simp [ρ, Function.notMem_support.mp hn]
  have hloc := hu.locallyIntegrable (show 1 ≤ ENNReal.ofReal p by
    simpa using ENNReal.ofReal_le_ofReal hp)
  have hk : ∀ x, Integrable (fun h => u (x - h)) ν := by
    intro x
    apply (integrable_withDensity_iff_integrable_smul' hρ hρfin).2
    have hc := ((b.hasCompactSupport_normed (μ := (volume : Measure (Space d)))).convolutionExists_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hloc x).integrable
    simpa [ρ, k, ENNReal.toReal_ofReal (b.nonneg_normed _), ContinuousLinearMap.lsmul_apply,
      smul_eq_mul] using hc
  let diff (x h : Space d) := u x - u (x - h)
  have hdiffI (x : Space d) : Integrable (diff x) ν := (integrable_const _).sub (hk x)
  have hconv (x : Space d) : u x - (k ⋆ u) x = ∫ h, diff x h ∂ν := by
    rw [integral_sub (integrable_const _) (hk x), integral_const, probReal_univ, one_smul,
      show ν = volume.withDensity ρ by rfl,
      integral_withDensity_eq_integral_toReal_smul hρ hρfin, convolution_def]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun h => by
      simp [ρ, ENNReal.toReal_ofReal (show 0 ≤ k h from b.nonneg_normed h)])
  have hdiff (h : Space d) : AEMeasurable (fun x => diff x h) volume :=
    hu.aemeasurable.sub (hu.aemeasurable.comp_quasiMeasurePreserving
      (show MeasurePreserving (fun x : Space d => x - h) volume volume from
        ⟨measurable_sub_const h, by simp only [sub_eq_add_neg, map_add_right_eq_self]⟩).quasiMeasurePreserving)
  have hD (μ : Measure (Space d)) (hμ : μ ≪ volume) :
      AEMeasurable (Function.uncurry diff) (μ.prod ν) :=
    ((hu.aemeasurable.mono_ac hμ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (aemeasurable_sub_parameter μ hν_ac hu.aemeasurable measurable_id)
  let q (z : Space d × Space d) (h : Space d) :=
    energyQuotient s p (fun x => diff x h) z
  have hQ : AEMeasurable (Function.uncurry q) ((volume.prod volume).prod ν) := by
    have hD' (proj : Space d × Space d → Space d) (hproj : Measurable proj)
        (hpres : Measure.QuasiMeasurePreserving proj (volume.prod volume) volume) :
        AEMeasurable (fun z : (Space d × Space d) × Space d => diff (proj z.1) z.2)
          ((volume.prod volume).prod ν) :=
      ((hu.aemeasurable.comp_quasiMeasurePreserving hpres).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).sub
        (aemeasurable_sub_parameter (volume.prod volume) hν_ac hu.aemeasurable hproj)
    have hDf := hD' Prod.fst measurable_fst Measure.quasiMeasurePreserving_fst
    have hDs := hD' Prod.snd measurable_snd Measure.quasiMeasurePreserving_snd
    exact (hDf.sub hDs).div (by fun_prop)
  have hQconv (z : Space d × Space d) :
      energyQuotient s p (fun x => u x - (k ⋆ u) x) z = ∫ h, q z h ∂ν := by
    simp only [q, energyQuotient, hconv, integral_div, integral_sub (hdiffI _) (hdiffI _)]
  have huconv : AEMeasurable (fun x => u x - (k ⋆ u) x) volume :=
    hu.aemeasurable.sub (b.hasCompactSupport_normed.continuous_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hloc).measurable.aemeasurable
  have hL := lintegral_abs_rpow_integral_le hp (hD volume (Measure.AbsolutelyContinuous.rfl))
    (fun x => (hdiffI x).aemeasurable)
  have hE := lintegral_abs_rpow_integral_le hp hQ
    (fun z => (((hdiffI z.1).sub (hdiffI z.2)).div_const _).aemeasurable)
  simp_rw [← hconv] at hL
  simp_rw [← hQconv] at hE
  have henergy (h : Space d) (z : Space d × Space d) :
      ‖q z h‖ₑ ^ p = energyDensity s p (fun x => diff x h) z :=
    (energyDensity_eq_enorm_rpow hp₀ _ _).symm
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp₀.le,
    ← Real.enorm_eq_ofReal_abs, henergy, ← energyDensity_eq_enorm_rpow hp₀] at hE
  have havg : ∀ᵐ h ∂ν, (∫⁻ x, ENNReal.ofReal (|diff x h| ^ p)) +
      (∫⁻ z, energyDensity s p (fun x => diff x h) z ∂volume.prod volume) ≤ δ := by
    filter_upwards [hνball] with h hh
    have ht := herr h hh
    have hm : AEMeasurable (fun x => u (x - h) - u x)
        (volume.restrict ((⊤ : Opens (Space d)) : Set (Space d))) := by
      rw [Opens.coe_top, Measure.restrict_univ]
      convert (hdiff h).neg using 1
      ext x
      exact (neg_sub _ _).symm
    unfold wspError at ht
    rw [seminormPow_eq_lintegral_prod hm s p, Opens.coe_top, Measure.restrict_univ] at ht
    have he (z : Space d × Space d) : energyDensity s p (fun x => diff x h) z =
        energyDensity s p (fun x => u (x - h) - u x) z := by
      simp only [energyDensity, diff]
      rw [show (u z.1 - u (z.1 - h)) - (u z.2 - u (z.2 - h)) =
        -((u (z.1 - h) - u z.1) - (u (z.2 - h) - u z.2)) by ring, abs_neg]
    have ha (x : Space d) : |diff x h| = |u (x - h) - u x| := abs_sub_comm _ _
    simpa only [he, ha] using ht
  unfold wspError
  rw [seminormPow_eq_lintegral_prod (by simpa using huconv) s p,
    Opens.coe_top, Measure.restrict_univ]
  refine (add_le_add hL hE).trans ?_
  have hm : AEMeasurable (fun h => ∫⁻ x, ENNReal.ofReal (|diff x h| ^ p)) ν :=
    ((hD volume Measure.AbsolutelyContinuous.rfl).abs.pow_const p).ennreal_ofReal.lintegral_prod_left'
  rw [← lintegral_add_left' hm]
  exact (lintegral_mono_ae havg).trans_eq (by simp)

open scoped Convolution in
private theorem exists_testFunction_approx_interior {d : ℕ} (hd : 0 < d)
    {Ω : Opens (Space d)} {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 1 ≤ p)
    {u : Space d → ℝ} (hu : MemW Ω s p u) (huc : HasCompactSupport u)
    (hInside : tsupport u ⊆ (Ω : Set (Space d))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : TestFunction Ω ℝ ⊤, wspError Ω s p u φ < ε := by
  have hW := memW_univ_of_interior_support hd hs hs₁ (zero_lt_one.trans_le hp) hu huc hInside
  have hLp : MemLp u (ENNReal.ofReal p) volume := by simpa using hW.1
  have hloc := hLp.locallyIntegrable (show 1 ≤ ENNReal.ofReal p by
    simpa using ENNReal.ofReal_le_ofReal hp)
  obtain ⟨r, hr, hB⟩ := exists_testFunction_normedBump hloc huc hInside
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  obtain ⟨t, ht, htr⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_wspError_translate_univ hp hW).eventually (gt_mem_nhds hδ))
  let R := min r t
  have hR : 0 < R := lt_min hr ht
  let b : ContDiffBump (0 : Space d) := ⟨R / 2, R, by positivity, by linarith⟩
  obtain ⟨φ, hφ⟩ := hB b (min_le_left _ _)
  refine ⟨φ, (wspError_mono_open le_top s p u φ).trans_lt ?_⟩
  rw [hφ]
  refine (wspError_normedBump_le hp hLp b (δ := δ) fun h hh => ?_).trans_lt hδε
  have hn : -h ∈ ball (0 : Space d) t := by
    rw [mem_ball, dist_zero_right, norm_neg]
    rw [mem_ball, dist_zero_right] at hh
    exact hh.trans_le (min_le_right r t)
  have hh' : wspError (⊤ : Opens (Space d)) s p (fun x => u (x + -h)) u < δ := htr hn
  simpa only [sub_eq_add_neg] using hh'.le

private theorem energyDensity_add_le {d : ℕ} {s p : ℝ} (hp : 0 < p)
    (f g : Space d → ℝ) (z : Space d × Space d) :
    energyDensity s p (f + g) z ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
      (energyDensity s p f z + energyDensity s p g z) := by
  have hQ : energyQuotient s p (f + g) z =
      energyQuotient s p f z + energyQuotient s p g z := by
    simp only [energyQuotient, Pi.add_apply, ← add_div]
    congr 1
    ring
  have hpow (a : ℝ) : ENNReal.ofReal |a| ^ p = ENNReal.ofReal (|a| ^ p) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg a) hp.le
  simp only [energyDensity_eq_enorm_rpow hp, hQ, Real.enorm_eq_ofReal_abs, hpow]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ p)]
  exact ENNReal.ofReal_le_ofReal (abs_add_rpow_le hp.le _ _)

private theorem eventually_energy_add_le {d : ℕ} {Ω : Opens (Space d)} {s p : ℝ}
    (hp : 0 < p) {f : Space d → ℝ} (hf : Measurable f) (hfin : seminormPow Ω s p f < ⊤)
    {χ : ℕ → Space d → ℝ} (hχ : ∀ n, Measurable (χ n))
    (hz : ∀ x ∈ Ω, ∀ᶠ n in atTop, χ n x = 0) {C : ℝ≥0∞}
    (hC : ∀ᶠ n in atTop, seminormPow Ω s p (χ n) ≤ C) :
    ∀ᶠ n in atTop, seminormPow Ω s p (f + χ n) ≤
      seminormPow Ω s p f + ENNReal.ofReal ((2 : ℝ) ^ p) * (1 + C) := by
  let μ := (volume : Measure (Space d)).restrict (Ω : Set (Space d))
  let A := energyDensity s p f
  let S (n : ℕ) := {z : Space d × Space d | χ n z.1 ≠ 0 ∨ χ n z.2 ≠ 0}
  let B (n : ℕ) := (S n).indicator A
  let K := ENNReal.ofReal ((2 : ℝ) ^ p)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    ((measurableSet_eq_fun ((hχ n).comp measurable_fst) measurable_const).compl).union
      ((measurableSet_eq_fun ((hχ n).comp measurable_snd) measurable_const).compl)
  have hA : AEMeasurable A (μ.prod μ) := aemeasurable_energyDensity hf.aemeasurable s p
  have hB (n : ℕ) : AEMeasurable (B n) (μ.prod μ) := hA.indicator (hS n)
  have hEA : (∫⁻ z, A z ∂μ.prod μ) = seminormPow Ω s p f :=
    (seminormPow_eq_lintegral_prod hf.aemeasurable s p).symm
  have hAE : ∀ᵐ z ∂μ.prod μ, z.1 ∈ Ω ∧ z.2 ∈ Ω :=
    ((Measure.quasiMeasurePreserving_fst (ν := μ)).ae
      (self_mem_ae_restrict Ω.isOpen.measurableSet)).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ)).ae
      (self_mem_ae_restrict Ω.isOpen.measurableSet))
  have hlim : Tendsto (fun n => ∫⁻ z, B n z ∂μ.prod μ) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using
      (tendsto_lintegral_of_dominated_convergence' (μ := μ.prod μ) (f := fun _ => 0) A hB
        (fun n => Filter.Eventually.of_forall fun z => indicator_le_self' (fun _ _ => zero_le) _)
        (hEA ▸ hfin.ne) (hAE.mono fun z hz' => tendsto_const_nhds.congr'
          (((hz z.1 hz'.1).and (hz z.2 hz'.2)).mono fun n hn => by simp [B, S, hn.1, hn.2])))
  filter_upwards [hC, hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))] with n hn hb
  let D := energyDensity s p (χ n)
  have hED : (∫⁻ z, D z ∂μ.prod μ) = seminormPow Ω s p (χ n) :=
    (seminormPow_eq_lintegral_prod (hχ n).aemeasurable s p).symm
  have hpoint (z : Space d × Space d) :
      energyDensity s p (f + χ n) z ≤ A z + K * (B n z + D z) := by
    by_cases hz' : z ∈ S n
    · rw [show B n z = A z from indicator_of_mem hz' _]
      exact (energyDensity_add_le hp f (χ n) z).trans le_add_self
    · have hzero : χ n z.1 = 0 ∧ χ n z.2 = 0 := by simpa [S] using hz'
      have heq : energyDensity s p (f + χ n) z = A z := by simp [A, energyDensity, hzero.1, hzero.2]
      rw [heq]
      exact le_self_add
  rw [seminormPow_eq_lintegral_prod (hf.add (hχ n)).aemeasurable s p]
  calc
    _ ≤ ∫⁻ z, A z + K * (B n z + D z) ∂μ.prod μ := lintegral_mono hpoint
    _ = seminormPow Ω s p f + K * ((∫⁻ z, B n z ∂μ.prod μ) + seminormPow Ω s p (χ n)) := by
      rw [lintegral_add_left' hA, lintegral_const_mul' K _ ENNReal.ofReal_ne_top,
        lintegral_add_left' (hB n), hEA, hED]
    _ ≤ _ := by gcongr

private theorem seminormPow_mul_const_left {d : ℕ} (Ω : Opens (Space d)) (s p : ℝ)
    (f : Space d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    seminormPow Ω s p (fun x => a * f x) = ENNReal.ofReal (a ^ p) * seminormPow Ω s p f := by
  unfold seminormPow
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg ha, Real.mul_rpow ha (abs_nonneg _),
    mul_div_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg ha p),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem hasCompactSupport_cut_inside_of_eq_one {d : ℕ} {Ω : Opens (Space d)}
    {u χ : Space d → ℝ} (huc : HasCompactSupport u) {r : ℝ} (hr : 0 < r)
    (hχ : ∀ x ∈ tsupport u, infDist x (Ω : Set (Space d))ᶜ ≤ r → χ x = 1) :
    HasCompactSupport (fun x => (1 - χ x) * u x) ∧
      tsupport (fun x => (1 - χ x) * u x) ⊆ (Ω : Set (Space d)) := by
  let S : Set (Space d) := tsupport u ∩ {x | r ≤ infDist x (Ω : Set (Space d))ᶜ}
  have hS : tsupport (fun x => (1 - χ x) * u x) ⊆ S := by
    apply closure_minimal (Function.support_subset_iff'.mpr ?_)
      (isClosed_closure.inter (isClosed_le continuous_const (continuous_infDist_pt _)))
    intro x hx
    by_cases hxu : x ∈ tsupport u
    · have hd : infDist x (Ω : Set (Space d))ᶜ ≤ r :=
        (lt_of_not_ge (fun h => hx ⟨hxu, h⟩)).le
      simp [hχ x hxu hd]
    · simp [image_eq_zero_of_notMem_tsupport hxu]
  refine ⟨huc.of_isClosed_subset isClosed_closure (hS.trans inter_subset_left), hS.trans ?_⟩
  intro x hx
  by_contra h
  have hz := infDist_zero_of_mem (show x ∈ (Ω : Set (Space d))ᶜ from h)
  exact hr.not_ge (hx.2.trans_eq hz)

private theorem exists_interiorCompact_approx_critical {d : ℕ} (hd : 0 < d) {Ω : Opens (Space d)}
    (hΩ : HasLipschitzBoundary Ω) {s p : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hp : 1 < p)
    (hsp : s * p = 1) {u : Space d → ℝ} (hu : MemW Ω s p u) (huc : HasCompactSupport u)
    {M : ℝ} (hM : ∀ x, |u x| ≤ M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : Space d → ℝ, MemW Ω s p g ∧ HasCompactSupport g ∧
      tsupport g ⊆ (Ω : Set (Space d)) ∧ wspError Ω s p u g < ε := by
  by_cases hproper : (Ω : Set (Space d)) ≠ univ
  swap
  · have hΩeq : (Ω : Set (Space d)) = univ := not_ne_iff.mp hproper
    exact ⟨u, hu, huc, by rw [hΩeq]; exact subset_univ _, by
      simpa [wspError, seminormPow, Real.zero_rpow (zero_lt_one.trans hp).ne'] using hε⟩
  classical
  have hp₀ : 0 < p := zero_lt_one.trans hp
  obtain ⟨R, _, hR⟩ := huc.isBounded.exists_pos_norm_lt
  let χ := localizedBoundaryCutoff Ω R
  have hχ (n : ℕ) : Measurable (χ n) := by
    have hW := lipschitzWith_const_sub_real (lipschitzWith_one_norm (E := Space d)) (R + 1)
    exact (lipschitzWith_unitClip.continuous.comp hW.continuous).measurable.mul
      (lipschitzWith_boundaryResidue Ω n).continuous.measurable
  have hz (x : Space d) (hx : x ∈ Ω) : ∀ᶠ n in atTop, χ n x = 0 :=
    eventually_localizedBoundaryCutoff_eq_zero hproper R hx
  obtain ⟨C, hC, hCE⟩ := eventually_localizedBoundaryCutoff_energy_le hd hΩ hproper hs hs₁ hp₀ R
  have hCE' : ∀ᶠ n in atTop, seminormPow Ω s p (χ n) ≤ C := by
    simpa only [χ, hsp, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one] using hCE
  let K := ENNReal.ofReal ((2 : ℝ) ^ p) * (1 + C)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨by simp, hC.ne⟩)
  have hS (N m : ℕ) : ∃ f : Space d → ℝ, Measurable f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ m) ∧ (∀ x, (∀ n ≥ N, χ n x = 0) → f x = 0) ∧
      (∃ r > 0, ∀ x ∈ tsupport u, infDist x (Ω : Set (Space d))ᶜ ≤ r → f x = m) ∧
      seminormPow Ω s p f ≤ m * K := by
    induction m with
    | zero =>
      exact ⟨fun _ => 0, measurable_const, by simp, by simp, ⟨1, zero_lt_one, by simp⟩,
        by simp [seminormPow, Real.zero_rpow hp₀.ne']⟩
    | succ m ih =>
      obtain ⟨f, hf, hfb, hfz, ⟨r, hr, hfr⟩, hfE⟩ := ih
      have hfin : seminormPow Ω s p f < ⊤ := hfE.trans_lt
        (ENNReal.mul_lt_top (by simp) hK.lt_top)
      obtain ⟨n, hn, hnE⟩ := ((eventually_ge_atTop (max N 1)).and
        (eventually_energy_add_le hp₀ hf hfin hχ hz hCE')).exists
      have hn₁ : 1 ≤ n := (le_max_right N 1).trans hn
      have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn₁
      refine ⟨f + χ n, hf.add (hχ n), ?_, ?_, ⟨min r (1 / (n : ℝ)),
        lt_min hr (one_div_pos.mpr hn₀), ?_⟩, ?_⟩
      · intro x
        simp only [Pi.add_apply, Nat.cast_succ]
        exact ⟨add_nonneg (hfb x).1 (localizedBoundaryCutoff_nonneg Ω R n x),
          add_le_add (hfb x).2 (localizedBoundaryCutoff_le_one Ω R n x)⟩
      · intro x hx
        simp [hfz x hx, hx n ((le_max_left N 1).trans hn)]
      · intro x hx hxR
        have hdist := (le_div_iff₀ hn₀).mp (hxR.trans (min_le_right _ _))
        have hb : boundaryResidue Ω n x = 1 := unitClip_eq_one (by linarith)
        have hw : unitClip (R + 1 - ‖x‖) = 1 := unitClip_eq_one (by linarith [hR x hx])
        simp [χ, localizedBoundaryCutoff, hb, hw, hfr x hx (hxR.trans (min_le_left _ _))]
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact hnE.trans (add_le_add hfE le_rfl)
  choose f hfm hfb hfz hfr hfE using fun N => hS N (N + 1)
  let a (N : ℕ) : ℝ := ((N + 1 : ℕ) : ℝ)
  have ha (N : ℕ) : 0 < a N := by dsimp only [a]; exact_mod_cast Nat.succ_pos N
  let ψ (N : ℕ) (x : Space d) := (a N)⁻¹ * f N x
  have hψ (N : ℕ) : Measurable (ψ N) := measurable_const.mul (hfm N)
  have hψb (N : ℕ) (x : Space d) : 0 ≤ ψ N x ∧ ψ N x ≤ 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr (ha N).le) (hfb N x).1, ?_⟩
    dsimp only [ψ]
    calc
      _ ≤ (a N)⁻¹ * a N := mul_le_mul_of_nonneg_left (hfb N x).2 (inv_nonneg.mpr (ha N).le)
      _ = 1 := inv_mul_cancel₀ (ha N).ne'
  have hψz (x : Space d) (hx : x ∈ Ω) : ∀ᶠ N in atTop, ψ N x = 0 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz x hx)
    filter_upwards [eventually_ge_atTop N] with n hn
    simp [ψ, hfz n x (fun m hm => hN m (hn.trans hm))]
  have hψE (N : ℕ) : seminormPow Ω s p (ψ N) ≤ ENNReal.ofReal (a N ^ (1 - p)) * K := by
    rw [seminormPow_mul_const_left Ω s p _ (inv_nonneg.mpr (ha N).le)]
    calc
      _ ≤ ENNReal.ofReal ((a N)⁻¹ ^ p) * ((N + 1 : ℕ) * K) := by gcongr; exact hfE N
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast (N + 1),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr (ha N).le) _),
          ← Real.rpow_neg_eq_inv_rpow]
        change ENNReal.ofReal (a N ^ (-p) * a N) * K = ENNReal.ofReal (a N ^ (1 - p)) * K
        rw [show 1 - p = -p + 1 by ring, Real.rpow_add (ha N), Real.rpow_one]
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (a n ^ (1 - p))) atTop (𝓝 0) := by
    have ht : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hpow : Tendsto (fun n => a n ^ (1 - p)) atTop (𝓝 0) := by
      rw [show 1 - p = -(p - 1) by ring]
      exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp ht
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hpow
  have hE : Tendsto (fun N => seminormPow Ω s p (ψ N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hψE
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hlim (Or.inr hK)
  have ht := tendsto_wspError_mul hp₀ hu hM hψ
    (fun N x => by rw [abs_of_nonneg (hψb N x).1]; exact (hψb N x).2) hψz hE
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let η (x : Space d) := 1 - ψ N x
  have hη : Measurable η := measurable_const.sub (hψ N)
  have hηb (x : Space d) : |η x| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hψb N x).2)]
    exact sub_le_self _ (hψb N x).1
  have hηE : seminormPow Ω s p η = seminormPow Ω s p (ψ N) := by
    unfold seminormPow
    congr with x
    congr with y
    rw [show η x - η y = ψ N y - ψ N x by dsimp [η]; ring, abs_sub_comm]
  have hηW := memW_mul_bounded_factor hp₀.le hu hη hM hηb
    (hηE ▸ (hψE N).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top))
  obtain ⟨r, hr, hxr⟩ := hfr N
  obtain ⟨hc, hInside⟩ := hasCompactSupport_cut_inside_of_eq_one huc hr
    (χ := ψ N) (fun x hx hdist => by
      change (a N)⁻¹ * f N x = 1
      rw [hxr x hx hdist]
      exact inv_mul_cancel₀ (ha N).ne')
  exact ⟨fun x => η x * u x, hηW, hc, hInside, hN⟩

end OMA.S_mo_365847

open OMA.S_mo_365847

theorem OMA.solution : type_of% @OMA.S_mo_365847.main := by
  intro d hd p s hp hs hsp
  constructor
  · exact universal_density_only_if hd hp hsp
  · intro hs₁ Ω hΩ
    have hp' : 0 < p := zero_lt_one.trans_le hp
    apply testFunctionsDense_of_bounded_ambientCompact hd hs hs₁ hp'
    intro u hu huc hub ε hε
    let δ := ε / (2 * ENNReal.ofReal ((2 : ℝ) ^ p))
    have hδ : 0 < δ := ENNReal.div_pos_iff.mpr
      ⟨hε.ne', ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top⟩
    obtain ⟨M, hM⟩ := hub
    have hApprox : ∃ g : Space d → ℝ, MemW Ω s p g ∧ HasCompactSupport g ∧
        tsupport g ⊆ (Ω : Set (Space d)) ∧ wspError Ω s p u g < δ := by
      by_cases hstrict : s * p < 1
      · exact exists_interiorCompact_approx_subcritical hd hΩ hs hs₁ hp' hstrict hu huc hM hδ
      · have hcritical : s * p = 1 := le_antisymm ((le_div_iff₀ hp').mp hsp) (le_of_not_gt hstrict)
        have hp₁ : 1 < p := by
          by_contra! h
          have he : p = 1 := le_antisymm h hp
          rw [he, mul_one] at hcritical
          exact hs₁.ne hcritical
        exact exists_interiorCompact_approx_critical hd hΩ hs hs₁ hp₁ hcritical hu huc hM hδ
    obtain ⟨g, hg, hgc, hgΩ, hug⟩ := hApprox
    obtain ⟨φ, hφ⟩ := exists_testFunction_approx_interior hd hs hs₁ hp hg hgc hgΩ hδ
    have hφW := testFunction_memW hd hs hs₁ hp' φ
    exact ⟨φ, hφW, wspError_trans_lt hp'.le hu hg hφW hug hφ⟩
