import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H1.R1` of the global subcritical nonlinear profile step `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H1`
for the 3D energy-critical defocusing NLS (flattened 4-child Wave-2 reduction).
Credit: @ssydyc2

- `H1` (Global smooth spatially-Schwartz Cauchy existence): under `L10_local <= M_e`, every
  Schwartz datum with `energy φ <= e` launches a global smooth solution `v` with `v 0 = φ`
  whose restrictions to `[-l, l]` are `LocalSchwartzSolution l`.
- `H2` (Global smooth spatially-Schwartz wave operator existence): under `L10_local <= M_e`,
  every Schwartz asymptotic state `φ` with kinetic energy `<= E_v <= e` launches for `sgn in {1,-1}`
  a global smooth solution `v` with `LocalSchwartzSolution l` restrictions, `energy (v t) <= E_v`,
  and `energy (v t - U t φ) -> 0` as `t -> -sgn * infty`.
- `H3` (A priori global energy, `C0H1`, `L^10`, small-energy, and `L^{10/3}` gradient bounds):
  every global smooth `v` with `LocalSchwartzSolution l` restrictions satisfying `L10_local <= M_e`
  automatically satisfies energy conservation, global `C0H1`, global `L^10 <= M_e`, small-energy
  `L^10 <= C_s E^5`, and finite `∇ v in L^{10/3}`.
- `H4` (Free `L^10` Strichartz and Schwartz propagation): `∫∫ |U s f|^10 <= C_f (energy f)^5` and
  `U t φ` is Schwartz for every Schwartz `φ`.
- `main`: combines `H1..H4` into the full nonlinear profile step in one Wave-2 reduction.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1

open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
open scoped Laplacian ContDiff ENNReal

private lemma finrank_R3_sc1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by
  simp [EuclideanSpace]

private lemma schwartz_translate_sc1 (φ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, ∀ y, (ψ : _ → ℂ) y = φ (y - x₀) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hcd : ContDiff ℝ ∞ (fun y : R3 => φ (y - x₀)) := φ.smooth'.comp (contDiff_id.sub contDiff_const)
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ y : R3, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y‖ ≤ C := by
    intro k n
    obtain ⟨C1, hC1⟩ := φ.decay' k n
    obtain ⟨C2, hC2⟩ := φ.decay' 0 n
    refine ⟨(2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2, fun y => ?_⟩
    rw [iteratedFDeriv_comp_sub n x₀ y]
    have hy : ‖y‖ ≤ 2 * max ‖y - x₀‖ ‖x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
      linarith [le_max_left ‖y - x₀‖ ‖x₀‖, le_max_right ‖y - x₀‖ ‖x₀‖]
    have hyk : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k := by
      have h1 : ‖y‖ ^ k ≤ (2 * max ‖y - x₀‖ ‖x₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hy k
      rw [mul_pow] at h1
      have h2 : (max ‖y - x₀‖ ‖x₀‖) ^ k ≤ ‖y - x₀‖ ^ k + ‖x₀‖ ^ k := by
        rcases le_total ‖y - x₀‖ ‖x₀‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (y - x₀)) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg x₀) k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hb1 : ‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C1 := hC1 (y - x₀)
    have hb2 : ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := by
      have h : ‖y - x₀‖ ^ 0 * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := hC2 (y - x₀)
      simpa only [pow_zero, one_mul] using h
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖
        ≤ ((2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k) * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ :=
          mul_le_mul_of_nonneg_right hyk (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖) +
          (2 : ℝ) ^ k * ‖x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ := by ring
      _ ≤ (2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2 :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hb2 (by positivity))
  exact ⟨⟨fun y => φ (y - x₀), hcd, hdec⟩, fun _ => rfl⟩

private lemma schwartz_rescale_translate_sc1 (φ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, ∀ y, (ψ : _ → ℂ) y = ((sqrt lam : ℝ) : ℂ) * φ (lam • (y - x)) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨φ₁, hφ₁⟩ := schwartz_translate_sc1 φ (lam • x)
  let e : R3 ≃L[ℝ] R3 :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ R3 lam hlam.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let φ₂ : SchwartzMap R3 ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e φ₁
  refine ⟨((sqrt lam : ℝ) : ℂ) • φ₂, fun y => ?_⟩
  change ((sqrt lam : ℝ) : ℂ) * φ₁ (lam • y) = _
  rw [hφ₁ (lam • y), smul_sub]

private lemma energy_rescale_translate_eq (φ φ_sc : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 3))
    (hφ_sc : ∀ y, (φ_sc : _ → ℂ) y = ((sqrt lam : ℝ) : ℂ) * φ (lam • (y - x))) :
    energy (φ_sc : _ → ℂ) = energy (φ : _ → ℂ) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  have hfd_sc : ∀ (y : R3) (j : Fin 3), ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
      lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := fun y j => by
    have hfun : (φ_sc : R3 → ℂ) = fun z => ((sqrt lam : ℝ) : ℂ) * φ (lam • (z - x)) := funext hφ_sc
    have haff : HasFDerivAt (fun z : R3 => lam • (z - x)) (lam • ContinuousLinearMap.id ℝ R3) y := by
      have h1 : (fun z : R3 => lam • (z - x)) = fun z => (lam • ContinuousLinearMap.id ℝ R3) z + -(lam • x) := by
        ext z; simp [sub_eq_add_neg]
      rw [h1]; exact (lam • ContinuousLinearMap.id ℝ R3).hasFDerivAt.add_const _
    have hcomp : HasFDerivAt (φ_sc : R3 → ℂ)
        ((((sqrt lam : ℝ) : ℂ) • (fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)))).comp (lam • ContinuousLinearMap.id ℝ R3)) y := by
      rw [hfun]; exact (φ.differentiableAt.hasFDerivAt.comp y haff).const_mul ((sqrt lam : ℝ) : ℂ)
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg lam),
      abs_of_pos hlam, mul_pow]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    calc lam ^ 2 * (Real.sqrt lam ^ 2 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2)
        = lam ^ 2 * (lam * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2) := by rw [hsq]
      _ = lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := by ring
  have hpow6_sc : ∀ y : R3, ‖(φ_sc : R3 → ℂ) y‖ ^ 6 = lam ^ 3 * ‖(φ : R3 → ℂ) (lam • (y - x))‖ ^ 6 := fun y => by
    rw [hφ_sc y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg lam)]
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hlam.le]
  let E_φ : R3 → ℝ := fun z => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖ ^ 2) +
    (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) z‖ ^ 6
  unfold energy
  have hE_eq : (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) = fun y => lam ^ 3 * E_φ (lam • (y - x)) := by
    ext y; simp_rw [hfd_sc, hpow6_sc, ← Finset.mul_sum]; dsimp only [E_φ]; ring
  rw [hE_eq, integral_const_mul]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure R3)) (fun y : R3 => E_φ (lam • (y - x))) x
  rw [← hshift]
  simp_rw [add_sub_cancel_right]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3)) (f := E_φ) lam (hR := hlam.le),
    finrank_R3_sc1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]

private lemma plancherel_kinetic_eq_sc1 (w : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) :
    ∑ j : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (w : _ → ℂ) x (single j 1)‖ ^ 2 =
      (4 * π ^ 2) * ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ‖ ^ 2 * ‖fourier (w : _ → ℂ) ξ‖ ^ 2 := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Fw : SchwartzMap R3 ℂ := fourier w
  have hF_eq : ∀ ξ : R3, fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fw.decay' 0 0
    refine ((Fw.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fw : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * ‖(Fw : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) := by ring
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, fourier (djw : R3 → ℂ) ξ =
        (2 * π * I * (ξ j : ℂ)) * fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (fourier djw : SchwartzMap R3 ℂ) ξ = fourier (djw : R3 → ℂ) ξ := congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * π ^ 2) * ((ξ j) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * π * |ξ j|) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * π ^ 2) * (|ξ j| ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * π ^ 2) * ((ξ j) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

private lemma kinetic_le_energy_profile (φ ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 3)) (τ : ℝ)
    (hψ : ∀ y, (ψ : _ → ℂ) y = fourierInv (fun ξ =>
      exp ((-(4 * π ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * I) *
        fourier (fun z => ((sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) ξ) y) :
    (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (φ : _ → ℂ) y (single j 1)‖ ^ 2) ≤
      energy (ψ : _ → ℂ) := by
  let R3 := EuclideanSpace ℝ (Fin 3)
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate_sc1 φ hlam x
  have hφ_sc_fn : (fun z : R3 => ((sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) := by
    ext z; exact (hφ_sc z).symm
  let g_hat : R3 → ℂ := fun ξ => exp ((-(4 * π ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ_sc : R3 → ℂ) ξ
  have hg_cont : Continuous g_hat := by
    let Fsc : SchwartzMap R3 ℂ := fourier φ_sc
    have hFsc : ∀ ξ, fourier (φ_sc : R3 → ℂ) ξ = Fsc ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
    have : g_hat = fun ξ => exp ((-(4 * π ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * I) * Fsc ξ := by
      ext ξ; dsimp only [g_hat]; rw [hFsc]
    rw [this]
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fsc.continuous
  have hg_int : Integrable g_hat volume := by
    let Fsc : SchwartzMap R3 ℂ := fourier φ_sc
    have hFsc : ∀ ξ, fourier (φ_sc : R3 → ℂ) ξ = Fsc ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
    refine Fsc.integrable.norm.mono' hg_cont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [g_hat]; rw [hFsc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinv_eq : fourierInv g_hat = (ψ : R3 → ℂ) := by ext z; rw [hψ z, hφ_sc_fn]
  have hF_g_int : Integrable (fourier g_hat) volume := by
    have hfg : fourier g_hat = fun z => (ψ : R3 → ℂ) (-z) := by
      ext z; rw [← hinv_eq, Real.fourier_eq, Real.fourierInv_eq]; congr 1; ext ξ; rw [inner_neg_right]
    rw [hfg]; exact ψ.integrable.comp_neg
  have hF_ψ : ∀ ξ : R3, fourier (ψ : R3 → ℂ) ξ = g_hat ξ := fun ξ => by
    rw [← hinv_eq]; exact hg_int.fourier_fourierInv_eq hF_g_int hg_cont.continuousAt
  have hnorm_F : ∀ ξ : R3, ‖fourier (ψ : R3 → ℂ) ξ‖ = ‖fourier (φ_sc : R3 → ℂ) ξ‖ := fun ξ => by
    rw [hF_ψ ξ]; dsimp only [g_hat]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hgrad_eq : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2 := by
    rw [plancherel_kinetic_eq_sc1 φ_sc, plancherel_kinetic_eq_sc1 ψ]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [hnorm_F ξ])
  have hgrad_sc_eq : ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2 := by
    have hfd_sc : ∀ (y : R3) (j : Fin 3), ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
        lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := fun y j => by
      have hfun : (φ_sc : R3 → ℂ) = fun z => ((sqrt lam : ℝ) : ℂ) * φ (lam • (z - x)) := funext hφ_sc
      have haff : HasFDerivAt (fun z : R3 => lam • (z - x)) (lam • ContinuousLinearMap.id ℝ R3) y := by
        have h1 : (fun z : R3 => lam • (z - x)) = fun z => (lam • ContinuousLinearMap.id ℝ R3) z + -(lam • x) := by
          ext z; simp [sub_eq_add_neg]
        rw [h1]; exact (lam • ContinuousLinearMap.id ℝ R3).hasFDerivAt.add_const _
      have hcomp : HasFDerivAt (φ_sc : R3 → ℂ)
          ((((sqrt lam : ℝ) : ℂ) • (fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)))).comp (lam • ContinuousLinearMap.id ℝ R3)) y := by
        rw [hfun]; exact (φ.differentiableAt.hasFDerivAt.comp y haff).const_mul ((sqrt lam : ℝ) : ℂ)
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg lam),
        abs_of_pos hlam, mul_pow]
      have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      calc lam ^ 2 * (Real.sqrt lam ^ 2 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2)
          = lam ^ 2 * (lam * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2) := by rw [hsq]
        _ = lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := by ring
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [hfd_sc _ j, integral_const_mul]
    have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
      (fun y : R3 => ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2) x
    rw [← hshift]; simp_rw [add_sub_cancel_right]
    rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
      (f := fun z : R3 => ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖ ^ 2) lam (hR := hlam.le),
      finrank_R3_sc1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]
  rw [← hgrad_sc_eq, hgrad_eq]
  have hdj_int : ∀ j : Fin 3, Integrable (fun y : R3 => ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)).memLp 2 volume).norm.integrable_sq
  have hE_int : Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (ψ : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6) volume :=
    ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
      (((ψ.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)
  rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
  exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _) hE_int
    fun y => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) y‖ ^ 6 by positivity]

/-- Global smooth spatially-Schwartz Cauchy existence and shifted local uniqueness under a subcritical `L^10` bound. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  (∀ e M_e : ℝ, 0 ≤ M_e →
    (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, energy (s.u 0) ≤ e → L10_local l s.u ≤ M_e) →
    ∀ φ : S, energy φ ≤ e →
      ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (uncurry v) ∧ (∀ y, v 0 y = φ y) ∧
        (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y)) ∧
  (∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → ∀ (τ₁ τ₂ : ℝ) (s₁ : LocalSchwartzSolution l₁) (s₂ : LocalSchwartzSolution l₂),
    ∀ t₀ : ℝ, t₀ - τ₁ ∈ Icc (-l₁) l₁ → t₀ - τ₂ ∈ Icc (-l₂) l₂ → (∀ y : R3, s₁.u (t₀ - τ₁) y = s₂.u (t₀ - τ₂) y) →
    ∀ t : ℝ, t - τ₁ ∈ Icc (-l₁) l₁ → t - τ₂ ∈ Icc (-l₂) l₂ → ∀ y : R3, s₁.u (t - τ₁) y = s₂.u (t - τ₂) y)

/-- Global smooth spatially-Schwartz wave operator existence given local energy conservation, shifted uniqueness, and global Cauchy existence. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
  (∀ l₁ l₂ : ℝ, 0 < l₁ → 0 < l₂ → ∀ (τ₁ τ₂ : ℝ) (s₁ : LocalSchwartzSolution l₁) (s₂ : LocalSchwartzSolution l₂),
    ∀ t₀ : ℝ, t₀ - τ₁ ∈ Icc (-l₁) l₁ → t₀ - τ₂ ∈ Icc (-l₂) l₂ → (∀ y : R3, s₁.u (t₀ - τ₁) y = s₂.u (t₀ - τ₂) y) →
    ∀ t : ℝ, t - τ₁ ∈ Icc (-l₁) l₁ → t - τ₂ ∈ Icc (-l₂) l₂ → ∀ y : R3, s₁.u (t - τ₁) y = s₂.u (t - τ₂) y) →
  ∀ e : ℝ,
    (∀ φ : S, energy φ ≤ e →
      ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (uncurry v) ∧ (∀ y, v 0 y = φ y) ∧
        (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y)) →
    ∀ φ : S, ∀ E_v : ℝ, E_v ≤ e →
      (1 / 2) * (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) ≤ E_v →
      ∀ sgn : Int, (sgn = 1 ∨ sgn = -1) →
        ∃ v : ℝ → R3 → ℂ, ContDiff ℝ ∞ (uncurry v) ∧
          (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧
          (∀ t, energy (v t) ≤ E_v) ∧
          (sgn = 1 → ∀ ε > (0 : ℝ), ∃ T, ∀ t ≤ -T, energy (fun z => v t z - U t φ z) ≤ ε) ∧
          (sgn = -1 → ∀ ε > (0 : ℝ), ∃ T, ∀ t ≥ T, energy (fun z => v t z - U t φ z) ≤ ε)

/-- A priori energy, `C0H1`, global `L^10`, small-energy, and `L^{10/3}` gradient bounds from local Schwartz restrictions. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let μ := (volume : Measure ℝ).prod (volume : Measure R3); let ofR := ENNReal.ofReal
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
  (∀ (φ : S) (t : ℝ), ∃ ψ : S, ∀ z : R3, (ψ : R3 → ℂ) z = U t (φ : R3 → ℂ) z) →
  (∀ f : S, ∫⁻ x : R3, ofR (‖(f : R3 → ℂ) x‖ ^ 10) ≤ ofR (20 ^ 10) *
    ∑ j : Fin 3, (∫⁻ x : R3, ofR (‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ)) →
  ∀ C_f > (0 : ℝ), (∀ f : S, ∫⁻ s : ℝ, ∫⁻ y : R3, ofR (‖U s (f : R3 → ℂ) y‖ ^ 10) ≤ ofR (C_f * (energy (f : R3 → ℂ)) ^ 5)) →
  ∃ ε_s > (0 : ℝ), ∃ C_s > (0 : ℝ), ∀ M_e : ℝ, 0 ≤ M_e → ∀ v : ℝ → R3 → ℂ,
    ContDiff ℝ ∞ (uncurry v) →
    (∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, (∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧ L10_local l s.u ≤ M_e) →
    (∀ t : ℝ, ∃ g : S, v t = g) ∧
    (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y) ∧
    (∀ t y, I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
    (∀ t, energy (v t) ≤ energy (v 0)) ∧
    (∫⁻ p, ofR (‖v p.1 p.2‖ ^ 10) ∂μ ≤ ofR M_e) ∧
    (energy (v 0) ≤ ε_s → ∫⁻ p, ofR (‖v p.1 p.2‖ ^ 10) ∂μ ≤ ofR (C_s * (energy (v 0)) ^ 5)) ∧
    (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p, ofR (‖fderiv ℝ (v p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂μ ≤ ofR M)

/-- Free `L^10` Strichartz energy bound, Schwartz preservation, local energy conservation, and 3D `W^{1,30/13} ↪ L^{10}` Sobolev. -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  (∃ C_f > (0 : ℝ), ∀ f : S,
    (∫ s : ℝ, ∫ y : R3, ‖U s (f : R3 → ℂ) y‖ ^ 10 ≤ C_f * (energy (f : R3 → ℂ)) ^ 5) ∧
    (∫⁻ s : ℝ, ∫⁻ y : R3, ofR (‖U s (f : R3 → ℂ) y‖ ^ 10) ≤ ofR (C_f * (energy (f : R3 → ℂ)) ^ 5))) ∧
  (∀ (φ : S) (t : ℝ), ∃ ψ : S, ∀ z : R3, (ψ : R3 → ℂ) z = U t (φ : R3 → ℂ) z) ∧
  (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) ∧
  (∀ f : S, ∫⁻ x : R3, ofR (‖(f : R3 → ℂ) x‖ ^ 10) ≤ ofR (20 ^ 10) *
    ∑ j : Fin 3, (∫⁻ x : R3, ofR (‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ))

section Main
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4.H1 := by
  intro ⟨h1, huniq⟩ h2 h3 h4 e M_e hMe hsub
  obtain ⟨⟨C_f, hCf, hfree_both⟩, hUschw, hEcons, hSob10⟩ := h4
  have hfree : ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ,
      ∫ s : ℝ, ∫ y : EuclideanSpace ℝ (Fin 3),
        ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (f : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) y‖ ^ 10 ≤
        C_f * (energy (f : EuclideanSpace ℝ (Fin 3) → ℂ)) ^ 5 := fun f => (hfree_both f).1
  obtain ⟨ε₁, hε₁, C₁, hC₁, hapr⟩ := h3 hEcons hUschw hSob10 C_f hCf (fun f => (hfree_both f).2)
  have hε₂ : 0 < ε₁ := hε₁
  have hC₂ : 0 < C₁ := hC₁
  set ε₂ : ℝ := ε₁
  set C₂ : ℝ := C₁
  have hcauchy : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, energy φ ≤ e →
      ∃ v : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ (uncurry v) ∧ (∀ t : ℝ, ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, v t = g) ∧
        (∃ w : C(ℝ, EuclideanSpace ℝ (Fin 3) →₂[volume] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y) ∧
        (∀ t y, I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
        (∀ t, energy (v t) ≤ energy φ) ∧
        (∫⁻ p, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal M_e) ∧
        (energy φ ≤ ε₁ → ∫⁻ p, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal (C₁ * (energy φ) ^ 5)) ∧
        (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p, ENNReal.ofReal (‖fderiv ℝ (v p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal M) ∧
        (∀ y, v 0 y = φ y) := fun φ hφE => by
    obtain ⟨v, hsm, hv0, hloc⟩ := h1 e M_e hMe hsub φ hφE
    have hv0_fun : v 0 = (φ : EuclideanSpace ℝ (Fin 3) → ℂ) := funext hv0
    have hloc_Me : ∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l,
        (∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧ L10_local l s.u ≤ M_e := fun l hl => by
      obtain ⟨s, hs⟩ := hloc l hl
      have hs0 : s.u 0 = (φ : EuclideanSpace ℝ (Fin 3) → ℂ) := by
        ext y; rw [hs 0 ⟨by linarith, by linarith⟩ y, hv0 y]
      exact ⟨s, hs, hsub l hl s (by rw [hs0]; exact hφE)⟩
    obtain ⟨hschw, hC0, hpde, hE, hL10, hsmall, hgrad⟩ := hapr M_e hMe v hsm hloc_Me
    rw [hv0_fun] at hE hsmall
    exact ⟨v, hsm, hschw, hC0, hpde, hE, hL10, hsmall, hgrad, hv0⟩
  have hwave : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, ∀ E_v : ℝ, E_v ≤ e →
      (1 / 2) * (∑ j : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℂ) y (single j 1)‖ ^ 2) ≤ E_v →
      ∀ sgn : Int, (sgn = 1 ∨ sgn = -1) →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ (uncurry v) ∧ (∀ t : ℝ, ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ, v t = g) ∧
          (∃ w : C(ℝ, EuclideanSpace ℝ (Fin 3) →₂[volume] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (v t) y = w t y) ∧
          (∀ t y, I * deriv (fun s => v s y) t + Δ (v t) y = ((‖v t y‖ ^ 4 : ℝ) : ℂ) * v t y) ∧
          (∀ t, energy (v t) ≤ E_v) ∧
          (∫⁻ p, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal M_e) ∧
          (E_v ≤ ε₂ → ∫⁻ p, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal (C₂ * E_v ^ 5)) ∧
          (∃ M : ℝ, ∑ k : Fin 3, ∫⁻ p, ENNReal.ofReal (‖fderiv ℝ (v p.1) p.2 (single k 1)‖ ^ (10 / 3 : ℝ)) ∂((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal M) ∧
          (sgn = 1 → ∀ ε > 0, ∃ T, ∀ t ≤ -T, energy (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤ ε ∧
            ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε) ∧
          (sgn = -1 → ∀ ε > 0, ∃ T, ∀ t ≥ T, energy (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤ ε ∧
            ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε) := by
    intro φ E_v hEv hkin sgn hsgn
    obtain ⟨v, hsm, hloc, hEv_bd, hsc1, hsc2⟩ := h2 hEcons huniq e (h1 e M_e hMe hsub) φ E_v hEv hkin sgn hsgn
    have hloc_Me : ∀ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l,
        (∀ t ∈ Icc (-l) l, ∀ y, s.u t y = v t y) ∧ L10_local l s.u ≤ M_e := fun l hl => by
      obtain ⟨s, hs⟩ := hloc l hl
      have hs0 : s.u 0 = v 0 := funext fun y => hs 0 ⟨by linarith, by linarith⟩ y
      exact ⟨s, hs, hsub l hl s (by rw [hs0]; exact (hEv_bd 0).trans hEv)⟩
    obtain ⟨hschw, hC0, hpde, _hE, hL10, hsmall, hgrad⟩ := hapr M_e hMe v hsm hloc_Me
    have hsmall_Ev : E_v ≤ ε₂ →
        ∫⁻ p, ENNReal.ofReal (‖v p.1 p.2‖ ^ 10) ∂((volume : Measure ℝ).prod volume) ≤
          ENNReal.ofReal (C₂ * E_v ^ 5) := fun hEv_le => by
      have h0_nn : 0 ≤ energy (v 0) := by
        unfold energy
        exact integral_nonneg fun _ => add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      have h0_le : energy (v 0) ≤ E_v := hEv_bd 0
      refine (hsmall (h0_le.trans hEv_le)).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0_nn h0_le 5) hC₂.le
    have hscat_L10 : ∀ (t ε : ℝ), 0 < ε →
        energy (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤
          min ε ((ε / C_f) ^ (1 / 5 : ℝ)) →
        energy (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤ ε ∧
        ∫ s : ℝ, ∫ y : EuclideanSpace ℝ (Fin 3),
          ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) *
            fourier (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε := by
      intro t ε hε hle
      refine ⟨hle.trans (min_le_left _ _), ?_⟩
      obtain ⟨g, hg⟩ := hschw t
      obtain ⟨ψ, hψ⟩ := hUschw φ t
      have hdiff : (fun z => v t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) =
          ((g - ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) : EuclideanSpace ℝ (Fin 3) → ℂ) := by
        ext z; change v t z - _ = g z - ψ z; rw [hg, hψ z]
      rw [hdiff] at hle ⊢
      have hnn : 0 ≤ energy ((g - ψ : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ) : EuclideanSpace ℝ (Fin 3) → ℂ) := by
        unfold energy
        exact integral_nonneg fun _ => add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
      have hp := pow_le_pow_left₀ hnn (hle.trans (min_le_right _ _)) 5
      rw [← Real.rpow_natCast ((ε / C_f) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      have hm := (hfree (g - ψ)).trans (mul_le_mul_of_nonneg_left hp hCf.le)
      rwa [mul_div_cancel₀ _ hCf.ne'] at hm
    refine ⟨v, hsm, hschw, hC0, hpde, hEv_bd, hL10, hsmall_Ev, hgrad, ?_, ?_⟩
    · intro h1s ε hε
      obtain ⟨T, hT⟩ := hsc1 h1s (min ε ((ε / C_f) ^ (1 / 5 : ℝ))) (lt_min hε (by positivity))
      exact ⟨T, fun t ht => hscat_L10 t ε hε (hT t ht)⟩
    · intro h2s ε hε
      obtain ⟨T, hT⟩ := hsc2 h2s (min ε ((ε / C_f) ^ (1 / 5 : ℝ))) (lt_min hε (by positivity))
      exact ⟨T, fun t ht => hscat_L10 t ε hε (hT t ht)⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max C₁ C₂, lt_max_of_lt_left hC₁, ?_⟩
  intro φ E_v hEv lam hlam x τ ψ hψ hEψ sgn hsgn0
  have hEψ_nn : 0 ≤ energy (ψ : _ → ℂ) :=
    integral_nonneg fun _ => add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hEv_nn : 0 ≤ E_v := hEψ_nn.trans hEψ
  by_cases h0 : sgn = 0
  · subst h0
    have hτ0 : τ = 0 := hsgn0 rfl
    obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate_sc1 φ hlam x
    have hψ_eq_sc : (ψ : _ → ℂ) = (φ_sc : _ → ℂ) := by
      ext y; rw [hψ y, hτ0]; dsimp only
      have hfun : (fun ξ : EuclideanSpace ℝ (Fin 3) =>
          exp ((-(4 * π ^ 2 * (-0) * ‖ξ‖ ^ 2) : ℝ) * I) *
            fourier (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) ξ) =
          (fourier φ_sc : SchwartzMap _ ℂ) := by
        ext ξ
        simp only [neg_zero, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
        have hfn : (fun z : EuclideanSpace ℝ (Fin 3) => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : _ → ℂ) :=
          funext fun z => (hφ_sc z).symm
        rw [hfn]; exact (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
      rw [hfun, ← congrFun (SchwartzMap.fourierInv_coe (fourier φ_sc)) y, FourierPair.fourierInv_fourier_eq φ_sc]
    have hEφ_eq : energy (φ : _ → ℂ) = energy (ψ : _ → ℂ) := by
      rw [hψ_eq_sc, energy_rescale_translate_eq φ φ_sc hlam x hφ_sc]
    have hEφ_le : energy (φ : _ → ℂ) ≤ E_v := hEφ_eq.le.trans hEψ
    have hEφ_nn : 0 ≤ energy (φ : _ → ℂ) := by rw [hEφ_eq]; exact hEψ_nn
    obtain ⟨v, hv_cd, hv_s, hv_c0, hv_pde, hv_E, hv_M, hv_sm, hv_g, hv_0⟩ := hcauchy φ (hEφ_le.trans hEv)
    refine ⟨v, hv_cd, hv_s, hv_c0, hv_pde, fun t => (hv_E t).trans hEφ_le, hv_M, ?_, hv_g, fun _ => hv_0,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    intro hsm
    have h1 := hv_sm (hEφ_le.trans (hsm.trans (min_le_left _ _)))
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C₁ * (energy (φ : _ → ℂ)) ^ 5 ≤ max C₁ C₂ * (energy (φ : _ → ℂ)) ^ 5 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hEφ_nn 5)
      _ ≤ max C₁ C₂ * E_v ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEφ_nn hEφ_le 5) (by positivity)
  · by_cases h11 : sgn = 1 ∨ sgn = -1
    · have hkin : (1 / 2 : ℝ) * (∑ j : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3),
          ‖fderiv ℝ (φ : _ → ℂ) y (single j 1)‖ ^ 2) ≤ E_v :=
        (kinetic_le_energy_profile φ ψ hlam x τ hψ).trans hEψ
      obtain ⟨v, hv_cd, hv_s, hv_c0, hv_pde, hv_E, hv_M, hv_sm, hv_g, hv_pos, hv_neg⟩ := hwave φ E_v hEv hkin sgn h11
      refine ⟨v, hv_cd, hv_s, hv_c0, hv_pde, hv_E, hv_M, ?_, hv_g, fun h => absurd h h0, hv_pos, hv_neg⟩
      intro hsm
      have h1 := hv_sm (hsm.trans (min_le_right _ _))
      exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hEv_nn 5)))
    · push Not at h11
      refine ⟨fun _ _ => (0 : ℂ), contDiff_const, fun _ => ⟨0, rfl⟩,
        ⟨ContinuousMap.const _ 0, fun _ => by filter_upwards with y; simp [fderiv_const]⟩,
        fun t y => ?_, fun _ => ?_, ?_, ?_, ?_,
        fun h => absurd h h0, fun h => absurd h h11.1, fun h => absurd h h11.2⟩
      · rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun _ => (0 : ℂ))
          (EuclideanSpace.basisFun (Fin 3) ℝ)]
        simp [deriv_const, iteratedFDeriv_const_of_ne]
      · unfold energy; simpa [fderiv_const] using hEv_nn
      · simp only [norm_zero, zero_pow (by norm_num : 10 ≠ 0), ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
      · intro _; simp only [norm_zero, zero_pow (by norm_num : 10 ≠ 0), ENNReal.ofReal_zero, lintegral_zero]; exact zero_le
      · refine ⟨0, ?_⟩
        simp [fderiv_const, Real.zero_rpow (by norm_num : (10 / 3 : ℝ) ≠ 0)]

end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H1_R1
