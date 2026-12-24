import OMAStatements.S_mo_495502
import Mathlib

open Real MeasureTheory Filter Set OMA.S_mo_495502

private lemma integral_exp_neg_mul_sq {lam : ℝ} (hlam : lam ≠ 0) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t * lam ^ 2)) = (lam ^ 2)⁻¹ := by
  have ha : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have heq : (fun t : ℝ => Real.exp (-t * lam ^ 2)) = fun t => Real.exp (-(lam ^ 2) * t) := by
    funext t; ring_nf
  rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma integrableOn_exp_neg_mul_sq {lam : ℝ} (hlam : lam ≠ 0) :
    IntegrableOn (fun t : ℝ => Real.exp (-t * lam ^ 2)) (Ioi 0) volume := by
  have ha : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have heq : (fun t : ℝ => Real.exp (-t * lam ^ 2)) = fun t => Real.exp (-(lam ^ 2) * t) := by
    funext t; ring_nf
  rw [heq]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

-- Glasser / Cauchy-Schlömilch identity: ∫₀^∞ exp(-(α s - β / s)²) ds = √π / (2 α).
private lemma glasser_integral {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((α * s - β / s) ^ 2))) = Real.sqrt Real.pi / (2 * α) ∧
    IntegrableOn (fun s : ℝ => Real.exp (-((α * s - β / s) ^ 2))) (Ioi 0) volume := by
  let g : ℝ → ℝ := fun s => Real.exp (-((α * s - β / s) ^ 2))
  let w : ℝ → ℝ := fun s => α * s - β / s
  have hwd : ∀ s : ℝ, s ≠ 0 → HasDerivAt w (α + β / s ^ 2) s := fun s hs => by
    have h1 : HasDerivAt (fun t : ℝ => α * t) α s :=
      ((hasDerivAt_id' s).const_mul α).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => β / t) (-(β / s ^ 2)) s := by
      have hi := (hasDerivAt_inv hs).const_mul β
      refine (hi.congr_deriv (by field_simp [hs])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => div_eq_mul_inv β t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hw_pos_deriv : ∀ s ∈ Ioi (0 : ℝ), 0 < α + β / s ^ 2 := fun s hs => by
    have hs' : 0 < s := hs; positivity
  have hw_inj : InjOn w (Ioi 0) := by
    have hsm : StrictMonoOn w (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun s hs => (hwd s (show 0 < s from hs).ne').continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Ioi] at hs
          rw [(hwd s (show 0 < s from hs).ne').deriv]
          exact hw_pos_deriv s hs)
    exact hsm.injOn
  have hw_img : w '' Ioi (0 : ℝ) = univ := by
    refine eq_univ_iff_forall.mpr fun y => ?_
    have hdisc : 0 < y ^ 2 + 4 * α * β := by positivity
    let s := (y + Real.sqrt (y ^ 2 + 4 * α * β)) / (2 * α)
    have hsq_gt : |y| < Real.sqrt (y ^ 2 + 4 * α * β) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [mul_pos hα hβ])
    have hspos : 0 < s := div_pos (by linarith [neg_abs_le y]) (by positivity)
    refine ⟨s, hspos, ?_⟩
    have hquad : α * s ^ 2 - y * s - β = 0 := by
      have hsr : Real.sqrt (y ^ 2 + 4 * α * β) ^ 2 = y ^ 2 + 4 * α * β := Real.sq_sqrt hdisc.le
      dsimp only [s]
      field_simp [hα.ne']
      ring_nf at hsr ⊢
      linarith [hsr]
    have hsne : s ≠ 0 := hspos.ne'
    dsimp only [w]
    field_simp [hsne]
    exact by nlinarith
  have hchg : (∫ s in Ioi (0 : ℝ), (α + β / s ^ 2) * g s) = Real.sqrt Real.pi := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := w)
      (f' := fun s => α + β / s ^ 2) measurableSet_Ioi
      (fun s hs => (hwd s (show 0 < s from hs).ne').hasDerivWithinAt) hw_inj
      (fun u => Real.exp (-(u ^ 2)))
    rw [hw_img, setIntegral_univ,
        show (fun u : ℝ => Real.exp (-(u ^ 2))) = fun u : ℝ => Real.exp (-(1 : ℝ) * u ^ 2) by
          funext u; ring_nf,
        integral_gaussian 1] at h
    simp only [div_one] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [abs_of_pos (hw_pos_deriv s hs), smul_eq_mul]
  let φ : ℝ → ℝ := fun u => β / (α * u)
  have hφd : ∀ u : ℝ, u ≠ 0 → HasDerivAt φ (-(β / (α * u ^ 2))) u := fun u hu => by
    have hm : HasDerivAt (fun t : ℝ => α * t) α u :=
      ((hasDerivAt_id' u).const_mul α).congr_deriv (by ring)
    have h1 := (hm.inv (mul_ne_zero hα.ne' hu)).const_mul β
    have h2 : HasDerivAt (fun t : ℝ => β * (α * t)⁻¹) (-(β / (α * u ^ 2))) u :=
      h1.congr_deriv (by field_simp [hα.ne', hu])
    simpa only [φ, div_eq_mul_inv] using h2
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : α * u₁ ≠ 0 := mul_ne_zero hα.ne' (show 0 < u₁ from hu₁).ne'
    have h2 : α * u₂ ≠ 0 := mul_ne_zero hα.ne' (show 0 < u₂ from hu₂).ne'
    dsimp only [φ] at heq
    field_simp [h1, h2] at heq
    exact inv_injective (by simpa only [one_div] using heq)
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi 0 := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; have hu' : 0 < u := hu; exact div_pos hβ (mul_pos hα hu')
    · intro hy; have hy' : 0 < y := hy; refine ⟨β / (α * y), div_pos hβ (mul_pos hα hy'), ?_⟩
      dsimp only [φ]; field_simp [hα.ne', hβ.ne', hy'.ne']
  have hg_sym : ∀ u : ℝ, u ≠ 0 → g (φ u) = g u := fun u hu => by
    dsimp only [g, φ]
    congr 1; congr 1
    have hval : α * (β / (α * u)) - β / (β / (α * u)) = -(α * u - β / u) := by
      field_simp [hα.ne', hβ.ne', hu]; ring
    rw [hval, neg_sq]
  have hswap : (∫ s in Ioi (0 : ℝ), g s) =
      ∫ u in Ioi (0 : ℝ), (β / (α * u ^ 2)) * g u := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) (f := φ)
      (f' := fun u => -(β / (α * u ^ 2))) measurableSet_Ioi
      (fun u hu => (hφd u (show 0 < u from hu).ne').hasDerivWithinAt) hφ_inj g
    rw [hφ_img] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [abs_neg, abs_of_pos (by positivity : 0 < β / (α * u ^ 2)), smul_eq_mul, hg_sym u hu'.ne']
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    have hdom : IntegrableOn (fun s : ℝ => Real.exp (2 * α * β) * Real.exp (-(α ^ 2) * s ^ 2))
        (Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (sq_pos_of_pos hα)).const_mul _).integrableOn
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc1 : ContinuousOn (fun s : ℝ => α * s) (Ioi 0) :=
        continuousOn_const.mul continuousOn_id
      have hc2 : ContinuousOn (fun s : ℝ => β / s) (Ioi 0) :=
        continuousOn_const.div continuousOn_id fun s hs => (show (0 : ℝ) < s from hs).ne'
      exact Real.continuous_exp.comp_continuousOn (((hc1.sub hc2).pow 2).neg)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hspos : 0 < s := hs
      have hnn : 0 ≤ (β / s) ^ 2 := sq_nonneg _
      have hsq : (α * s - β / s) ^ 2 = α ^ 2 * s ^ 2 - 2 * α * β + (β / s) ^ 2 := by
        field_simp [hspos.ne']; ring
      linarith
  have hg_swap_int : IntegrableOn (fun u : ℝ => (β / (α * u ^ 2)) * g u) (Ioi 0) volume := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu => (hφd u (show 0 < u from hu).ne').hasDerivWithinAt) hφ_inj (f := φ) (g := g)).mp
      (by rwa [hφ_img])
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only
    have hu' : 0 < u := hu
    rw [abs_neg, abs_of_pos (by positivity : 0 < β / (α * u ^ 2)), smul_eq_mul, hg_sym u hu'.ne']
  have hsum_eq : (∫ s in Ioi (0 : ℝ), (α + β / s ^ 2) * g s) =
      2 * α * ∫ s in Ioi (0 : ℝ), g s := by
    have hlin : (fun s : ℝ => (α + β / s ^ 2) * g s) =
        fun s : ℝ => α * g s + α * ((β / (α * s ^ 2)) * g s) := by
      funext s; field_simp [hα.ne']
    rw [hlin, integral_add (hg_int.const_mul α) (hg_swap_int.const_mul α),
        integral_const_mul, integral_const_mul, ← hswap]
    ring
  refine ⟨?_, hg_int⟩
  have h1 : 2 * α * ∫ s in Ioi (0 : ℝ), g s = Real.sqrt Real.pi := by rw [← hsum_eq, hchg]
  change ∫ s in Ioi (0 : ℝ), g s = _
  rw [eq_div_iff (by positivity : 2 * α ≠ 0)]
  linarith

private lemma heat_green_integrals {m x : ℝ} (hm : 0 < m) (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), heatKernel1D m x t) = Real.exp (-m * |x|) / (2 * m) ∧
    (∫ t in Ioi (0 : ℝ), (-x / (2 * t)) * heatKernel1D m x t) =
      -(if 0 < x then (1 : ℝ) else -1) * (Real.exp (-m * |x|) / 2) := by
  let α : ℝ := m
  let β : ℝ := |x| / 2
  have hα : 0 < α := hm
  have hβ : 0 < β := div_pos (abs_pos.mpr hx) two_pos
  have hgl := glasser_integral hα hβ
  have hsq_img : (fun s : ℝ => s ^ 2) '' Ioi (0 : ℝ) = Ioi 0 := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩; exact sq_pos_of_pos (show 0 < s from hs)
    · intro ht; exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
  have hsq_inj : InjOn (fun s : ℝ => s ^ 2) (Ioi 0) :=
    fun s₁ hs₁ s₂ hs₂ h => by nlinarith [show 0 < s₁ from hs₁, show 0 < s₂ from hs₂]
  have hsq_d : ∀ s : ℝ, HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := fun s =>
    ((hasDerivAt_id' s).pow 2).congr_deriv (by push_cast; ring)
  have hexp_rw : ∀ s : ℝ, s ≠ 0 →
      Real.exp (-(x ^ 2) / (4 * s ^ 2) - m ^ 2 * s ^ 2) =
        Real.exp (-m * |x|) * Real.exp (-((α * s - β / s) ^ 2)) := fun s hs => by
    rw [← Real.exp_add]
    congr 1
    dsimp only [α, β]
    have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
    field_simp [hs]
    nlinarith
  have hrpow_rw : ∀ s : ℝ, 0 < s → (4 * Real.pi * s ^ 2) ^ (-(1 / 2 : ℝ)) =
      1 / (2 * Real.sqrt Real.pi * s) := fun s hs => by
    have hpos : 0 < 4 * Real.pi * s ^ 2 := by positivity
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
        show 4 * Real.pi * s ^ 2 = (2 * s) ^ 2 * Real.pi by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    field_simp [hs.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  constructor
  · have hchg := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
      (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s) measurableSet_Ioi
      (fun s _ => (hsq_d s).hasDerivWithinAt) hsq_inj (heatKernel1D m x)
    rw [hsq_img] at hchg
    rw [hchg]
    have hcongr : (∫ s in Ioi (0 : ℝ), |2 * s| • heatKernel1D m x (s ^ 2)) =
        ∫ s in Ioi (0 : ℝ),
          (Real.exp (-m * |x|) / Real.sqrt Real.pi) * Real.exp (-((α * s - β / s) ^ 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hspos : 0 < s := hs
      rw [abs_of_pos (by positivity : 0 < 2 * s), smul_eq_mul, heatKernel1D,
          hrpow_rw s hspos, hexp_rw s hspos.ne']
      field_simp [hspos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hcongr, integral_const_mul, hgl.1]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [α]
    field_simp [hpi, hm.ne']
  · have hchg := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
      (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s) measurableSet_Ioi
      (fun s _ => (hsq_d s).hasDerivWithinAt) hsq_inj
      (fun t => (-x / (2 * t)) * heatKernel1D m x t)
    rw [hsq_img] at hchg
    rw [hchg]
    let c : ℝ := -(if 0 < x then (1 : ℝ) else -1)
    have hx_eq : -x = c * |x| := by
      dsimp only [c]
      split_ifs with hp
      · rw [abs_of_pos hp]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hx)]; ring
    have hcongr : (∫ s in Ioi (0 : ℝ),
          |2 * s| • ((-x / (2 * s ^ 2)) * heatKernel1D m x (s ^ 2))) =
        ∫ s in Ioi (0 : ℝ),
          (c * Real.exp (-m * |x|) / Real.sqrt Real.pi) *
            ((β / s ^ 2) * Real.exp (-((α * s - β / s) ^ 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hspos : 0 < s := hs
      rw [abs_of_pos (by positivity : 0 < 2 * s), smul_eq_mul, heatKernel1D,
          hrpow_rw s hspos, hexp_rw s hspos.ne', hx_eq]
      dsimp only [β]
      field_simp [hspos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
    rw [hcongr, integral_const_mul]
    -- Compute ∫₀^∞ (β / s²) exp(-(α s - β/s)²) ds = α * J = √π / 2 by s = β/(α u)
    let g : ℝ → ℝ := fun s => Real.exp (-((α * s - β / s) ^ 2))
    let φ : ℝ → ℝ := fun u => β / (α * u)
    have hφd : ∀ u : ℝ, u ≠ 0 → HasDerivAt φ (-(β / (α * u ^ 2))) u := fun u hu => by
      have hm1 : HasDerivAt (fun t : ℝ => α * t) α u :=
        ((hasDerivAt_id' u).const_mul α).congr_deriv (by ring)
      have h1 := (hm1.inv (mul_ne_zero hα.ne' hu)).const_mul β
      have h2 : HasDerivAt (fun t : ℝ => β * (α * t)⁻¹) (-(β / (α * u ^ 2))) u :=
        h1.congr_deriv (by field_simp [hα.ne', hu])
      simpa only [φ, div_eq_mul_inv] using h2
    have hφ_inj : InjOn φ (Ioi 0) := fun u₁ hu₁ u₂ hu₂ heq => by
      dsimp only [φ] at heq
      field_simp [mul_ne_zero hα.ne' (show 0 < u₁ from hu₁).ne',
                  mul_ne_zero hα.ne' (show 0 < u₂ from hu₂).ne'] at heq
      exact inv_injective (by simpa only [one_div] using heq)
    have hφ_img : φ '' Ioi (0 : ℝ) = Ioi 0 := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; have hu' : 0 < u := hu; exact div_pos hβ (mul_pos hα hu')
      · intro hy; have hy' : 0 < y := hy; refine ⟨β / (α * y), div_pos hβ (mul_pos hα hy'), ?_⟩
        dsimp only [φ]; field_simp [hα.ne', hβ.ne', hy'.ne']
    have hswap := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
      (f := φ) (f' := fun u => -(β / (α * u ^ 2))) measurableSet_Ioi
      (fun u hu => (hφd u (show 0 < u from hu).ne').hasDerivWithinAt) hφ_inj g
    rw [hφ_img] at hswap
    have hI2 : (∫ s in Ioi (0 : ℝ), (β / s ^ 2) * g s) = Real.sqrt Real.pi / 2 := by
      have hαI : α * (∫ u in Ioi (0 : ℝ), (β / (α * u ^ 2)) * g u) =
          ∫ u in Ioi (0 : ℝ), (β / u ^ 2) * g u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by field_simp [hα.ne']
      have h1 : (∫ u in Ioi (0 : ℝ), (β / (α * u ^ 2)) * g u) = ∫ s in Ioi (0 : ℝ), g s := by
        rw [hswap]
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu' : 0 < u := hu
        rw [abs_neg, abs_of_pos (by positivity : 0 < β / (α * u ^ 2)), smul_eq_mul]
        dsimp only [g, φ]; congr 1; congr 1
        have : α * (β / (α * u)) - β / (β / (α * u)) = -(α * u - β / u) := by
          field_simp [hα.ne', hβ.ne', hu'.ne']; ring
        rw [this, neg_sq]
      rw [← hαI, h1, hgl.1]
      field_simp [hα.ne']
    rw [show (∫ s in Ioi (0 : ℝ), (β / s ^ 2) * Real.exp (-((α * s - β / s) ^ 2))) =
        Real.sqrt Real.pi / 2 from hI2]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [c]
    field_simp [hpi]

theorem OMA.solution : type_of% @OMA.S_mo_495502.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n D hDsymm hDunit
    have hH : D.IsHermitian := by
      simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hDsymm
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let lam : Fin n → ℝ := hH.eigenvalues
    have hUtU : U.transpose * U = 1 := by
      have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using h
    have hUUt : U * U.transpose = 1 := by
      have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : D = U * Matrix.diagonal lam * U.transpose := by
      have h := hH.spectral_theorem
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        RCLike.ofReal_real_eq_id, Function.id_comp, id_eq] using h
    have hlam : ∀ k, lam k ≠ 0 := by
      intro k hk
      have hdet : D.det = ∏ i, lam i := by
        rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        have h1 : U.det * U.transpose.det = 1 := by
          rw [← Matrix.det_mul, hUUt, Matrix.det_one]
        calc U.det * (∏ i, lam i) * U.transpose.det
            = (U.det * U.transpose.det) * ∏ i, lam i := by ring
          _ = ∏ i, lam i := by rw [h1, one_mul]
      have h0 : D.det = 0 := by
        rw [hdet]
        exact Finset.prod_eq_zero (Finset.mem_univ k) hk
      exact hDunit.ne_zero h0
    let H (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
      U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose
    have hH_entry : ∀ t i j, H t i j = ∑ k, U i k * U j k * Real.exp (-t * (lam k) ^ 2) := by
      intro t i j
      simp only [H, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hD2 : D * D = U * Matrix.diagonal (fun k => (lam k) ^ 2) * U.transpose := by
      rw [hspec]
      calc (U * Matrix.diagonal lam * U.transpose) * (U * Matrix.diagonal lam * U.transpose)
          = U * Matrix.diagonal lam * (U.transpose * U) * Matrix.diagonal lam * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal lam) * U.transpose := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (lam k) ^ 2) * U.transpose := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; ext a b; simp only [Matrix.diagonal_apply, sq]
    have hDH : ∀ t, D * H t =
        U * Matrix.diagonal (fun k => lam k * Real.exp (-t * (lam k) ^ 2)) * U.transpose := by
      intro t; rw [hspec]
      calc (U * Matrix.diagonal lam * U.transpose) *
            (U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose)
          = U * Matrix.diagonal lam * (U.transpose * U) *
            Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2))) *
            U.transpose := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => lam k * Real.exp (-t * (lam k) ^ 2)) * U.transpose := by
            rw [Matrix.diagonal_mul_diagonal]
    have hDinv : D⁻¹ = U * Matrix.diagonal (fun k => (lam k)⁻¹) * U.transpose := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hspec]
      calc (U * Matrix.diagonal lam * U.transpose) *
            (U * Matrix.diagonal (fun k => (lam k)⁻¹) * U.transpose)
          = U * (Matrix.diagonal lam * (U.transpose * U) * Matrix.diagonal (fun k => (lam k)⁻¹)) *
            U.transpose := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => lam k * (lam k)⁻¹) * U.transpose := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = U * 1 * U.transpose := by
            congr 2; ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · exact mul_inv_cancel₀ (hlam a)
            · rfl
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    have hD2inv : (D * D)⁻¹ = U * Matrix.diagonal (fun k => ((lam k) ^ 2)⁻¹) * U.transpose := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hD2]
      calc (U * Matrix.diagonal (fun k => (lam k) ^ 2) * U.transpose) *
            (U * Matrix.diagonal (fun k => ((lam k) ^ 2)⁻¹) * U.transpose)
          = U * (Matrix.diagonal (fun k => (lam k) ^ 2) * (U.transpose * U) *
              Matrix.diagonal (fun k => ((lam k) ^ 2)⁻¹)) * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (lam k) ^ 2 * ((lam k) ^ 2)⁻¹) * U.transpose := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = U * 1 * U.transpose := by
            congr 2; ext a b; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · exact mul_inv_cancel₀ (pow_ne_zero 2 (hlam a))
            · rfl
        _ = 1 := by rw [Matrix.mul_one, hUUt]
    refine ⟨U, lam, hUtU, hUUt, hspec, hlam, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [H, neg_zero, zero_mul, Real.exp_zero]
      have : Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [this, Matrix.mul_one, hUUt]
    · intro t i j
      have hD2H : D * D * H t =
          U * Matrix.diagonal (fun k => (lam k) ^ 2 * Real.exp (-t * (lam k) ^ 2)) * U.transpose := by
        rw [hD2]
        calc (U * Matrix.diagonal (fun k => (lam k) ^ 2) * U.transpose) *
              (U * Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2)) * U.transpose)
            = U * (Matrix.diagonal (fun k => (lam k) ^ 2) * (U.transpose * U) *
                Matrix.diagonal (fun k => Real.exp (-t * (lam k) ^ 2))) * U.transpose := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun k => (lam k) ^ 2 * Real.exp (-t * (lam k) ^ 2)) * U.transpose := by
              rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have hd : HasDerivAt (fun s => H s i j)
          (∑ k, U i k * U j k * (-(lam k) ^ 2 * Real.exp (-t * (lam k) ^ 2))) t := by
        have : (fun s => H s i j) = fun s => ∑ k, U i k * U j k * Real.exp (-s * (lam k) ^ 2) :=
          funext fun s => hH_entry s i j
        rw [this]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hlin : HasDerivAt (fun s : ℝ => -s * (lam k) ^ 2) (-(lam k) ^ 2) t :=
          ((hasDerivAt_id' t).neg.mul_const ((lam k) ^ 2)).congr_deriv (by ring)
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s * (lam k) ^ 2))
            (-(lam k) ^ 2 * Real.exp (-t * (lam k) ^ 2)) t := by
          simpa only [mul_comm] using hlin.exp
        exact hexp.const_mul (U i k * U j k)
      rw [hd.deriv, hD2H]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    · intro i j
      have heq : (fun t => H t i j) = fun t => ∑ k, U i k * U j k * Real.exp (-t * (lam k) ^ 2) :=
        funext fun t => hH_entry t i j
      rw [heq, integral_finsetSum _ fun k _ => (integrableOn_exp_neg_mul_sq (hlam k)).const_mul _]
      rw [hD2inv]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_exp_neg_mul_sq (hlam k)]; ring
    · intro i j
      have heq : (fun t => (D * H t) i j) =
          fun t => ∑ k, (U i k * U j k * lam k) * Real.exp (-t * (lam k) ^ 2) := by
        funext t; rw [hDH t]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [heq, integral_finsetSum _ fun k _ => (integrableOn_exp_neg_mul_sq (hlam k)).const_mul _]
      rw [hDinv]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_exp_neg_mul_sq (hlam k)]
      have hlk : lam k ≠ 0 := hlam k
      field_simp [hlk]
    · rw [hD2inv, hDinv, hspec]
      calc (U * Matrix.diagonal lam * U.transpose) *
            (U * Matrix.diagonal (fun k => ((lam k) ^ 2)⁻¹) * U.transpose)
          = U * (Matrix.diagonal lam * (U.transpose * U) *
              Matrix.diagonal (fun k => ((lam k) ^ 2)⁻¹)) * U.transpose := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => lam k * ((lam k) ^ 2)⁻¹) * U.transpose := by
            rw [hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = U * Matrix.diagonal (fun k => (lam k)⁻¹) * U.transpose := by
            congr 2; ext a b; simp only [Matrix.diagonal_apply]
            split_ifs with h
            · have ha := hlam a; field_simp [ha]
            · rfl
  · intro lam hlam
    refine ⟨integral_exp_neg_mul_sq hlam, ?_⟩
    rw [integral_const_mul, integral_exp_neg_mul_sq hlam]
    field_simp [hlam]
  · intro m x hm hx
    exact heat_green_integrals hm hx
  · intro m x hm hx
    constructor
    · by_cases hpos : 0 < x
      · have hloc : ∀ y ∈ Ioi (0 : ℝ), ∀ i j : Fin 2, diracGreen1D m y i j =
            (Real.exp (-m * y) / 2) * ![![1, 1], ![-1, -1]] i j := by
          intro y hy i j
          have hy' : 0 < y := hy
          fin_cases i <;> fin_cases j <;>
            simp [diracGreen1D, hy', abs_of_pos hy']
        have hhd : ∀ (i j : Fin 2),
            deriv (fun y => diracGreen1D m y i j) x =
              (-m * Real.exp (-m * x) / 2) * ![![(1 : ℝ), 1], ![-1, -1]] i j := by
          intro i j
          have hev : (fun y => diracGreen1D m y i j) =ᶠ[nhds x]
              fun y => (Real.exp (-m * y) / 2) * ![![1, 1], ![-1, -1]] i j :=
            Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy => hloc y hy i j
          rw [hev.deriv_eq]
          have hlin : HasDerivAt (fun y : ℝ => -m * y) (-m) x :=
            ((hasDerivAt_id' x).const_mul (-m)).congr_deriv (by ring)
          have h1 : HasDerivAt (fun y : ℝ => Real.exp (-m * y) / 2)
              (-m * Real.exp (-m * x) / 2) x :=
            (hlin.exp.div_const 2).congr_deriv (by ring)
          exact (h1.mul_const _).deriv
        ext i j
        have hval := hloc x hpos
        fin_cases i <;> fin_cases j <;>
          (simp only [diracOp1D, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, hhd, hval]; ring)
      · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
        have hloc : ∀ y ∈ Iio (0 : ℝ), ∀ i j : Fin 2, diracGreen1D m y i j =
            (Real.exp (m * y) / 2) * ![![1, -1], ![1, -1]] i j := by
          intro y hy i j
          have hy' : ¬ 0 < y := not_lt.mpr (le_of_lt hy)
          fin_cases i <;> fin_cases j <;>
            simp [diracGreen1D, hy', abs_of_neg (show y < 0 from hy)]
        have hhd : ∀ (i j : Fin 2),
            deriv (fun y => diracGreen1D m y i j) x =
              (m * Real.exp (m * x) / 2) * ![![(1 : ℝ), -1], ![1, -1]] i j := by
          intro i j
          have hev : (fun y => diracGreen1D m y i j) =ᶠ[nhds x]
              fun y => (Real.exp (m * y) / 2) * ![![1, -1], ![1, -1]] i j :=
            Filter.eventually_of_mem (Iio_mem_nhds hneg) fun y hy => hloc y hy i j
          rw [hev.deriv_eq]
          have hlin : HasDerivAt (fun y : ℝ => m * y) m x :=
            ((hasDerivAt_id' x).const_mul m).congr_deriv (by ring)
          have h1 : HasDerivAt (fun y : ℝ => Real.exp (m * y) / 2)
              (m * Real.exp (m * x) / 2) x :=
            (hlin.exp.div_const 2).congr_deriv (by ring)
          exact (h1.mul_const _).deriv
        ext i j
        have hval := hloc x hneg
        fin_cases i <;> fin_cases j <;>
          (simp only [diracOp1D, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply, hhd, hval]; ring)
    · intro i j
      have hbd : |Real.exp (-(m * |x|)) / 2 - 2⁻¹| ≤ |x| * (m / 2) := by
        have h1 : 1 - m * |x| ≤ Real.exp (-(m * |x|)) := by
          linarith [Real.add_one_le_exp (-(m * |x|))]
        have h2 : Real.exp (-(m * |x|)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
        rw [abs_le]; constructor <;> linarith
      have hbd' : |-(Real.exp (-(m * |x|)) / 2) + 2⁻¹| ≤ |x| * (m / 2) := by
        rw [show -(Real.exp (-(m * |x|)) / 2) + 2⁻¹ = -(Real.exp (-(m * |x|)) / 2 - 2⁻¹) by ring,
            abs_neg]
        exact hbd
      by_cases hp : 0 < x <;> fin_cases i <;> fin_cases j <;>
        (simp [diracGreen1D, hp]; try linarith [hbd, hbd'])
  · intro m _
    refine ⟨?_, ?_, ?_⟩
    · have hev : diracGreen1D m =ᶠ[nhdsWithin 0 (Ioi 0)]
          fun x => (Real.exp (-m * x) / 2) • ![![(1 : ℝ), 1], ![-1, -1]] :=
        eventually_of_mem self_mem_nhdsWithin fun x hx => by
          have hx' : 0 < x := hx
          ext i j; fin_cases i <;> fin_cases j <;> simp [diracGreen1D, hx', abs_of_pos hx']
      refine Filter.Tendsto.congr' hev.symm ?_
      change Filter.Tendsto
        (fun x : ℝ => fun i j : Fin 2 => (Real.exp (-m * x) / 2) * (![![(1 : ℝ), 1], ![-1, -1]] i j))
        (nhdsWithin 0 (Ioi 0))
        (nhds (fun i j : Fin 2 => (1 / 2) * (![![(1 : ℝ), 1], ![-1, -1]] i j)))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have hc : Continuous (fun x : ℝ => (Real.exp (-m * x) / 2) * (![![(1 : ℝ), 1], ![-1, -1]] i j)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).div_const 2).mul
          continuous_const
      simpa only [mul_zero, Real.exp_zero] using
        hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    · have hev : diracGreen1D m =ᶠ[nhdsWithin 0 (Iio 0)]
          fun x => (Real.exp (m * x) / 2) • ![![(1 : ℝ), -1], ![1, -1]] :=
        eventually_of_mem self_mem_nhdsWithin fun x hx => by
          have hx' : ¬ 0 < x := not_lt.mpr (le_of_lt hx)
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [diracGreen1D, hx', abs_of_neg (show x < 0 from hx)]
      refine Filter.Tendsto.congr' hev.symm ?_
      change Filter.Tendsto
        (fun x : ℝ => fun i j : Fin 2 => (Real.exp (m * x) / 2) * (![![(1 : ℝ), -1], ![1, -1]] i j))
        (nhdsWithin 0 (Iio 0))
        (nhds (fun i j : Fin 2 => (1 / 2) * (![![(1 : ℝ), -1], ![1, -1]] i j)))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      have hc : Continuous (fun x : ℝ => (Real.exp (m * x) / 2) * (![![(1 : ℝ), -1], ![1, -1]] i j)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).div_const 2).mul
          continuous_const
      simpa only [mul_zero, Real.exp_zero] using
        hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Iio 0))
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro d x hd hx G pG
    have hrpos : 0 < radialNorm x := by
      refine Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_)
      intro h0; apply hx; funext i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (x j))).mp h0.symm i (Finset.mem_univ _))
    have hSpos : ∀ y : Fin d → ℝ, y ≠ 0 → 0 < ∑ j : Fin d, (y j) ^ 2 := fun y hy =>
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => hy <| funext fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (y j))).mp h0.symm i (Finset.mem_univ _))
    have hS_deriv : ∀ (y : Fin d → ℝ) (i : Fin d),
        HasDerivAt (fun s : ℝ => ∑ j : Fin d, (Function.update y i s j) ^ 2) (2 * y i) (y i) := by
      intro y i
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        show HasDerivAt (fun s : ℝ => (Function.update y i s j) ^ 2)
            (if j = i then 2 * y i else 0) (y i) from by
          by_cases hji : j = i
          · subst hji
            have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * y j) (y j) :=
              ((hasDerivAt_id' (y j)).mul (hasDerivAt_id' (y j))).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun s => sq s) |>.congr_deriv (by ring)
            simpa only [Function.update_self, if_true] using hsq
          · simpa only [Function.update_of_ne hji, if_neg hji] using
              hasDerivAt_const (y i) ((y j) ^ 2)
      exact hsum.congr_deriv (by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true])
    have hpd_formula : ∀ (y : Fin d → ℝ) (i : Fin d), y ≠ 0 →
        pG i y = ((2 : ℝ) - (d : ℝ)) * y i * (radialNorm y) ^ (-(d : ℝ)) := by
      intro y i hy
      have hSy : 0 < ∑ j : Fin d, (y j) ^ 2 := hSpos y hy
      have hG_eq : ∀ s : ℝ, G (Function.update y i s) =
          (∑ j : Fin d, (Function.update y i s j) ^ 2) ^ (((2 : ℝ) - (d : ℝ)) / 2) := fun s => by
        dsimp only [G, radialNorm]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        congr 1; ring
      have hpow := (hS_deriv y i).rpow_const (p := ((2 : ℝ) - (d : ℝ)) / 2) (Or.inl (by
        simpa only [Function.update_eq_self] using hSy.ne'))
      have hd_eq : pG i y = (((2 : ℝ) - (d : ℝ)) / 2) *
          (∑ j : Fin d, (y j) ^ 2) ^ (((2 : ℝ) - (d : ℝ)) / 2 - 1) * (2 * y i) := by
        change deriv (fun s => G (Function.update y i s)) (y i) = _
        rw [show (fun s => G (Function.update y i s)) =
            fun s => (∑ j : Fin d, (Function.update y i s j) ^ 2) ^ (((2 : ℝ) - (d : ℝ)) / 2) from
          funext hG_eq]
        exact (hpow.congr_deriv (by rw [Function.update_eq_self]; ring)).deriv
      rw [hd_eq]
      have hrexp : (∑ j : Fin d, (y j) ^ 2) ^ (((2 : ℝ) - (d : ℝ)) / 2 - 1) =
          (radialNorm y) ^ (-(d : ℝ)) := by
        dsimp only [radialNorm]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSy.le]; congr 1; ring
      rw [hrexp]; ring
    refine ⟨fun i => hpd_formula x i hx, ?_, ?_⟩
    · have hp2 : ∀ i : Fin d,
          deriv (fun s : ℝ => pG i (Function.update x i s)) (x i) =
            ((2 : ℝ) - (d : ℝ)) *
              ((radialNorm x) ^ (-(d : ℝ)) -
                (d : ℝ) * (x i) ^ 2 * (radialNorm x) ^ (-(d : ℝ) - 2)) := by
        intro i
        have hopen : IsOpen {y : Fin d → ℝ | y ≠ 0} := isOpen_ne
        have hcont : Continuous (fun s : ℝ => Function.update x i s) := by
          refine continuous_pi fun j => ?_
          by_cases hji : j = i
          · subst hji; simpa only [Function.update_self] using continuous_id'
          · simpa only [Function.update_of_ne hji] using continuous_const
        have hev : (fun s : ℝ => pG i (Function.update x i s)) =ᶠ[nhds (x i)]
            fun s : ℝ => ((2 : ℝ) - (d : ℝ)) * s * (radialNorm (Function.update x i s)) ^ (-(d : ℝ)) := by
          have hmem : (fun s : ℝ => Function.update x i s) ⁻¹' {y | y ≠ 0} ∈ nhds (x i) :=
            hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds (by simpa [Function.update_eq_self] using hx))
          filter_upwards [hmem] with s hs
          rw [hpd_formula (Function.update x i s) i hs, Function.update_self]
        rw [hev.deriv_eq]
        have hrpow_eq : ∀ s : ℝ, (radialNorm (Function.update x i s)) ^ (-(d : ℝ)) =
            (∑ j : Fin d, (Function.update x i s j) ^ 2) ^ (-(d : ℝ) / 2) := fun s => by
          dsimp only [radialNorm]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          congr 1; ring
        have hSx : 0 < ∑ j : Fin d, (x j) ^ 2 := hSpos x hx
        have hrad := (hS_deriv x i).rpow_const (p := -(d : ℝ) / 2) (Or.inl (by
          simpa only [Function.update_eq_self] using hSx.ne'))
        have hrad' : HasDerivAt (fun s : ℝ => (radialNorm (Function.update x i s)) ^ (-(d : ℝ)))
            (-(d : ℝ) * x i * (radialNorm x) ^ (-(d : ℝ) - 2)) (x i) := by
          rw [show (fun s : ℝ => (radialNorm (Function.update x i s)) ^ (-(d : ℝ))) =
              fun s => (∑ j : Fin d, (Function.update x i s j) ^ 2) ^ (-(d : ℝ) / 2) from
            funext hrpow_eq]
          refine hrad.congr_deriv ?_
          have hre : (∑ j : Fin d, (Function.update x i (x i) j) ^ 2) ^ (-(d : ℝ) / 2 - 1) =
              (radialNorm x) ^ (-(d : ℝ) - 2) := by
            rw [Function.update_eq_self]; dsimp only [radialNorm]
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSx.le]; congr 1; ring
          rw [hre]; ring
        have hlin : HasDerivAt (fun s : ℝ => ((2 : ℝ) - (d : ℝ)) * s) ((2 : ℝ) - (d : ℝ)) (x i) :=
          ((hasDerivAt_id' (x i)).const_mul ((2 : ℝ) - (d : ℝ))).congr_deriv (by ring)
        have hmul := hlin.mul hrad'
        exact (hmul.congr_deriv (by rw [Function.update_eq_self]; ring)).deriv
      simp only [hp2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      have hsq : ∑ i : Fin d, (x i) ^ 2 = (radialNorm x) ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hsq]
      have hpow2 : (radialNorm x) ^ (2 : ℝ) * (radialNorm x) ^ (-(d : ℝ) - 2) =
          (radialNorm x) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_add hrpos]; congr 1; ring
      have hpow2' : (radialNorm x) ^ 2 * (radialNorm x) ^ (-(d : ℝ) - 2) =
          (radialNorm x) ^ (-(d : ℝ)) := by
        simpa only [Real.rpow_two] using hpow2
      rw [mul_assoc, hpow2']; ring
    · simp only [hpd_formula x _ hx]
      have hsum : ∑ i : Fin d, (((2 : ℝ) - (d : ℝ)) * x i * (radialNorm x) ^ (-(d : ℝ))) ^ 2 =
          (((d : ℝ) - 2) * (radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) ^ 2 := by
        calc ∑ i : Fin d, (((2 : ℝ) - (d : ℝ)) * x i * (radialNorm x) ^ (-(d : ℝ))) ^ 2
            = ((d : ℝ) - 2) ^ 2 * ((radialNorm x) ^ (-(d : ℝ))) ^ 2 *
                ∑ i : Fin d, (x i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = ((d : ℝ) - 2) ^ 2 * ((radialNorm x) ^ (-(d : ℝ))) ^ 2 * (radialNorm x) ^ 2 := by
              congr 1; exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
          _ = (((d : ℝ) - 2) * (radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) ^ 2 := by
              have h1 : ((radialNorm x) ^ (-(d : ℝ))) ^ 2 * (radialNorm x) ^ 2 =
                  ((radialNorm x) ^ ((1 : ℝ) - (d : ℝ))) ^ 2 := by
                rw [← Real.rpow_natCast ((radialNorm x) ^ _), ← Real.rpow_natCast (radialNorm x) 2,
                    ← Real.rpow_natCast ((radialNorm x) ^ _), ← Real.rpow_mul hrpos.le,
                    ← Real.rpow_mul hrpos.le, ← Real.rpow_add hrpos]
                congr 1; push_cast; ring
              rw [mul_assoc, h1]; ring
      rw [hsum, Real.sqrt_sq]
      have hd2 : (0 : ℝ) ≤ (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      exact mul_nonneg hd2 (Real.rpow_nonneg hrpos.le _)
