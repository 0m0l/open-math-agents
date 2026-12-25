import OMAStatements.S_mo_457465
import Mathlib

namespace OMA_H_O
open MeasureTheory Real OMA.S_mo_457465

noncomputable def G {d : ℕ} (v : E d) : E d := Real.exp (-‖v‖ ^ 2 / 4) • v

noncomputable def D (d : ℕ) (N : ℝ) (x z : E d) : ENNReal :=
  ∫⁻ w, ENNReal.ofReal (‖G (x + z - w) - G (x - w)‖ * ‖w‖ ^ (-N))

noncomputable def cst (d : ℕ) : ℝ := (4 * π) ^ (-(d : ℝ) / 2) / 2

lemma cst_pos (d : ℕ) : 0 < cst d := by unfold cst; positivity

lemma grad_eq (d : ℕ) (s : ℝ) (hs : 0 < s) (x y : E d) :
    gradHeat d s x y = (-((4 * π * s) ^ (-(d : ℝ) / 2) * (√s / (2 * s)))) • G ((√s)⁻¹ • (x - y)) := by
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  unfold gradHeat
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((hasDerivAt_neg' _).div_const (4 * s)).exp.const_mul _).comp_hasFDerivAt x
    (hasFDerivAt_sub_const y).norm_sq).congr_fderiv ?_
  ext v
  unfold G
  rw [show -‖(√s)⁻¹ • (x - y)‖ ^ 2 / 4 = -‖x - y‖ ^ 2 / (4 * s) by
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le]; ring]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, conj_trivial]
  field_simp
  push_cast
  ring

lemma cov (d : ℕ) (r : ℝ) (hr : 0 < r) (f : E d → ENNReal) :
    ∫⁻ y, f y = ENNReal.ofReal (r ^ d) * ∫⁻ w, f (r • w) := by
  have h2 : ∫⁻ y, f y ∂(Measure.map (r • ·) (volume : Measure (E d))) = ∫⁻ w, f (r • w) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.lintegral_map f
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace_fin] at h2
  rw [← h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

lemma hconst (d : ℕ) (N s : ℝ) (hs : 0 < s) :
    √s ^ d * ((4 * π * s) ^ (-(d : ℝ) / 2) * (√s / (2 * s)) * √s ^ (-N)) =
      cst d * s ^ (-(1 + N) / 2) := by
  have e1 : √s ^ d = s ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
  have e2 : √s ^ (-N) = s ^ (-N / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]; congr 1; ring
  have e3 : √s / (2 * s) = s ^ (1 / 2 : ℝ) * s ^ (-1 : ℝ) / 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]; field_simp
  have e4 : s ^ (-(1 + N) / 2) = s ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (1 / 2 : ℝ) *
      s ^ (-1 : ℝ) * s ^ (-N / 2) := by
    rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
    congr 1; ring
  rw [e1, e2, e3, e4, Real.mul_rpow (by positivity) hs.le]
  unfold cst
  ring

lemma ker_eq (d : ℕ) (N s : ℝ) (hs : 0 < s) (x z : E d) :
    kerDiff d N s x z =
      ENNReal.ofReal (cst d * s ^ (-(1 + N) / 2)) * D d N ((√s)⁻¹ • x) ((√s)⁻¹ • z) := by
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  unfold kerDiff D
  rw [cov d (√s) hr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext w
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg (cst_pos d).le (by positivity))]
  congr 1
  simp only [grad_eq d s hs, smul_sub, smul_add, inv_smul_smul₀ hr.ne']
  rw [← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), norm_smul,
    Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _), ← hconst d N s hs]
  ring

lemma dec (a q : ℝ) (h : q ≤ 9 + 27 * a ^ 2 / 16) :
    q * Real.exp (-a ^ 2 / 4) ≤ 9 * Real.exp (-a ^ 2 / 16) := by
  rw [show -a ^ 2 / 16 = 3 * a ^ 2 / 16 + -a ^ 2 / 4 by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 * a ^ 2 / 16)])
    (Real.exp_pos _).le

lemma expdiff (p q : ℝ) :
    |Real.exp p - Real.exp q| ≤ |p - q| * (Real.exp p + Real.exp q) := by
  have key : ∀ p q : ℝ, Real.exp p - Real.exp q ≤ (p - q) * Real.exp p := fun p q => by
    have := Real.add_one_le_exp (q - p)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos p)] at this
    linarith
  rw [abs_le]
  constructor <;> nlinarith [key p q, key q p, le_abs_self (p - q), neg_abs_le (p - q),
    abs_nonneg (p - q), Real.exp_pos p, Real.exp_pos q]

lemma normG {d : ℕ} (v : E d) : ‖G v‖ = ‖v‖ * Real.exp (-‖v‖ ^ 2 / 4) := by
  unfold G
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

lemma G_le {d : ℕ} (v : E d) : ‖G v‖ ≤ 9 * Real.exp (-‖v‖ ^ 2 / 16) := by
  rw [normG]
  exact dec _ _ (by nlinarith [sq_nonneg (‖v‖ - 1)])

lemma hG {d : ℕ} (a b : E d) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ‖G a - G b‖ ≤ 9 * ‖a - b‖ ^ α * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)) := by
  have pa := Real.exp_pos (-‖a‖ ^ 2 / 16)
  have pb := Real.exp_pos (-‖b‖ ^ 2 / 16)
  rcases le_total 1 ‖a - b‖ with h | h
  · nlinarith [norm_sub_le (G a) (G b), G_le a, G_le b, Real.one_le_rpow h h0]
  have na := norm_nonneg a
  have nb := norm_nonneg b
  obtain ⟨hab1, hab2⟩ := abs_le.mp (abs_norm_sub_norm_le a b)
  have h6 : |-‖a‖ ^ 2 / 4 - -‖b‖ ^ 2 / 4| ≤ ‖a - b‖ * ((‖a‖ + ‖b‖) / 4) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have d1 := dec ‖a‖ (1 + (‖a‖ + ‖b‖) * ‖b‖ / 4) (by nlinarith [sq_nonneg (‖a‖ - 1)])
  have d2 := dec ‖b‖ ((‖a‖ + ‖b‖) * ‖b‖ / 4) (by nlinarith [sq_nonneg (‖b‖ - 1)])
  have ea := Real.exp_pos (-‖a‖ ^ 2 / 4)
  have eb := Real.exp_pos (-‖b‖ ^ 2 / 4)
  have h4 : ‖G a - G b‖ ≤ Real.exp (-‖a‖ ^ 2 / 4) * ‖a - b‖ +
      |Real.exp (-‖a‖ ^ 2 / 4) - Real.exp (-‖b‖ ^ 2 / 4)| * ‖b‖ := by
    rw [show G a - G b = Real.exp (-‖a‖ ^ 2 / 4) • (a - b) +
      (Real.exp (-‖a‖ ^ 2 / 4) - Real.exp (-‖b‖ ^ 2 / 4)) • b by unfold G; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ea.le, Real.norm_eq_abs]
  have h7 := mul_le_mul_of_nonneg_right ((expdiff _ _).trans
    (mul_le_mul_of_nonneg_right h6 (add_pos ea eb).le)) nb
  have h8 := mul_le_mul_of_nonneg_left (show Real.exp (-‖a‖ ^ 2 / 4) + (‖a‖ + ‖b‖) / 4 *
      (Real.exp (-‖a‖ ^ 2 / 4) + Real.exp (-‖b‖ ^ 2 / 4)) * ‖b‖ ≤
      9 * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)) by linarith) (norm_nonneg (a - b))
  have h9 := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one (norm_nonneg _) h h1)
    (by positivity : 0 ≤ 9 * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)))
  linarith

noncomputable def A (d : ℕ) (N : ℝ) : ENNReal :=
  (∫⁻ w : E d, ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 16))) +
    ∫⁻ w in Metric.ball (0 : E d) 1, ENNReal.ofReal (‖w‖ ^ (-N))

lemma A_fin (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) : A d N ≠ ⊤ := by
  have h : Integrable (fun w : E d => Real.exp (-(1 / 16) * ‖w‖ ^ 2)) := by
    apply Integrable.of_integral_ne_zero
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    positivity
  have h2 : IntegrableOn (fun w : E d => ‖w‖ ^ (-N)) (Metric.ball 0 1) :=
    integrableOn_ball_of_norm_le_rpow (C := 1) (α := N)
      (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hN.trans_lt hNd)
      (by rwa [finrank_euclideanSpace_fin])
      (.of_forall fun w => by simp [abs_of_nonneg, Real.rpow_nonneg])
      (measurable_norm.pow_const _).aestronglyMeasurable
  unfold A
  exact ENNReal.add_ne_top.2 ⟨by convert h.lintegral_lt_top.ne using 5; ring,
    h2.lintegral_lt_top.ne⟩

lemma H_le (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (x : E d) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / 16) * ‖w‖ ^ (-N)) ≤ A d N := by
  unfold A
  rw [← lintegral_sub_left_eq_self (fun w : E d => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 16))) x,
    ← lintegral_indicator measurableSet_ball, ← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro w
  have := Real.exp_pos (-‖x - w‖ ^ 2 / 16)
  by_cases hw : w ∈ Metric.ball (0 : E d) 1
  · simp only [Set.indicator_of_mem hw]
    exact le_add_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖x - w‖]))))
  · simp only [Set.indicator_of_notMem hw, add_zero]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right this.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by simpa using hw) (by linarith)))

lemma D_le (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (x z : E d) : D d N x z ≤ ENNReal.ofReal (9 * ‖z‖ ^ α * (2 * (A d N).toReal)) := by
  rw [two_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_toReal (A_fin d N hN hNd)]
  calc D d N x z ≤ ∫⁻ w, ENNReal.ofReal (9 * ‖z‖ ^ α) *
        (ENNReal.ofReal (Real.exp (-‖x + z - w‖ ^ 2 / 16) * ‖w‖ ^ (-N)) +
          ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / 16) * ‖w‖ ^ (-N))) := by
        unfold D
        apply lintegral_mono
        intro w
        simp only
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h := mul_le_mul_of_nonneg_right (hG (x + z - w) (x - w) α h0 h1)
          (by positivity : 0 ≤ ‖w‖ ^ (-N))
        rw [show x + z - w - (x - w) = z by abel] at h
        linarith
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by measurability)]
        gcongr <;> apply H_le d N hN

lemma ker_le (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∃ K : ℝ, ∀ s : ℝ, 0 < s → ∀ x z : E d,
      kerDiff d N s x z ≤ ENNReal.ofReal (K * s ^ (-(1 + N + α) / 2) * ‖z‖ ^ α) := by
  have hc := cst_pos d
  refine ⟨cst d * (18 * (A d N).toReal), fun s hs x z => ?_⟩
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  rw [ker_eq d N s hs]
  refine (mul_le_mul_right (D_le d N hN hNd α h0 h1 _ _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _),
    show (√s)⁻¹ ^ α = s ^ (-α / 2) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le]; congr 1; ring,
    show s ^ (-(1 + N + α) / 2) = s ^ (-(1 + N) / 2) * s ^ (-α / 2) by
      rw [← Real.rpow_add hs]; congr 1; ring]
  congr 1
  ring

lemma time_iff (t : ℝ) (ht : 0 < t) (p : ℝ) :
    (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ p)) ≠ ⊤ ↔ -1 < p := by
  rw [← intervalIntegral.integrableOn_Ioo_rpow_iff ht]
  refine lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact Real.rpow_nonneg hs.1.le _

lemma duh_le (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) (t : ℝ) (ht : 0 < t)
    (α : ℝ) (h0 : 0 < α) (h1 : α + N < 1) : ∃ C : ℝ, ∀ x z : E d,
      duhamel d N t x z ≤ ENNReal.ofReal (C * ‖z‖ ^ α) := by
  obtain ⟨K, h⟩ := ker_le d N hN hNd α h0.le (by linarith)
  have hI := (time_iff t ht (-(1 + N + α) / 2)).mpr (by linarith)
  refine ⟨K * (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ (-(1 + N + α) / 2))).toReal,
    fun x z => ?_⟩
  unfold duhamel
  calc _ ≤ ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (K * ‖z‖ ^ α) *
        ENNReal.ofReal (s ^ (-(1 + N + α) / 2)) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs => (h s hs.1 x z).trans_eq (by
          rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hs.1.le _)]; congr 1; ring)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_right_comm,
          ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hI]

lemma duh_top (d : ℕ) (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (ht : 0 < t) (z : E d) (hz : z ≠ 0) :
    duhamel d N t 0 z = ⊤ := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set S := {w : E d | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1}
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hv : volume S ≠ 0 := (ho.measure_pos volume ⟨(3 / 4 / ‖z‖) • z, by
    have : ‖(3 / 4 / ‖z‖) • z‖ = 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    constructor <;> rw [this] <;> norm_num⟩).ne'
  set T := min t ((‖z‖ / 33) ^ 2)
  have hTp : 0 < T := lt_min ht (by positivity)
  have hc := cst_pos d
  have hI : (∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (s ^ (-(1 + N) / 2))) = ⊤ := by
    by_contra h
    linarith [(time_iff T hTp _).mp h]
  have hc0 : ENNReal.ofReal (cst d) * (ENNReal.ofReal (1 / 4) * volume S) ≠ 0 :=
    mul_ne_zero (by simpa using hc) (mul_ne_zero (by simp) hv)
  rw [eq_top_iff, ← ENNReal.mul_top hc0, ← hI, ← lintegral_const_mul _ (by fun_prop)]
  unfold duhamel
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_).trans
    (lintegral_mono_set (Set.Ioo_subset_Ioo_right (min_le_left _ _)))
  have hr : 0 < √s := Real.sqrt_pos.mpr hs.1
  have hzz : 33 ≤ ‖(√s)⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hr]
    nlinarith [Real.sq_sqrt hs.1.le, hs.2.trans_le (min_le_right _ _)]
  rw [ker_eq d N s hs.1, smul_zero, ENNReal.ofReal_mul hc.le, mul_right_comm]
  gcongr
  generalize (√s)⁻¹ • z = z' at hzz ⊢
  rw [← setLIntegral_const]
  unfold D
  refine (setLIntegral_mono' ho.measurableSet ?_).trans (setLIntegral_le_lintegral _ _)
  rintro w ⟨h1, h2⟩
  rw [zero_add, zero_sub]
  apply ENNReal.ofReal_le_ofReal
  have w1 : 1 ≤ ‖w‖ ^ (-N) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) h2.le (by linarith)
  have g1 : 3 / 8 ≤ ‖G (-w)‖ := by
    rw [normG, norm_neg]
    have := Real.add_one_le_exp (-‖w‖ ^ 2 / 4)
    have h3 : 3 / 4 ≤ Real.exp (-‖w‖ ^ 2 / 4) := by nlinarith
    nlinarith
  have g2 : ‖G (z' - w)‖ ≤ 1 / 8 := by
    have hr : 32 ≤ ‖z' - w‖ := by linarith [norm_sub_norm_le z' w]
    rw [normG, neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (‖z' - w‖ ^ 2 / 4)]
  have g4 : 1 / 4 ≤ ‖G (z' - w) - G (-w)‖ := by
    linarith [norm_le_norm_add_norm_sub (G (z' - w)) (G (-w))]
  nlinarith

end OMA_H_O

open OMA_H_O OMA.S_mo_457465 in
theorem OMA.solution : type_of% @OMA.S_mo_457465.main := by
  refine ⟨fun d hd => ?_, fun t ht α _ => ?_, fun d hd => ?_, fun d N hN hNd =>
    ⟨ker_le d N hN.le hNd, duh_le d N hN.le hNd, duh_top d N⟩⟩
  · simpa [kerDiff] using ker_le d 0 le_rfl (by exact_mod_cast hd)
  · rw [lt_top_iff_ne_top, time_iff t ht]
    constructor <;> intro <;> linarith
  · simpa [duhamel, kerDiff] using duh_le d 0 le_rfl (by exact_mod_cast hd)
