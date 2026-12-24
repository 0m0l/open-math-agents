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
  have hrs : √s ^ 2 = s := Real.sq_sqrt hs.le
  unfold gradHeat
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x' : E d => x' - y) (ContinuousLinearMap.id ℝ (E d)) x :=
    (hasFDerivAt_id x).sub_const y
  have h2 := (((h1.norm_sq).const_mul (-(1 / (4 * s)))).exp).const_mul
    ((4 * π * s) ^ (-(d : ℝ) / 2))
  have h3 : (fun x' => heatKernel d s x' y) = fun x' : E d =>
      (4 * π * s) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (4 * s)) * ‖x' - y‖ ^ 2) := by
    funext x'
    unfold heatKernel
    congr 2
    ring
  rw [h3]
  refine h2.congr_fderiv ?_
  ext v
  have h4 : -‖(√s)⁻¹ • (x - y)‖ ^ 2 / 4 = -(1 / (4 * s)) * ‖x - y‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, hrs]
    field_simp
  unfold G
  rw [h4]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    smul_eq_mul, nsmul_eq_mul]
  simp only [conj_trivial]
  field_simp
  push_cast
  ring

lemma cov (d : ℕ) (r : ℝ) (hr : 0 < r) (f : E d → ENNReal) :
    ∫⁻ y, f y = ENNReal.ofReal (r ^ d) * ∫⁻ w, f (r • w) := by
  have h2 : ∫⁻ y, f y ∂(Measure.map (r • ·) (volume : Measure (E d))) = ∫⁻ w, f (r • w) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.lintegral_map f
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
    finrank_euclideanSpace_fin] at h2
  have hp : 0 < r ^ d := pow_pos hr d
  rw [← h2, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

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
  have a1 : (√s)⁻¹ • (x + z - √s • w) = (√s)⁻¹ • x + (√s)⁻¹ • z - w := by
    rw [smul_sub, smul_add, inv_smul_smul₀ hr.ne']
  have a2 : (√s)⁻¹ • (x - √s • w) = (√s)⁻¹ • x - w := by
    rw [smul_sub, inv_smul_smul₀ hr.ne']
  rw [grad_eq d s hs, grad_eq d s hs, a1, a2, ← smul_sub, norm_smul, norm_neg,
    Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _), ← hconst d N s hs]
  ring

lemma dec (a q : ℝ) (h : q ≤ 1 + 3 * a ^ 2 / 16) :
    q * Real.exp (-a ^ 2 / 4) ≤ Real.exp (-a ^ 2 / 16) := by
  have h1 : Real.exp (-a ^ 2 / 16) = Real.exp (3 * a ^ 2 / 16) * Real.exp (-a ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1]
  have := Real.add_one_le_exp (3 * a ^ 2 / 16)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma expdiff (p q : ℝ) :
    |Real.exp p - Real.exp q| ≤ |p - q| * (Real.exp p + Real.exp q) := by
  have key : ∀ p q : ℝ, Real.exp p - Real.exp q ≤ (p - q) * Real.exp p := by
    intro p q
    have h1 : Real.exp q = Real.exp p * Real.exp (q - p) := by rw [← Real.exp_add]; congr 1; ring
    have h2 := Real.add_one_le_exp (q - p)
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos p).le
    rw [h1]; linarith
  have h1 := key p q
  have h2 := key q p
  have hp := Real.exp_pos p
  have hq := Real.exp_pos q
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (p - q)) hp.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (p - q)) hq.le
  have h5 := mul_nonneg (abs_nonneg (p - q)) hp.le
  have h6 := mul_nonneg (abs_nonneg (p - q)) hq.le
  rw [abs_le]
  constructor <;> linarith

lemma normG {d : ℕ} (v : E d) : ‖G v‖ = ‖v‖ * Real.exp (-‖v‖ ^ 2 / 4) := by
  unfold G
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

lemma G_le {d : ℕ} (v : E d) : ‖G v‖ ≤ 2 * Real.exp (-‖v‖ ^ 2 / 16) := by
  rw [normG]
  have := dec ‖v‖ (‖v‖ / 2) (by nlinarith [sq_nonneg (‖v‖ - 1)])
  linarith

lemma hG {d : ℕ} (a b : E d) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ‖G a - G b‖ ≤ 9 * ‖a - b‖ ^ α * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)) := by
  have pa := Real.exp_pos (-‖a‖ ^ 2 / 16)
  have pb := Real.exp_pos (-‖b‖ ^ 2 / 16)
  rcases le_total 1 ‖a - b‖ with h | h
  · have h2 : 1 ≤ ‖a - b‖ ^ α := Real.one_le_rpow h h0
    have h3 := norm_sub_le (G a) (G b)
    have h4 := G_le a
    have h5 := G_le b
    have h6 := mul_le_mul_of_nonneg_right h2 (add_pos pa pb).le
    linarith
  · rcases eq_or_ne a b with rfl | hne
    · rw [sub_self, norm_zero]; positivity
    have hd : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h2 : ‖a - b‖ ≤ ‖a - b‖ ^ α := by
      have := Real.rpow_le_rpow_of_exponent_ge hd h h1
      rwa [Real.rpow_one] at this
    have h3 : G a - G b = Real.exp (-‖a‖ ^ 2 / 4) • (a - b) +
        (Real.exp (-‖a‖ ^ 2 / 4) - Real.exp (-‖b‖ ^ 2 / 4)) • b := by
      unfold G; module
    have h4 : ‖G a - G b‖ ≤ Real.exp (-‖a‖ ^ 2 / 4) * ‖a - b‖ +
        |Real.exp (-‖a‖ ^ 2 / 4) - Real.exp (-‖b‖ ^ 2 / 4)| * ‖b‖ := by
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    have h5 := expdiff (-‖a‖ ^ 2 / 4) (-‖b‖ ^ 2 / 4)
    have hab := abs_le.mp (abs_norm_sub_norm_le a b)
    have na := norm_nonneg a
    have nb := norm_nonneg b
    have h6 : |-‖a‖ ^ 2 / 4 - -‖b‖ ^ 2 / 4| ≤ ‖a - b‖ * ((‖a‖ + ‖b‖) / 4) := by
      have e : -‖a‖ ^ 2 / 4 - -‖b‖ ^ 2 / 4 = (‖b‖ - ‖a‖) * ((‖a‖ + ‖b‖) / 4) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖a‖ + ‖b‖) / 4)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [abs_le]; constructor <;> linarith
    have ea := Real.exp_pos (-‖a‖ ^ 2 / 4)
    have eb := Real.exp_pos (-‖b‖ ^ 2 / 4)
    have h7 : |Real.exp (-‖a‖ ^ 2 / 4) - Real.exp (-‖b‖ ^ 2 / 4)| * ‖b‖ ≤
        ‖a - b‖ * ((‖a‖ + ‖b‖) / 4) * (Real.exp (-‖a‖ ^ 2 / 4) + Real.exp (-‖b‖ ^ 2 / 4)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right
        (h5.trans (mul_le_mul_of_nonneg_right h6 (add_pos ea eb).le)) nb
    have q1 : (‖a‖ + ‖b‖) * ‖b‖ / 32 ≤ 1 + 3 * ‖a‖ ^ 2 / 16 := by
      have : (‖a‖ + ‖b‖) * ‖b‖ ≤ (2 * ‖a‖ + 1) * (‖a‖ + 1) := by
        apply mul_le_mul <;> linarith
      nlinarith [sq_nonneg (‖a‖ - 1)]
    have q2 : (‖a‖ + ‖b‖) * ‖b‖ / 32 ≤ 1 + 3 * ‖b‖ ^ 2 / 16 := by
      have : (‖a‖ + ‖b‖) * ‖b‖ ≤ (2 * ‖b‖ + 1) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (by linarith) nb
      nlinarith [sq_nonneg (‖b‖ - 1)]
    have d1 := dec _ _ q1
    have d2 := dec _ _ q2
    have d3 := dec ‖a‖ 1 (by nlinarith [sq_nonneg ‖a‖])
    have h8 : ‖G a - G b‖ ≤ ‖a - b‖ *
        (9 * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16))) := by
      have := mul_le_mul_of_nonneg_left
        (show Real.exp (-‖a‖ ^ 2 / 4) + ((‖a‖ + ‖b‖) / 4) *
          (Real.exp (-‖a‖ ^ 2 / 4) + Real.exp (-‖b‖ ^ 2 / 4)) * ‖b‖ ≤
          9 * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)) by linarith) hd.le
      linarith
    have h9 := mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ 9 * (Real.exp (-‖a‖ ^ 2 / 16) + Real.exp (-‖b‖ ^ 2 / 16)))
    linarith

noncomputable def A (d : ℕ) (N : ℝ) : ENNReal :=
  (∫⁻ w : E d, ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 16))) +
    ∫⁻ w in Metric.ball (0 : E d) 1, ENNReal.ofReal (‖w‖ ^ (-N))

lemma A_fin (d : ℕ) (hd : 1 ≤ d) (N : ℝ) (hN : N < d) : A d N ≠ ⊤ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (E d) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]; exact hd
  unfold A
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · have h : Integrable (fun w : E d => Real.exp (-(1 / 16) * ‖w‖ ^ 2)) := by
      apply Integrable.of_integral_ne_zero
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
      positivity
    have h2 := h.lintegral_lt_top.ne
    convert h2 using 5
    ring
  · have h : IntegrableOn (fun w : E d => ‖w‖ ^ (-N)) (Metric.ball 0 1) := by
      rw [integrableOn_fun_norm_addHaar volume (f := fun y : ℝ => y ^ (-N))]
      rw [finrank_euclideanSpace_fin]
      have h1 := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (d : ℝ) - 1 - N)
        (zero_lt_one)).mpr (by linarith)
      refine h1.congr_fun ?_ measurableSet_Ioo
      intro y hy
      simp only [smul_eq_mul]
      rw [← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_sub hd]
      congr 1
      push_cast; ring
    exact h.lintegral_lt_top.ne

lemma H_le (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (x : E d) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-‖x - w‖ ^ 2 / 16) * ‖w‖ ^ (-N)) ≤ A d N := by
  unfold A
  rw [← lintegral_sub_left_eq_self (fun w : E d => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2 / 16))) x,
    ← lintegral_indicator measurableSet_ball, ← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ Metric.ball (0 : E d) 1
  · simp only [Set.indicator_of_mem hw]
    refine le_trans ?_ le_add_self
    apply ENNReal.ofReal_le_ofReal
    have : Real.exp (-‖x - w‖ ^ 2 / 16) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x - w‖]
    exact mul_le_of_le_one_left (by positivity) this
  · simp only [Set.indicator_of_notMem hw, add_zero]
    apply ENNReal.ofReal_le_ofReal
    have h1 : 1 ≤ ‖w‖ := by simpa using hw
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))

lemma D_le (d : ℕ) (hd : 1 ≤ d) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ x z : E d,
      D d N x z ≤ ENNReal.ofReal (K * ‖z‖ ^ α) := by
  have hA := A_fin d hd N hNd
  refine ⟨18 * (A d N).toReal, by positivity, ?_⟩
  intro α h0 h1 x z
  have hz : 0 ≤ ‖z‖ ^ α := by positivity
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
        have h := hG (x + z - w) (x - w) α h0 h1
        rw [show x + z - w - (x - w) = z by abel] at h
        have h2 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖w‖ ^ (-N))
        linarith
    _ ≤ ENNReal.ofReal (9 * ‖z‖ ^ α) * (A d N + A d N) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (by measurability)]
        gcongr
        · exact H_le d N hN (x + z)
        · exact H_le d N hN x
    _ = _ := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hA]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma ker_le (d : ℕ) (hd : 1 ≤ d) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) (α : ℝ) (h0 : 0 ≤ α)
    (h1 : α ≤ 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → ∀ x z : E d,
      kerDiff d N s x z ≤ ENNReal.ofReal (K * s ^ (-(1 + N + α) / 2) * ‖z‖ ^ α) := by
  obtain ⟨K, hK, h⟩ := D_le d hd N hN hNd
  have hc := cst_pos d
  refine ⟨cst d * K, by positivity, fun s hs x z => ?_⟩
  rw [ker_eq d N s hs]
  refine (mul_le_mul_right (h α h0 h1 _ _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  have hr : 0 < √s := Real.sqrt_pos.mpr hs
  have e2 : (√s)⁻¹ ^ α = s ^ (-α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le, ← Real.rpow_mul hs.le]; congr 1; ring
  have e3 : s ^ (-(1 + N + α) / 2) = s ^ (-(1 + N) / 2) * s ^ (-α / 2) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
    (norm_nonneg _), e2, e3]
  ring

lemma time_iff (t : ℝ) (ht : 0 < t) (p : ℝ) :
    (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ p)) ≠ ⊤ ↔ -1 < p := by
  rw [← intervalIntegral.integrableOn_Ioo_rpow_iff ht]
  apply lintegral_ofReal_ne_top_iff_integrable
  · exact (by fun_prop : Measurable fun s : ℝ => s ^ p).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg hs.1.le _

lemma duh_le (d : ℕ) (hd : 1 ≤ d) (N : ℝ) (hN : 0 ≤ N) (hNd : N < d) (t : ℝ) (ht : 0 < t)
    (α : ℝ) (h0 : 0 < α) (h1 : α + N < 1) : ∃ C : ℝ, ∀ x z : E d,
      duhamel d N t x z ≤ ENNReal.ofReal (C * ‖z‖ ^ α) := by
  obtain ⟨K, hK, h⟩ := ker_le d hd N hN hNd α h0.le (by linarith)
  have hI := (time_iff t ht (-(1 + N + α) / 2)).mpr (by linarith)
  refine ⟨K * (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ (-(1 + N + α) / 2))).toReal,
    fun x z => ?_⟩
  unfold duhamel
  calc _ ≤ ∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (K * ‖z‖ ^ α) *
        ENNReal.ofReal (s ^ (-(1 + N + α) / 2)) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        refine (h s hs.1 x z).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        conv_lhs => rw [← ENNReal.ofReal_toReal hI]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma ker_zero (d : ℕ) (s : ℝ) (x z : E d) :
    ∫⁻ y, ENNReal.ofReal ‖gradHeat d s (x + z) y - gradHeat d s x y‖ = kerDiff d 0 s x z := by
  unfold kerDiff
  simp

lemma D_low (d : ℕ) (N : ℝ) (hN : 0 ≤ N) (z : E d) (hz : 33 ≤ ‖z‖) :
    ENNReal.ofReal (1 / 4) * volume {w : E d | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1} ≤ D d N 0 z := by
  have hm : MeasurableSet {w : E d | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  rw [← setLIntegral_const]
  unfold D
  refine le_trans (setLIntegral_mono' hm ?_) (setLIntegral_le_lintegral _ _)
  rintro w ⟨h1, h2⟩
  apply ENNReal.ofReal_le_ofReal
  have w1 : 1 ≤ ‖w‖ ^ (-N) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) h2.le (by linarith)
  have g1 : 3 / 8 ≤ ‖G (0 - w)‖ := by
    rw [normG, zero_sub, norm_neg]
    have := Real.add_one_le_exp (-‖w‖ ^ 2 / 4)
    have h3 : 3 / 4 ≤ Real.exp (-‖w‖ ^ 2 / 4) := by nlinarith
    nlinarith
  have g2 : ‖G (0 + z - w)‖ ≤ 1 / 8 := by
    rw [normG, zero_add]
    have hr : 32 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
    have h3 := Real.add_one_le_exp (‖z - w‖ ^ 2 / 4)
    have h4 : Real.exp (-‖z - w‖ ^ 2 / 4) = (Real.exp (‖z - w‖ ^ 2 / 4))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    nlinarith
  have g3 := norm_sub_norm_le (G (0 - w)) (G (0 + z - w))
  rw [norm_sub_rev] at g3
  have g4 : 1 / 4 ≤ ‖G (0 + z - w) - G (0 - w)‖ := by linarith
  nlinarith

lemma duh_top (d : ℕ) (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (ht : 0 < t) (z : E d) (hz : z ≠ 0) :
    duhamel d N t 0 z = ⊤ := by
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set S := {w : E d | 1 / 2 < ‖w‖ ∧ ‖w‖ < 1} with hS
  have ho : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hne : S.Nonempty := by
    refine ⟨(3 / 4 / ‖z‖) • z, ?_⟩
    have : ‖(3 / 4 / ‖z‖) • z‖ = 3 / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    constructor <;> rw [this] <;> norm_num
  have hv : volume S ≠ 0 := (ho.measure_pos volume hne).ne'
  set T := min t ((‖z‖ / 33) ^ 2) with hT
  have hTp : 0 < T := lt_min ht (by positivity)
  have hc := cst_pos d
  have hI : (∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (s ^ (-(1 + N) / 2))) = ⊤ := by
    by_contra h
    have := (time_iff T hTp _).mp h
    linarith
  have hfin : volume S ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (μ := volume) (x := (0 : E d)) (r := 1)).ne
      (measure_mono ?_)
    intro w hw
    simpa using hw.2
  set c := ENNReal.ofReal (cst d) * (ENNReal.ofReal (1 / 4) * volume S) with hcdef
  have hc0 : c ≠ 0 := mul_ne_zero (by simpa using hc) (mul_ne_zero (by simp) hv)
  have hct : c ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  rw [eq_top_iff]
  unfold duhamel
  calc (⊤ : ENNReal) = c * ∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (s ^ (-(1 + N) / 2)) := by
        rw [hI, ENNReal.mul_top hc0]
    _ = ∫⁻ s in Set.Ioo 0 T, c * ENNReal.ofReal (s ^ (-(1 + N) / 2)) :=
        (lintegral_const_mul' _ _ hct).symm
    _ ≤ ∫⁻ s in Set.Ioo 0 T, kerDiff d N s 0 z := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro s hs
        have hs0 := hs.1
        have hr : 0 < √s := Real.sqrt_pos.mpr hs0
        have hsq : √s ≤ ‖z‖ / 33 := by
          rw [Real.sqrt_le_left (by positivity)]
          exact hs.2.le.trans (min_le_right _ _)
        have hzz : 33 ≤ ‖(√s)⁻¹ • z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hr]
          linarith
        rw [ker_eq d N s hs0, smul_zero, ENNReal.ofReal_mul hc.le, hcdef]
        have := D_low d N (by linarith) _ hzz
        calc _ = ENNReal.ofReal (cst d) * ENNReal.ofReal (s ^ (-(1 + N) / 2)) *
              (ENNReal.ofReal (1 / 4) * volume S) := by ring
          _ ≤ _ := by gcongr
    _ ≤ _ := lintegral_mono_set (Set.Ioo_subset_Ioo_right (min_le_left _ _))

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_457465.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd α h0 h1
    obtain ⟨K, _, h⟩ := ker_le d hd 0 le_rfl (by exact_mod_cast hd) α h0 h1
    refine ⟨K, fun s hs x z => ?_⟩
    rw [ker_zero]
    simpa using h s hs x z
  · intro t ht α h0
    rw [lt_top_iff_ne_top, time_iff t ht]
    constructor <;> intro h <;> linarith
  · intro d hd t ht α h0 h1
    obtain ⟨C, h⟩ := duh_le d hd 0 le_rfl (by exact_mod_cast hd) t ht α h0 (by linarith)
    refine ⟨C, fun x z => ?_⟩
    simp only [ker_zero]
    exact h x z
  · intro d N hN hNd
    have hd : 1 ≤ d := by
      have : (0 : ℝ) < d := hN.trans hNd
      exact_mod_cast this
    refine ⟨?_, ?_, ?_⟩
    · intro α h0 h1
      obtain ⟨K, _, h⟩ := ker_le d hd N hN.le hNd α h0 h1
      exact ⟨K, h⟩
    · intro t ht α h0 h1
      exact duh_le d hd N hN.le hNd t ht α h0 h1
    · intro h1 t ht z hz
      exact duh_top d N h1 t ht z hz
