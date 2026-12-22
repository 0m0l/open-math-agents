import OMAStatements.S_mo_397058

open MeasureTheory Filter Topology Real
open scoped ENNReal BigOperators ContDiff

namespace MO397058
abbrev Space (n : ℕ) := OMA.S_mo_397058.Space n

/-- One-dimensional Gaussian heat kernel. -/
noncomputable def k1 (t s : ℝ) : ℝ :=
  (4 * π * t) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * t)))

/-- Time derivative (and second spatial derivative) of `k1`. -/
noncomputable def k1Dt (t s : ℝ) : ℝ :=
  (s ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * k1 t s

/-- First spatial derivative of `k1`. -/
noncomputable def k1Ds (t s : ℝ) : ℝ :=
  -(s / (2 * t)) * k1 t s

/-- `n`-dimensional Gaussian heat kernel on `Space n`. -/
noncomputable def heatK (n : ℕ) (t : ℝ) (x : Space n) : ℝ :=
  ∏ i : Fin n, k1 t (x i)

/-- Heat convolution `(K_t * g)(x) = ∫ y, K_t (x - y) * g y`. -/
noncomputable def hConv (n : ℕ) (t : ℝ) (g : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ y : Space n, heatK n t (x - y) * g y

lemma four_pi_t_pos {t : ℝ} (ht : 0 < t) : 0 < 4 * π * t :=
  mul_pos (mul_pos (by norm_num) pi_pos) ht

lemma k1_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < k1 t s :=
  mul_pos (rpow_pos_of_pos (four_pi_t_pos ht) _) (exp_pos _)

lemma k1_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ k1 t s :=
  (k1_pos ht s).le

lemma k1_neg (t s : ℝ) : k1 t (-s) = k1 t s := by
  simp [k1]

lemma k1_le {t : ℝ} (ht : 0 < t) (s : ℝ) : k1 t s ≤ (4 * π * t) ^ (-(1 / 2 : ℝ)) := by
  unfold k1
  have h1 : exp (-(s ^ 2 / (4 * t))) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ s ^ 2 / (4 * t) := div_nonneg (sq_nonneg s) (by linarith)
    linarith
  have h2 : 0 ≤ (4 * π * t) ^ (-(1 / 2 : ℝ)) := (rpow_pos_of_pos (four_pi_t_pos ht) _).le
  simpa using mul_le_mul_of_nonneg_left h1 h2

lemma heatK_pos {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Space n) : 0 < heatK n t x :=
  Finset.prod_pos fun i _ => k1_pos ht (x i)

lemma heatK_nonneg {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Space n) : 0 ≤ heatK n t x :=
  (heatK_pos ht x).le

lemma heatK_neg {n : ℕ} (t : ℝ) (x : Space n) : heatK n t (-x) = heatK n t x := by
  simp [heatK, k1_neg]

lemma heatK_le {n : ℕ} {t : ℝ} (ht : 0 < t) (x : Space n) :
    heatK n t x ≤ (4 * π * t) ^ (-(n : ℝ) / 2) := by
  unfold heatK
  calc ∏ i : Fin n, k1 t (x i)
      ≤ ∏ _i : Fin n, (4 * π * t) ^ (-(1 / 2 : ℝ)) :=
        Finset.prod_le_prod (fun i _ => k1_nonneg ht (x i)) (fun i _ => k1_le ht (x i))
    _ = ((4 * π * t) ^ (-(1 / 2 : ℝ))) ^ n := by simp
    _ = (4 * π * t) ^ (-(n : ℝ) / 2) := by
        rw [← rpow_natCast, ← rpow_mul (four_pi_t_pos ht).le]
        congr 1; ring

lemma continuous_k1 (t : ℝ) : Continuous (k1 t) := by
  unfold k1
  fun_prop

lemma continuous_heatK {n : ℕ} (t : ℝ) : Continuous (heatK n t) := by
  unfold heatK
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_k1 t).comp ((EuclideanSpace.proj i).continuous)

lemma hasDerivAt_k1_t {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun τ => k1 τ s) (k1Dt t s) t := by
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun τ => 4 * π * τ) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h4pi.ne')
  have h3 : HasDerivAt (fun τ => -(s ^ 2 / (4 * τ))) (s ^ 2 / (4 * t ^ 2)) t := by
    have ha : HasDerivAt (fun τ => (-(s ^ 2 / 4)) * τ⁻¹) ((-(s ^ 2 / 4)) * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht0).const_mul _
    have hfun : (fun τ => -(s ^ 2 / (4 * τ))) = fun τ => (-(s ^ 2 / 4)) * τ⁻¹ := by
      ext τ; ring
    rw [hfun]
    convert ha using 1
    field_simp [ht0]
  have h4 := h2.mul h3.exp
  have hpow : (4 * π * t) ^ (-(1 / 2 : ℝ) - 1) = (4 * π * t) ^ (-(1 / 2 : ℝ)) / (4 * π * t) := by
    rw [rpow_sub h4pi, rpow_one]
  have hpi0 : (π : ℝ) ≠ 0 := pi_ne_zero
  have hval : 4 * π * -(1 / 2 : ℝ) * (4 * π * t) ^ (-(1 / 2 : ℝ) - 1) * exp (-(s ^ 2 / (4 * t))) +
      (4 * π * t) ^ (-(1 / 2 : ℝ)) * (exp (-(s ^ 2 / (4 * t))) * (s ^ 2 / (4 * t ^ 2))) =
      k1Dt t s := by
    unfold k1Dt k1
    rw [hpow]
    field_simp [ht0, hpi0]
    ring
  rw [← hval]
  exact h4

lemma hasDerivAt_k1_s {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => k1 t r) (k1Ds t s) s := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun r => -(r ^ 2 / (4 * t))) (-(s / (2 * t))) s := by
    have ha := (hasDerivAt_pow 2 s).const_mul (-(1 / (4 * t)))
    have hfun : (fun r => -(r ^ 2 / (4 * t))) = fun r => (-(1 / (4 * t))) * r ^ 2 := by
      ext r; ring
    rw [hfun]
    have hval : -(1 / (4 * t)) * ((2 : ℕ) * s ^ (2 - 1)) = -(s / (2 * t)) := by
      norm_num; ring
    rw [← hval]
    exact ha
  have h2 := h1.exp.const_mul ((4 * π * t) ^ (-(1 / 2 : ℝ)))
  have hval : (4 * π * t) ^ (-(1 / 2 : ℝ)) * (exp (-(s ^ 2 / (4 * t))) * -(s / (2 * t))) =
      k1Ds t s := by
    unfold k1Ds k1; ring
  rw [← hval]
  exact h2

lemma hasDerivAt_k1_ds {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r => k1Ds t r) (k1Dt t s) s := by
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun r => -(r / (2 * t))) (-(1 / (2 * t))) s := by
    have ha := (hasDerivAt_id s).const_mul (-(1 / (2 * t)))
    have hfun : (fun r => -(r / (2 * t))) = fun r => (-(1 / (2 * t))) * r := by
      ext r; ring
    rw [hfun]
    simpa using ha
  have h2 := h1.mul (hasDerivAt_k1_s ht s)
  have hval : -(1 / (2 * t)) * k1 t s + -(s / (2 * t)) * k1Ds t s = k1Dt t s := by
    unfold k1Dt k1Ds; field_simp [ht0]; ring
  rw [← hval]
  exact h2

lemma k1_rpow_eq {t q : ℝ} (ht : 0 < t) (s : ℝ) :
    (k1 t s) ^ q = (4 * π * t) ^ (-(q / 2)) * exp (-(q / (4 * t)) * s ^ 2) := by
  unfold k1
  rw [mul_rpow (rpow_pos_of_pos (four_pi_t_pos ht) _).le (exp_pos _).le,
    ← rpow_mul (four_pi_t_pos ht).le, ← exp_mul]
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma integrable_k1_rpow {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    Integrable (fun s : ℝ => (k1 t s) ^ q) := by
  have hb : 0 < q / (4 * t) := div_pos hq (by linarith)
  have hfun : (fun s : ℝ => (k1 t s) ^ q) =
      fun s => (4 * π * t) ^ (-(q / 2)) * exp (-(q / (4 * t)) * s ^ 2) := by
    ext s; exact k1_rpow_eq ht s
  rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

lemma integral_k1_rpow {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ∫ s : ℝ, (k1 t s) ^ q = (4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ)) := by
  have hb : 0 < q / (4 * t) := div_pos hq (by linarith)
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  have hfun : (fun s : ℝ => (k1 t s) ^ q) =
      fun s => (4 * π * t) ^ (-(q / 2)) * exp (-(q / (4 * t)) * s ^ 2) := by
    ext s; exact k1_rpow_eq ht s
  rw [hfun, integral_const_mul, integral_gaussian (q / (4 * t))]
  have hdiv : π / (q / (4 * t)) = (4 * π * t) / q := by
    field_simp [ht.ne', hq.ne']
  rw [hdiv, sqrt_eq_rpow, div_rpow h4pi.le hq.le]
  calc (4 * π * t) ^ (-(q / 2)) * ((4 * π * t) ^ (1 / 2 : ℝ) / q ^ (1 / 2 : ℝ))
      = ((4 * π * t) ^ (-(q / 2)) * (4 * π * t) ^ (1 / 2 : ℝ)) * (q ^ (1 / 2 : ℝ))⁻¹ := by ring
    _ = (4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ)) := by
        rw [← rpow_add h4pi, ← rpow_neg hq.le]
        congr 2; ring

lemma integral_k1 {t : ℝ} (ht : 0 < t) : ∫ s : ℝ, k1 t s = 1 := by
  have h := integral_k1_rpow ht (q := 1) zero_lt_one
  simpa using h

lemma integrable_heatK_rpow {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    Integrable (fun x : Space n => (heatK n t x) ^ q) := by
  have hprod : Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, (k1 t (y i)) ^ q) := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ => integrable_k1_rpow ht hq
  have hcomp := (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding |>.mpr hprod
  refine hcomp.congr (.of_forall fun x => ?_)
  simp only [Function.comp_apply, heatK]
  exact Real.finsetProd_rpow _ _ (fun i _ => k1_nonneg ht (x i)) q

lemma integral_heatK_rpow {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ∫ x : Space n, (heatK n t x) ^ q =
      ((4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ))) ^ n := by
  have h1 : ∀ x : Space n, (heatK n t x) ^ q =
      (fun y : Fin n → ℝ => ∏ i : Fin n, (k1 t (y i)) ^ q)
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm x) := by
    intro x
    simp only [heatK]
    exact (Real.finsetProd_rpow _ _ (fun i _ => k1_nonneg ht (x i)) q).symm
  simp_rw [h1]
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (g := fun y : Fin n → ℝ => ∏ i : Fin n, (k1 t (y i)) ^ q)]
  rw [volume_pi, integral_fintype_prod_eq_prod (f := fun _ s => (k1 t s) ^ q)]
  simp [integral_k1_rpow ht hq]

lemma integral_heatK {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : Space n, heatK n t x = 1 := by
  have h := integral_heatK_rpow (n := n) ht (q := 1) zero_lt_one
  simpa using h

lemma lintegral_enorm_heatK_rpow {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ∫⁻ x : Space n, ‖heatK n t x‖ₑ ^ q =
      ENNReal.ofReal (((4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ))) ^ n) := by
  have hint := integrable_heatK_rpow (n := n) ht hq
  have hnn : ∀ x : Space n, 0 ≤ (heatK n t x) ^ q := fun x => rpow_nonneg (heatK_nonneg ht x) q
  rw [← integral_heatK_rpow ht hq, ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn)]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal (heatK_nonneg ht x), ENNReal.ofReal_rpow_of_nonneg (heatK_nonneg ht x) hq.le]

lemma lintegral_enorm_heatK {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫⁻ x : Space n, ‖heatK n t x‖ₑ = 1 := by
  have h := lintegral_enorm_heatK_rpow (n := n) ht (q := 1) zero_lt_one
  simpa using h

lemma heatK_rpow_norm_le {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) :
    (∫⁻ x : Space n, ‖heatK n t x‖ₑ ^ q) ^ (1 / q) ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 - 1 / q))) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  rw [lintegral_enorm_heatK_rpow ht hq0]
  have hbase_nn : 0 ≤ ((4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ))) ^ n := by
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity : (0 : ℝ) ≤ 1 / q)]
  apply ENNReal.ofReal_le_ofReal
  have hqle : q ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [rpow_neg hq0.le]
    exact inv_le_one_of_one_le₀ (one_le_rpow hq (by norm_num))
  have hstep : (4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ)) ≤ (4 * π * t) ^ ((1 - q) / 2) :=
    mul_le_of_le_one_right (rpow_pos_of_pos h4pi _).le hqle
  have hpow : ((4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ))) ^ n ≤
      ((4 * π * t) ^ ((1 - q) / 2)) ^ n :=
    pow_le_pow_left₀ (by positivity) hstep n
  calc (((4 * π * t) ^ ((1 - q) / 2) * q ^ (-(1 / 2 : ℝ))) ^ n) ^ (1 / q)
      ≤ (((4 * π * t) ^ ((1 - q) / 2)) ^ n) ^ (1 / q) :=
        rpow_le_rpow hbase_nn hpow (by positivity)
    _ = (4 * π * t) ^ (-(n : ℝ) / 2 * (1 - 1 / q)) := by
        rw [← rpow_natCast, ← rpow_mul h4pi.le, ← rpow_mul h4pi.le]
        congr 1
        field_simp [hq0.ne']
        ring

lemma eLpNorm_heatK_le {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) :
    eLpNorm (heatK n t) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 - 1 / q))) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  exact heatK_rpow_norm_le ht hq

lemma memLp_heatK {n : ℕ} {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q) :
    MemLp (heatK n t) (ENNReal.ofReal q) volume :=
  ⟨(continuous_heatK t).aestronglyMeasurable,
    lt_of_le_of_lt (eLpNorm_heatK_le ht hq) ENNReal.ofReal_lt_top⟩

/-- Pointwise Hölder bound for heat convolution in `ENNReal`. -/
lemma lintegral_heatK_mul_le {n : ℕ} {t p q : ℝ} (ht : 0 < t) (hpq : p.HolderConjugate q)
    {g : Space n → ℝ} (hg : AEStronglyMeasurable g volume) (x : Space n) :
    ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 / p))) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  have hp : 0 < p := hpq.pos
  have hq : 1 ≤ q := hpq.symm.lt.le
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
    (f := fun y => ‖heatK n t (x - y)‖ₑ) (g := fun y => ‖g y‖ₑ)
    (((continuous_heatK t).comp (continuous_const.sub continuous_id)).enorm.aemeasurable)
    hg.enorm
  have hshift : ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q =
      ∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q :=
    lintegral_sub_left_eq_self (fun y => ‖heatK n t y‖ₑ ^ q) x
  have h1q : 1 - 1 / q = 1 / p := by
    have := hpq.inv_add_inv_eq_one
    rw [one_div, one_div]; linarith
  have hk := heatK_rpow_norm_le (n := n) ht hq
  rw [h1q] at hk
  have hg_norm : (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / p) = eLpNorm g (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
  calc ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ
      ≤ (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q) ^ (1 / q) *
          (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / p) := h1
    _ = (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 / q) *
          eLpNorm g (ENNReal.ofReal p) volume := by rw [hshift, hg_norm]
    _ ≤ ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 / p))) *
          eLpNorm g (ENNReal.ofReal p) volume := by gcongr

/-- Young's inequality for `p = s` (`q = 1`): `‖K_t * g‖_p ≤ ‖g‖_p`. -/
lemma lintegral_heatK_conv_rpow_le_self {n : ℕ} {t p : ℝ} (ht : 0 < t) (hp : 1 < p)
    {g : Space n → ℝ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ p) ^ (1 / p) ≤
      eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]; field_simp [hp0.ne', this]; ring⟩
  have hq0 : 0 < q := hpq.symm.pos
  have hpoint : ∀ x : Space n,
      (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ p ≤
        ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p := by
    intro x
    have hrewrite : ∀ y : Space n,
        ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ =
          (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ) * ‖heatK n t (x - y)‖ₑ ^ (1 / q) := by
      intro y
      have hadd : ‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖heatK n t (x - y)‖ₑ ^ (1 / q) =
          ‖heatK n t (x - y)‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)]
        have h1 : 1 / p + 1 / q = 1 := by
          rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
        rw [h1, ENNReal.rpow_one]
      calc ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ
          = (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖heatK n t (x - y)‖ₑ ^ (1 / q)) * ‖g y‖ₑ := by
            rw [hadd]
        _ = (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ) * ‖heatK n t (x - y)‖ₑ ^ (1 / q) := by ring
    have hK_meas : AEMeasurable (fun y => ‖heatK n t (x - y)‖ₑ) volume :=
      ((continuous_heatK t).comp (continuous_const.sub continuous_id)).enorm.aemeasurable
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
      (f := fun y => ‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ)
      (g := fun y => ‖heatK n t (x - y)‖ₑ ^ (1 / q))
      ((hK_meas.pow_const _).mul hg.enorm) (hK_meas.pow_const _)
    have hK1 : ∫⁻ y : Space n, (‖heatK n t (x - y)‖ₑ ^ (1 / q)) ^ q = 1 := by
      have : ∀ y, (‖heatK n t (x - y)‖ₑ ^ (1 / q)) ^ q = ‖heatK n t (x - y)‖ₑ := by
        intro y; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      simp_rw [this]
      rw [lintegral_sub_left_eq_self (fun y => ‖heatK n t y‖ₑ) x, lintegral_enorm_heatK ht]
    have hA : ∀ y, (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ) ^ p =
        ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hle : ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ≤
        (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p) ^ (1 / p) := by
      calc ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ
          = ∫⁻ y : Space n, (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ) *
              ‖heatK n t (x - y)‖ₑ ^ (1 / q) := lintegral_congr hrewrite
        _ ≤ (∫⁻ y : Space n, (‖heatK n t (x - y)‖ₑ ^ (1 / p) * ‖g y‖ₑ) ^ p) ^ (1 / p) *
              (∫⁻ y : Space n, (‖heatK n t (x - y)‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) := hhol
        _ = (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p) ^ (1 / p) := by
            simp_rw [hA]; rw [hK1, ENNReal.one_rpow, mul_one]
    calc (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ p
        ≤ ((∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hle hp0.le
      _ = ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hprod_meas : AEMeasurable (Function.uncurry fun x y : Space n =>
      ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p) (volume.prod volume) := by
    have hK : AEMeasurable (fun z : Space n × Space n => ‖heatK n t (z.1 - z.2)‖ₑ)
        (volume.prod volume) :=
      ((continuous_heatK t).comp (continuous_fst.sub continuous_snd)).enorm.aemeasurable
    have hG : AEMeasurable (fun z : Space n × Space n => ‖g z.2‖ₑ ^ p) (volume.prod volume) :=
      (hg.enorm.comp_snd).pow_const p
    exact hK.mul hG
  have hswap : ∫⁻ x : Space n, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p =
      ∫⁻ y : Space n, ‖g y‖ₑ ^ p := by
    rw [lintegral_lintegral_swap hprod_meas]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))]
    have htr : ∫⁻ x : Space n, ‖heatK n t (x - y)‖ₑ = 1 := by
      have : (fun x : Space n => ‖heatK n t (x - y)‖ₑ) = fun x => ‖heatK n t (-y + x)‖ₑ := by
        ext x; rw [neg_add_eq_sub]
      rw [this, lintegral_add_left_eq_self (fun x => ‖heatK n t x‖ₑ) (-y), lintegral_enorm_heatK ht]
    rw [htr, one_mul]
  calc (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ p) ^ (1 / p)
      ≤ (∫⁻ x : Space n, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ^ p) ^ (1 / p) := by
        gcongr with x; exact hpoint x
    _ = (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / p) := by rw [hswap]
    _ = eLpNorm g (ENNReal.ofReal p) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hp0.le]

/-- Young's convolution inequality for `1 < p < s < ∞`:
`‖K_t * g‖_s ≤ (4π t)^{-(n/2)(1/p - 1/s)} ‖g‖_p`. -/
lemma lintegral_heatK_conv_rpow_le_young {n : ℕ} {t p s : ℝ} (ht : 0 < t)
    (hp : 1 < p) (hps : p < s)
    {g : Space n → ℝ} (hg : AEStronglyMeasurable g volume) :
    (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ s) ^ (1 / s) ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 / p - 1 / s))) *
        eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hs0 : 0 < s := lt_trans hp0 hps
  have hs1 : 1 < s := lt_trans hp hps
  have h1p_lt1 : 1 / p < 1 := by rw [div_lt_one hp0]; exact hp
  have h1s_pos : 0 < 1 / s := one_div_pos.mpr hs0
  have h1s_lt_1p : 1 / s < 1 / p := one_div_lt_one_div_of_lt hp0 hps
  let invq : ℝ := 1 + 1 / s - 1 / p
  have hinvq_pos : 0 < invq := by dsimp [invq]; linarith
  have hinvq_lt1 : invq < 1 := by dsimp [invq]; linarith
  let q : ℝ := 1 / invq
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div hinvq_pos]; exact hinvq_lt1
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have h1q : 1 / q = 1 + 1 / s - 1 / p := by dsimp [q]; rw [one_div_one_div]
  have h1q_sub : 1 - 1 / q = 1 / p - 1 / s := by linarith
  have hqs_pos : 0 < 1 / q - 1 / s := by linarith
  have hps_pos : 0 < 1 / p - 1 / s := by linarith
  let e1 : ℝ := 1 / s
  let e2 : ℝ := 1 / q - 1 / s
  let e3 : ℝ := 1 / p - 1 / s
  have he1_pos : 0 < e1 := h1s_pos
  have he2_pos : 0 < e2 := hqs_pos
  have he3_pos : 0 < e3 := hps_pos
  have he12 : 0 < e1 + e2 := add_pos he1_pos he2_pos
  have hesum : e1 + e2 + e3 = 1 := by dsimp [e1, e2, e3]; linarith
  let r12 : ℝ := 1 / (e1 + e2)
  let r3 : ℝ := 1 / e3
  have hr12_3 : r12.HolderConjugate r3 := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [r12]; rw [one_lt_div he12]; linarith
    · dsimp [r12, r3]; simp only [one_div, inv_inv]; exact hesum
  let u1 : ℝ := (e1 + e2) / e1
  let u2 : ℝ := (e1 + e2) / e2
  have hu12 : u1.HolderConjugate u2 := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [u1]; rw [one_lt_div he1_pos]; linarith
    · dsimp [u1, u2]
      have : e1 + e2 ≠ 0 := he12.ne'
      field_simp [this]
  have hK_meas : ∀ x : Space n, AEMeasurable (fun y => ‖heatK n t (x - y)‖ₑ) volume := fun x =>
    ((continuous_heatK t).comp (continuous_const.sub continuous_id)).enorm.aemeasurable
  have hpoint : ∀ x : Space n,
      (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ s ≤
        (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) *
          (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) *
          (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3) := by
    intro x
    let A : Space n → ℝ≥0∞ := fun y => (‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) ^ e1
    let B : Space n → ℝ≥0∞ := fun y => (‖heatK n t (x - y)‖ₑ ^ q) ^ e2
    let C : Space n → ℝ≥0∞ := fun y => (‖g y‖ₑ ^ p) ^ e3
    have hfac : ∀ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ = (A y * B y) * C y := by
      intro y
      have hKeq : ‖heatK n t (x - y)‖ₑ ^ (q * e1) * ‖heatK n t (x - y)‖ₑ ^ (q * e2) =
          ‖heatK n t (x - y)‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg (q * e1) (q * e2) (by positivity) (by positivity)]
        have hqexp : q * e1 + q * e2 = 1 := by
          dsimp [e1, e2]; field_simp [hq0.ne']; ring
        rw [hqexp, ENNReal.rpow_one]
      have hGeq : ‖g y‖ₑ ^ (p * e1) * ‖g y‖ₑ ^ (p * e3) = ‖g y‖ₑ := by
        rw [← ENNReal.rpow_add_of_nonneg (p * e1) (p * e3) (by positivity) (by positivity)]
        have hpexp : p * e1 + p * e3 = 1 := by
          dsimp [e1, e3]; field_simp [hp0.ne']; ring
        rw [hpexp, ENNReal.rpow_one]
      dsimp [A, B, C]
      rw [ENNReal.mul_rpow_of_nonneg _ _ he1_pos.le,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      calc ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ
          = (‖heatK n t (x - y)‖ₑ ^ (q * e1) * ‖heatK n t (x - y)‖ₑ ^ (q * e2)) *
              (‖g y‖ₑ ^ (p * e1) * ‖g y‖ₑ ^ (p * e3)) := by rw [hKeq, hGeq]
        _ = ‖heatK n t (x - y)‖ₑ ^ (q * e1) * ‖g y‖ₑ ^ (p * e1) *
              ‖heatK n t (x - y)‖ₑ ^ (q * e2) * ‖g y‖ₑ ^ (p * e3) := by ring
    have hA_m : AEMeasurable A volume :=
      (((hK_meas x).pow_const q).mul (hg.enorm.pow_const p)).pow_const e1
    have hB_m : AEMeasurable B volume := ((hK_meas x).pow_const q).pow_const e2
    have hC_m : AEMeasurable C volume := (hg.enorm.pow_const p).pow_const e3
    have hstep1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hr12_3 (hA_m.mul hB_m) hC_m
    have hstep2 : ∫⁻ y : Space n, (A y * B y) ^ r12 ≤
        (∫⁻ y : Space n, (A y ^ r12) ^ u1) ^ (1 / u1) *
          (∫⁻ y : Space n, (B y ^ r12) ^ u2) ^ (1 / u2) := by
      have hAB : ∀ y, (A y * B y) ^ r12 = A y ^ r12 * B y ^ r12 := fun y =>
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      simp_rw [hAB]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hu12 (hA_m.pow_const _) (hB_m.pow_const _)
    have hAr : ∀ y, (A y ^ r12) ^ u1 = ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p := by
      intro y; dsimp [A, r12, u1]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have : e1 * (1 / (e1 + e2) * ((e1 + e2) / e1)) = 1 := by
        field_simp [he12.ne', he1_pos.ne']
      rw [this, ENNReal.rpow_one]
    have hBr : ∀ y, (B y ^ r12) ^ u2 = ‖heatK n t (x - y)‖ₑ ^ q := by
      intro y; dsimp [B, r12, u2]
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have : e2 * (1 / (e1 + e2) * ((e1 + e2) / e2)) = 1 := by
        field_simp [he12.ne', he2_pos.ne']
      rw [this, ENNReal.rpow_one]
    have hCr : ∀ y, C y ^ r3 = ‖g y‖ₑ ^ p := by
      intro y; dsimp [C, r3]
      rw [← ENNReal.rpow_mul]
      have : e3 * (1 / e3) = 1 := by field_simp [he3_pos.ne']
      rw [this, ENNReal.rpow_one]
    have hle1 : ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ ≤
        ((∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) ^ (1 / u1) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q) ^ (1 / u2)) ^ (1 / r12) *
          (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / r3) := by
      calc ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ
          = ∫⁻ y : Space n, (A y * B y) * C y := lintegral_congr hfac
        _ ≤ (∫⁻ y : Space n, (A y * B y) ^ r12) ^ (1 / r12) *
              (∫⁻ y : Space n, C y ^ r3) ^ (1 / r3) := hstep1
        _ ≤ ((∫⁻ y : Space n, (A y ^ r12) ^ u1) ^ (1 / u1) *
              (∫⁻ y : Space n, (B y ^ r12) ^ u2) ^ (1 / u2)) ^ (1 / r12) *
              (∫⁻ y : Space n, C y ^ r3) ^ (1 / r3) := by gcongr
        _ = _ := by simp_rw [hAr, hBr, hCr]
    have hshift : ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q =
        ∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q :=
      lintegral_sub_left_eq_self (fun y => ‖heatK n t y‖ₑ ^ q) x
    rw [hshift] at hle1
    have hpow := ENNReal.rpow_le_rpow hle1 hs0.le
    refine hpow.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have h1 : 1 / u1 * (1 / r12 * s) = 1 := by
      dsimp [u1, r12, e1]; field_simp [he12.ne', hs0.ne']
    have h2 : 1 / u2 * (1 / r12 * s) = s * e2 := by
      dsimp [u2, r12]; field_simp [he12.ne']
    have h3 : 1 / r3 * s = s * e3 := by
      dsimp [r3]; rw [one_div_one_div, mul_comm]
    rw [h1, h2, h3, ENNReal.rpow_one]
  have hprod_meas : AEMeasurable (Function.uncurry fun x y : Space n =>
      ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) (volume.prod volume) := by
    have hK : AEMeasurable (fun z : Space n × Space n => ‖heatK n t (z.1 - z.2)‖ₑ ^ q)
        (volume.prod volume) :=
      (((continuous_heatK t).comp (continuous_fst.sub continuous_snd)).enorm.aemeasurable).pow_const q
    have hG : AEMeasurable (fun z : Space n × Space n => ‖g z.2‖ₑ ^ p) (volume.prod volume) :=
      (hg.enorm.comp_snd).pow_const p
    exact hK.mul hG
  have hK_lt_top : ∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q ≠ ⊤ := by
    rw [lintegral_enorm_heatK_rpow ht hq0]; exact ENNReal.ofReal_ne_top
  have hswap : ∫⁻ x : Space n, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p =
      (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) * (∫⁻ y : Space n, ‖g y‖ₑ ^ p) := by
    rw [lintegral_lintegral_swap hprod_meas]
    have hinner : ∀ y : Space n,
        ∫⁻ x : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p =
          (∫⁻ x : Space n, ‖heatK n t x‖ₑ ^ q) * ‖g y‖ₑ ^ p := by
      intro y
      rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))]
      congr 1
      have : (fun x : Space n => ‖heatK n t (x - y)‖ₑ ^ q) = fun x => ‖heatK n t (-y + x)‖ₑ ^ q := by
        ext x; rw [neg_add_eq_sub]
      rw [this, lintegral_add_left_eq_self (fun x => ‖heatK n t x‖ₑ ^ q) (-y)]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hK_lt_top]
  by_cases hgtop : ∫⁻ y : Space n, ‖g y‖ₑ ^ p = ⊤
  · have : eLpNorm g (ENNReal.ofReal p) volume = ⊤ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, hgtop, ENNReal.top_rpow_of_pos (by positivity)]
    rw [this, ENNReal.mul_top]
    · exact le_top
    · rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact rpow_pos_of_pos (four_pi_t_pos ht) _
  · have hC1_ne : (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_lt_top
    have hC2_ne : (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hgtop
    have hint_le : ∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ s ≤
        (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 + s * e2) *
          (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 + s * e3) := by
      have hKmul : (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 + s * e2) =
          (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) *
            (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) := by
        rw [ENNReal.rpow_add_of_nonneg 1 (s * e2) zero_le_one (by positivity), ENNReal.rpow_one]
      have hGmul : (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 + s * e3) =
          (∫⁻ y : Space n, ‖g y‖ₑ ^ p) * (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3) := by
        rw [ENNReal.rpow_add_of_nonneg 1 (s * e3) zero_le_one (by positivity), ENNReal.rpow_one]
      calc ∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ s
          ≤ ∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) *
              ((∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) *
               (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3)) := by
            gcongr with x; rw [← mul_assoc]; exact hpoint x
        _ = (∫⁻ x : Space n, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ ^ q * ‖g y‖ₑ ^ p) *
              ((∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) *
               (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3)) :=
            lintegral_mul_const' _ _ (ENNReal.mul_ne_top hC1_ne hC2_ne)
        _ = ((∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) * (∫⁻ y : Space n, ‖g y‖ₑ ^ p)) *
              ((∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (s * e2) *
               (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (s * e3)) := by rw [hswap]
        _ = (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 + s * e2) *
              (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 + s * e3) := by
            rw [hKmul, hGmul]; ring
    have hk := heatK_rpow_norm_le (n := n) ht hq1.le
    rw [h1q_sub] at hk
    have hpow := ENNReal.rpow_le_rpow hint_le (by positivity : 0 ≤ 1 / s)
    calc (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖g y‖ₑ) ^ s) ^ (1 / s)
        ≤ ((∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 + s * e2) *
            (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 + s * e3)) ^ (1 / s) := hpow
      _ = (∫⁻ y : Space n, ‖heatK n t y‖ₑ ^ q) ^ (1 / q) *
            (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          have heq1 : (1 + s * e2) * (1 / s) = 1 / q := by
            dsimp [e2]; field_simp [hs0.ne']; ring
          have heq2 : (1 + s * e3) * (1 / s) = 1 / p := by
            dsimp [e3]; field_simp [hs0.ne']; ring
          rw [heq1, heq2]
      _ ≤ ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 / p - 1 / s))) *
            eLpNorm g (ENNReal.ofReal p) volume := by
          have hg_norm : (∫⁻ y : Space n, ‖g y‖ₑ ^ p) ^ (1 / p) =
              eLpNorm g (ENNReal.ofReal p) volume := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hp0]) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal hp0.le]
          rw [hg_norm]
          gcongr

/-- Time derivative of `heatK n t z`. -/
noncomputable def heatKDt (n : ℕ) (t : ℝ) (z : Space n) : ℝ :=
  ∑ i : Fin n, k1Dt t (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (z j)

/-- First spatial partial derivative of `heatK n t` in direction `i`. -/
noncomputable def heatKD1 (n : ℕ) (i : Fin n) (t : ℝ) (z : Space n) : ℝ :=
  k1Ds t (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (z j)

/-- Second spatial partial derivative of `heatK n t` in direction `i`. -/
noncomputable def heatKD2 (n : ℕ) (i : Fin n) (t : ℝ) (z : Space n) : ℝ :=
  k1Dt t (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (z j)

/-- Standard orthonormal basis vector `e_i` in `Space n`. -/
noncomputable abbrev stdBasis (n : ℕ) (i : Fin n) : Space n :=
  EuclideanSpace.basisFun (Fin n) ℝ i

lemma stdBasis_apply (n : ℕ) (i j : Fin n) :
    stdBasis n i j = if j = i then 1 else 0 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Elementary Gaussian absorption: `u * exp (-u) ≤ 1`. -/
lemma mul_exp_neg_le_one {u : ℝ} : u * exp (-u) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos u)]
  linarith [add_one_le_exp u]

/-- `k1 t s ≤ √2 * k1 (2 * t) s` for `t > 0`. -/
lemma k1_le_mul_k1_two {t : ℝ} (ht : 0 < t) (s : ℝ) :
    k1 t s ≤ √2 * k1 (2 * t) s := by
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  unfold k1
  have hpref : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h4pi.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  rw [hpref]
  have hhexp : exp (-(s ^ 2 / (4 * t))) ≤ exp (-(s ^ 2 / (4 * (2 * t)))) := by
    apply exp_le_exp.mpr
    have : 0 ≤ s ^ 2 / (8 * t) := div_nonneg (sq_nonneg s) (by linarith)
    linarith [show -(s ^ 2 / (4 * (2 * t))) - -(s ^ 2 / (4 * t)) = s ^ 2 / (8 * t) by ring]
  have hnn : 0 ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by positivity
  calc √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * t)))
      ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t)))) :=
        mul_le_mul_of_nonneg_left hhexp hnn
    _ = √2 * ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) :=
        mul_assoc _ _ _

/-- `|k1Ds t s| ≤ C * k1 (2 * t) s`. -/
lemma abs_k1Ds_le {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |k1Ds t s| ≤ (√2 * (1 + 8 * t) / (2 * t)) * k1 (2 * t) s := by
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  have hpref : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h4pi.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have habs_s : |s| * exp (-(s ^ 2 / (8 * t))) ≤ 1 + 8 * t := by
    have h1 : |s| ≤ 1 + s ^ 2 := by
      have : 0 ≤ (|s| - 1) ^ 2 := sq_nonneg _
      have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith
    have h2 : exp (-(s ^ 2 / (8 * t))) ≤ 1 := by
      rw [exp_le_one_iff]; have : 0 ≤ s ^ 2 / (8 * t) := div_nonneg (sq_nonneg s) (by linarith); linarith
    have h3 : s ^ 2 * exp (-(s ^ 2 / (8 * t))) ≤ 8 * t := by
      have hu := mul_exp_neg_le_one (u := s ^ 2 / (8 * t))
      have := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 8 * t)
      have hsimp : 8 * t * (s ^ 2 / (8 * t) * exp (-(s ^ 2 / (8 * t)))) =
          s ^ 2 * exp (-(s ^ 2 / (8 * t))) := by field_simp [ht.ne']
      linarith
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-(s ^ 2 / (8 * t)))).le
    linarith
  unfold k1Ds k1
  rw [abs_mul, abs_neg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * t),
    abs_of_pos (mul_pos (rpow_pos_of_pos h4pi _) (exp_pos _)), hpref]
  have hexpsplit : exp (-(s ^ 2 / (4 * t))) =
      exp (-(s ^ 2 / (8 * t))) * exp (-(s ^ 2 / (4 * (2 * t)))) := by
    rw [← exp_add]; congr 1; ring
  rw [hexpsplit]
  have hfac : |s| / (2 * t) * (√2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) *
      (exp (-(s ^ 2 / (8 * t))) * exp (-(s ^ 2 / (4 * (2 * t)))))) =
      (|s| * exp (-(s ^ 2 / (8 * t)))) *
        (√2 / (2 * t) * ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t)))))) := by
    ring
  rw [hfac]
  have hnn : 0 ≤ √2 / (2 * t) * ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by
    positivity
  calc (|s| * exp (-(s ^ 2 / (8 * t)))) *
        (√2 / (2 * t) * ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))))
      ≤ (1 + 8 * t) *
        (√2 / (2 * t) * ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t)))))) :=
        mul_le_mul_of_nonneg_right habs_s hnn
    _ = √2 * (1 + 8 * t) / (2 * t) *
        ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by ring

/-- `|k1Dt t s| ≤ (5 * √2 / (2 * t)) * k1 (2 * t) s`. -/
lemma abs_k1Dt_le {t : ℝ} (ht : 0 < t) (s : ℝ) :
    |k1Dt t s| ≤ (5 * √2 / (2 * t)) * k1 (2 * t) s := by
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  have hpref : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h4pi.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have htri : |s ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| ≤ s ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
    have ha : 0 ≤ s ^ 2 / (4 * t ^ 2) := by positivity
    have hb : 0 ≤ 1 / (2 * t) := by positivity
    calc |s ^ 2 / (4 * t ^ 2) - 1 / (2 * t)|
        ≤ |s ^ 2 / (4 * t ^ 2)| + |1 / (2 * t)| := abs_sub _ _
      _ = s ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hbound : (s ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * exp (-(s ^ 2 / (8 * t))) ≤ 5 / (2 * t) := by
    have h1 : exp (-(s ^ 2 / (8 * t))) ≤ 1 := by
      rw [exp_le_one_iff]; have : 0 ≤ s ^ 2 / (8 * t) := div_nonneg (sq_nonneg s) (by linarith); linarith
    have hu := mul_exp_neg_le_one (u := s ^ 2 / (8 * t))
    have h2 : s ^ 2 / (4 * t ^ 2) * exp (-(s ^ 2 / (8 * t))) ≤ 2 / t := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 / t)
      have hsimp : 2 / t * (s ^ 2 / (8 * t) * exp (-(s ^ 2 / (8 * t)))) =
          s ^ 2 / (4 * t ^ 2) * exp (-(s ^ 2 / (8 * t))) := by field_simp [ht.ne']; ring
      linarith
    have h3 : 1 / (2 * t) * exp (-(s ^ 2 / (8 * t))) ≤ 1 / (2 * t) :=
      mul_le_of_le_one_right (by positivity) h1
    have : 2 / t + 1 / (2 * t) = 5 / (2 * t) := by field_simp [ht.ne']; ring
    linarith
  unfold k1Dt k1
  rw [abs_mul, abs_of_pos (mul_pos (rpow_pos_of_pos h4pi _) (exp_pos _)), hpref]
  have hexpsplit : exp (-(s ^ 2 / (4 * t))) =
      exp (-(s ^ 2 / (8 * t))) * exp (-(s ^ 2 / (4 * (2 * t)))) := by
    rw [← exp_add]; congr 1; ring
  rw [hexpsplit]
  have hnn : 0 ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t)))) := by
    positivity
  calc |s ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| *
        (√2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) *
          (exp (-(s ^ 2 / (8 * t))) * exp (-(s ^ 2 / (4 * (2 * t))))))
      = (|s ^ 2 / (4 * t ^ 2) - 1 / (2 * t)| * exp (-(s ^ 2 / (8 * t)))) *
          (√2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by ring
    _ ≤ ((s ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * exp (-(s ^ 2 / (8 * t)))) *
          (√2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by
        gcongr
    _ ≤ (5 / (2 * t)) *
          (√2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by
        gcongr
    _ = 5 * √2 / (2 * t) *
          ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(s ^ 2 / (4 * (2 * t))))) := by ring

/-- Uniform comparison `k1 t s ≤ (t₂ / t₁)^(1/2) * k1 t₂ s` for `0 < t₁ ≤ t ≤ t₂`. -/
lemma k1_le_k1_of_le {t₁ t t₂ : ℝ} (ht₁ : 0 < t₁) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (s : ℝ) :
    k1 t s ≤ (t₂ / t₁) ^ (1 / 2 : ℝ) * k1 t₂ s := by
  have ht : 0 < t := lt_of_lt_of_le ht₁ h1
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht h2
  unfold k1
  have h1p : (4 * π * t) ^ (-(1 / 2 : ℝ)) ≤ (t₂ / t₁) ^ (1 / 2 : ℝ) * (4 * π * t₂) ^ (-(1 / 2 : ℝ)) := by
    have h4pi : 0 < 4 * π := mul_pos (by norm_num) pi_pos
    have hsplit : (t₂ / t₁) ^ (1 / 2 : ℝ) * (4 * π * t₂) ^ (-(1 / 2 : ℝ)) =
        (4 * π * t₁) ^ (-(1 / 2 : ℝ)) := by
      rw [div_rpow ht₂.le ht₁.le, mul_rpow h4pi.le ht₂.le, mul_rpow h4pi.le ht₁.le]
      rw [rpow_neg ht₂.le, rpow_neg ht₁.le]
      have hne : t₂ ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos ht₂ _).ne'
      field_simp [hne]
    rw [hsplit, rpow_neg (four_pi_t_pos ht).le, rpow_neg (four_pi_t_pos ht₁).le]
    apply inv_anti₀ (rpow_pos_of_pos (four_pi_t_pos ht₁) _)
    exact rpow_le_rpow (four_pi_t_pos ht₁).le (by nlinarith [pi_pos]) (by norm_num)
  have hexp : exp (-(s ^ 2 / (4 * t))) ≤ exp (-(s ^ 2 / (4 * t₂))) := by
    apply exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (sq_nonneg s) (by linarith) (by linarith)
  have hnn : 0 ≤ (t₂ / t₁) ^ (1 / 2 : ℝ) * (4 * π * t₂) ^ (-(1 / 2 : ℝ)) := by positivity
  rw [← mul_assoc]
  exact mul_le_mul h1p hexp (exp_pos _).le hnn

/-- Bound `|heatKD1 n i t z| ≤ C * heatK n (2 * t) z`. -/
lemma abs_heatKD1_le {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) (z : Space n) :
    |heatKD1 n i t z| ≤ ((√2) ^ n * (1 + 8 * t) / (2 * t)) * heatK n (2 * t) z := by
  unfold heatKD1
  rw [abs_mul, abs_of_pos (Finset.prod_pos fun j _ => k1_pos ht (z j))]
  have hrest : ∏ j ∈ Finset.univ.erase i, k1 t (z j) ≤
      (√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) := by
    calc ∏ j ∈ Finset.univ.erase i, k1 t (z j)
        ≤ ∏ j ∈ Finset.univ.erase i, (√2 * k1 (2 * t) (z j)) :=
          Finset.prod_le_prod (fun j _ => k1_nonneg ht (z j)) (fun j _ => k1_le_mul_k1_two ht (z j))
      _ = (∏ _j ∈ Finset.univ.erase i, √2) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) :=
          Finset.prod_mul_distrib
      _ = (√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hprod_eq : k1 (2 * t) (z i) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) =
      heatK n (2 * t) z :=
    Finset.mul_prod_erase Finset.univ (fun j => k1 (2 * t) (z j)) (Finset.mem_univ i)
  have hpow : √2 * (√2) ^ (n - 1) = (√2) ^ n := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    rw [← pow_succ', Nat.sub_add_cancel hn]
  calc |k1Ds t (z i)| * ∏ j ∈ Finset.univ.erase i, k1 t (z j)
      ≤ ((√2 * (1 + 8 * t) / (2 * t)) * k1 (2 * t) (z i)) *
          ((√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j)) :=
        mul_le_mul (abs_k1Ds_le ht (z i)) hrest
          (Finset.prod_nonneg fun j _ => k1_nonneg ht (z j))
          (mul_nonneg (by positivity) (k1_nonneg (by linarith) (z i)))
    _ = ((√2 * (√2) ^ (n - 1)) * (1 + 8 * t) / (2 * t)) *
          (k1 (2 * t) (z i) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j)) := by ring
    _ = ((√2) ^ n * (1 + 8 * t) / (2 * t)) * heatK n (2 * t) z := by rw [hpow, hprod_eq]

/-- Bound `|heatKD2 n i t z| ≤ (5 * (√2)^n / (2 * t)) * heatK n (2 * t) z`. -/
lemma abs_heatKD2_le {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) (z : Space n) :
    |heatKD2 n i t z| ≤ (5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) z := by
  unfold heatKD2
  rw [abs_mul, abs_of_pos (Finset.prod_pos fun j _ => k1_pos ht (z j))]
  have hrest : ∏ j ∈ Finset.univ.erase i, k1 t (z j) ≤
      (√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) := by
    calc ∏ j ∈ Finset.univ.erase i, k1 t (z j)
        ≤ ∏ j ∈ Finset.univ.erase i, (√2 * k1 (2 * t) (z j)) :=
          Finset.prod_le_prod (fun j _ => k1_nonneg ht (z j)) (fun j _ => k1_le_mul_k1_two ht (z j))
      _ = (∏ _j ∈ Finset.univ.erase i, √2) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) :=
          Finset.prod_mul_distrib
      _ = (√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hprod_eq : k1 (2 * t) (z i) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j) =
      heatK n (2 * t) z :=
    Finset.mul_prod_erase Finset.univ (fun j => k1 (2 * t) (z j)) (Finset.mem_univ i)
  have hpow : √2 * (√2) ^ (n - 1) = (√2) ^ n := by
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
    rw [← pow_succ', Nat.sub_add_cancel hn]
  calc |k1Dt t (z i)| * ∏ j ∈ Finset.univ.erase i, k1 t (z j)
      ≤ ((5 * √2 / (2 * t)) * k1 (2 * t) (z i)) *
          ((√2) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j)) :=
        mul_le_mul (abs_k1Dt_le ht (z i)) hrest
          (Finset.prod_nonneg fun j _ => k1_nonneg ht (z j))
          (mul_nonneg (by positivity) (k1_nonneg (by linarith) (z i)))
    _ = (5 * (√2 * (√2) ^ (n - 1)) / (2 * t)) *
          (k1 (2 * t) (z i) * ∏ j ∈ Finset.univ.erase i, k1 (2 * t) (z j)) := by ring
    _ = (5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) z := by rw [hpow, hprod_eq]

/-- Bound `|heatKDt n t z| ≤ (n * 5 * (√2)^n / (2 * t)) * heatK n (2 * t) z`. -/
lemma abs_heatKDt_le {n : ℕ} {t : ℝ} (ht : 0 < t) (z : Space n) :
    |heatKDt n t z| ≤ ((n : ℝ) * (5 * (√2) ^ n / (2 * t))) * heatK n (2 * t) z := by
  unfold heatKDt
  calc |∑ i : Fin n, k1Dt t (z i) * ∏ j ∈ Finset.univ.erase i, k1 t (z j)|
      ≤ ∑ i : Fin n, |heatKD2 n i t z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) z :=
        Finset.sum_le_sum fun i _ => abs_heatKD2_le i ht z
    _ = ((n : ℝ) * (5 * (√2) ^ n / (2 * t))) * heatK n (2 * t) z := by simp [mul_assoc]

/-- Uniform comparison for `heatK`: `heatK n t z ≤ (t₂ / t₁)^(n/2) * heatK n t₂ z`. -/
lemma heatK_le_heatK_of_le {n : ℕ} {t₁ t t₂ : ℝ} (ht₁ : 0 < t₁) (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (z : Space n) :
    heatK n t z ≤ ((t₂ / t₁) ^ (1 / 2 : ℝ)) ^ n * heatK n t₂ z := by
  have ht : 0 < t := lt_of_lt_of_le ht₁ h1
  unfold heatK
  calc ∏ i : Fin n, k1 t (z i)
      ≤ ∏ i : Fin n, ((t₂ / t₁) ^ (1 / 2 : ℝ) * k1 t₂ (z i)) :=
        Finset.prod_le_prod (fun i _ => k1_nonneg ht (z i)) (fun i _ => k1_le_k1_of_le ht₁ h1 h2 (z i))
    _ = ((t₂ / t₁) ^ (1 / 2 : ℝ)) ^ n * ∏ i : Fin n, k1 t₂ (z i) := by
        rw [Finset.prod_mul_distrib]; simp

/-- `HasDerivAt` of `heatK n τ z` in `τ > 0`. -/
lemma hasDerivAt_heatK_t {n : ℕ} {t : ℝ} (ht : 0 < t) (z : Space n) :
    HasDerivAt (fun τ => heatK n τ z) (heatKDt n t z) t := by
  have h := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
    (f := fun i τ => k1 τ (z i)) (f' := fun i => k1Dt t (z i)) (x := t)
    (fun i _ => hasDerivAt_k1_t ht (z i))
  have hfun : (∏ i ∈ (Finset.univ : Finset (Fin n)), fun τ => k1 τ (z i)) =
      fun τ => heatK n τ z := by
    ext τ; simp [heatK]
  rw [hfun] at h
  have hval : ∑ i ∈ (Finset.univ : Finset (Fin n)),
      (∏ j ∈ Finset.univ.erase i, k1 t (z j)) • k1Dt t (z i) = heatKDt n t z := by
    unfold heatKDt
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_eq_mul, mul_comm]
  rw [hval] at h
  exact h

/-- Smoothness of `k1 t` in `s`. -/
lemma contDiff_k1 (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (k1 t) := by
  unfold k1
  fun_prop

/-- Smoothness of `k1Ds t` in `s`. -/
lemma contDiff_k1Ds (t : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (k1Ds t) := by
  unfold k1Ds
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun s : ℝ => -(s / (2 * t))) := by fun_prop
  exact h1.mul (contDiff_k1 t)

/-- Helper: finite product of smooth real-valued functions is smooth. -/
lemma contDiff_finset_prod {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {g : ι → Space n → ℝ} (hg : ∀ i ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (g i)) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : Space n => ∏ i ∈ s, g i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have hfun : (fun y : Space n => ∏ i ∈ insert a s, g i y) =
        fun y => g a y * ∏ i ∈ s, g i y := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Smoothness of coordinate projection `y ↦ (x - y) i`. -/
lemma contDiff_sub_coord {n : ℕ} (x : Space n) (i : Fin n) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : Space n => (x - y) i) :=
  ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).contDiff).comp (contDiff_const.sub contDiff_id)

/-- Smoothness of `y ↦ heatK n t (x - y)`. -/
lemma contDiff_heatK_sub {n : ℕ} (t : ℝ) (x : Space n) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : Space n => heatK n t (x - y)) := by
  unfold heatK
  exact contDiff_finset_prod Finset.univ fun i _ => (contDiff_k1 t).comp (contDiff_sub_coord x i)

/-- Smoothness of `y ↦ -heatKD1 n i t (x - y)`. -/
lemma contDiff_neg_heatKD1_sub {n : ℕ} (i : Fin n) (t : ℝ) (x : Space n) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : Space n => -heatKD1 n i t (x - y)) := by
  unfold heatKD1
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : Space n => k1Ds t ((x - y) i)) :=
    (contDiff_k1Ds t).comp (contDiff_sub_coord x i)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω)
      (fun y : Space n => ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j)) :=
    contDiff_finset_prod (Finset.univ.erase i) fun j _ =>
      (contDiff_k1 t).comp (contDiff_sub_coord x j)
  exact (h1.mul h2).neg

/-- Directional derivative equals `fderiv` applied to the direction. -/
lemma fderiv_eq_of_hasDerivAt_line {n : ℕ} {g : Space n → ℝ} {y v : Space n} {d : ℝ}
    (hg : DifferentiableAt ℝ g y)
    (hd : HasDerivAt (fun s : ℝ => g (y + s • v)) d 0) :
    fderiv ℝ g y v = d := by
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    simpa using this
  have h0 : y + (0 : ℝ) • v = y := by simp
  have hg0 : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
    rw [h0]; exact hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt (0 : ℝ) hline).unique hd

/-- First partial derivative of `y ↦ heatK n t (x - y)` in direction `e_i`. -/
lemma fderiv_heatK_sub_basis {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) (x y : Space n) :
    fderiv ℝ (fun z : Space n => heatK n t (x - z)) y (stdBasis n i) =
      -heatKD1 n i t (x - y) := by
  apply fderiv_eq_of_hasDerivAt_line
  · exact ((contDiff_heatK_sub t x).differentiable (by simp)) y
  · have hrewrite : (fun s : ℝ => heatK n t (x - (y + s • stdBasis n i))) =
        fun s => k1 t ((x - y) i - s) * ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j) := by
      ext s
      unfold heatK
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · have hci : (x - (y + s • stdBasis n i)) i = (x - y) i - s := by
          simp; ring
        rw [hci]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
    rw [hrewrite]
    have hsub : HasDerivAt (fun s : ℝ => (x - y) i - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub ((x - y) i)
    have hk0 : HasDerivAt (k1 t) (k1Ds t ((x - y) i)) ((x - y) i - (0 : ℝ)) := by
      rw [sub_zero]; exact hasDerivAt_k1_s ht ((x - y) i)
    have hk : HasDerivAt (fun s : ℝ => k1 t ((x - y) i - s)) (k1Ds t ((x - y) i) * (-1)) 0 :=
      hk0.comp (0 : ℝ) hsub
    have hval : k1Ds t ((x - y) i) * (-1) * ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j) =
        -heatKD1 n i t (x - y) := by
      unfold heatKD1; ring
    rw [← hval]
    exact hk.mul_const _

/-- Second partial derivative of `y ↦ heatK n t (x - y)` in direction `e_i`. -/
lemma fderiv_neg_heatKD1_sub_basis {n : ℕ} (i : Fin n) {t : ℝ} (ht : 0 < t) (x y : Space n) :
    fderiv ℝ (fun z : Space n => -heatKD1 n i t (x - z)) y (stdBasis n i) =
      heatKD2 n i t (x - y) := by
  apply fderiv_eq_of_hasDerivAt_line
  · exact ((contDiff_neg_heatKD1_sub i t x).differentiable (by simp)) y
  · have hrewrite : (fun s : ℝ => -heatKD1 n i t (x - (y + s • stdBasis n i))) =
        fun s => (-k1Ds t ((x - y) i - s)) * ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j) := by
      ext s
      unfold heatKD1
      rw [← neg_mul]
      congr 1
      · have hci : (x - (y + s • stdBasis n i)) i = (x - y) i - s := by
          simp; ring
        rw [hci]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [hji]
    rw [hrewrite]
    have hsub : HasDerivAt (fun s : ℝ => (x - y) i - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub ((x - y) i)
    have hk0 : HasDerivAt (k1Ds t) (k1Dt t ((x - y) i)) ((x - y) i - (0 : ℝ)) := by
      rw [sub_zero]; exact hasDerivAt_k1_ds ht ((x - y) i)
    have hk : HasDerivAt (fun s : ℝ => k1Ds t ((x - y) i - s)) (k1Dt t ((x - y) i) * (-1)) 0 :=
      hk0.comp (0 : ℝ) hsub
    have hval : -(k1Dt t ((x - y) i) * (-1)) * ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j) =
        heatKD2 n i t (x - y) := by
      unfold heatKD2; ring
    rw [← hval]
    exact hk.neg.mul_const _

/-- Product rule for directional `fderiv`. -/
lemma fderiv_mul_apply {n : ℕ} {f g : Space n → ℝ} {y v : Space n}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z * g z) y v = fderiv ℝ f y v * g y + f y * fderiv ℝ g y v := by
  have h := congrArg (fun L : Space n →L[ℝ] ℝ => L v) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) y v = fderiv ℝ f y v * g y + f y * fderiv ℝ g y v
  rw [h]
  simp [add_comm, mul_comm]

/-- `IsTest` is preserved under partial derivative `y ↦ fderiv ℝ φ y v`. -/
lemma isTest_fderiv_apply {n : ℕ} {φ : Space n → ℝ} (hφ : OMA.S_mo_397058.IsTest φ) (v : Space n) :
    OMA.S_mo_397058.IsTest (fun y => fderiv ℝ φ y v) := by
  refine ⟨?_, ?_⟩
  · have hfd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fderiv ℝ φ) :=
      hφ.1.fderiv_right (m := ((⊤ : ℕ∞) : ℕ∞ω)) (by simp)
    exact hfd.clm_apply contDiff_const
  · exact (hφ.2.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ v).map_zero

/-- Expansion of `inner ℝ w (gradient φ y)` in the standard orthonormal basis. -/
lemma inner_gradient_eq_sum {n : ℕ} {φ : Space n → ℝ} {y : Space n}
    (hφ : DifferentiableAt ℝ φ y) (w : Space n) :
    inner ℝ w (gradient φ y) = ∑ i : Fin n, inner ℝ w (stdBasis n i) * fderiv ℝ φ y (stdBasis n i) := by
  have hgrad : HasGradientAt φ (gradient φ y) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : (InnerProductSpace.toDual ℝ (Space n)) (gradient φ y) = fderiv ℝ φ y := by
      unfold gradient
      exact LinearIsometryEquiv.apply_symm_apply _ _
    rw [hdual]
    exact hφ.hasFDerivAt
  have hfd : ∀ v : Space n, inner ℝ (gradient φ y) v = fderiv ℝ φ y v := by
    intro v
    have h1 := (hasGradientAt_iff_hasFDerivAt.mp hgrad).fderiv
    rw [h1]
    rfl
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' (gradient φ y)]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [stdBasis]
  rw [real_inner_smul_right, real_inner_comm (gradient φ y) _, hfd (stdBasis n i), mul_comm]

/-- Elementary Hölder integrability on `Space n`. -/
lemma integrable_mul_of_memLp {n : ℕ} {u v : Space n → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hu : MemLp u (ENNReal.ofReal p) volume) (hv : MemLp v (ENNReal.ofReal q) volume) :
    Integrable (fun y : Space n => u y * v y) volume := by
  refine ⟨hu.aestronglyMeasurable.mul hv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h1 : (∫⁻ y : Space n, ‖u y * v y‖ₑ) ≤
      (∫⁻ y : Space n, ‖u y‖ₑ ^ p) ^ (1 / p) * (∫⁻ y : Space n, ‖v y‖ₑ ^ q) ^ (1 / q) := by
    calc (∫⁻ y : Space n, ‖u y * v y‖ₑ)
        = ∫⁻ y : Space n, ‖u y‖ₑ * ‖v y‖ₑ := by
          refine lintegral_congr fun y => ?_; simp [enorm_mul]
      _ ≤ (∫⁻ y : Space n, ‖u y‖ₑ ^ p) ^ (1 / p) * (∫⁻ y : Space n, ‖v y‖ₑ ^ q) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
            hu.aestronglyMeasurable.enorm hv.aestronglyMeasurable.enorm
  have h2 : (∫⁻ y : Space n, ‖u y‖ₑ ^ p) ^ (1 / p) = eLpNorm u (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal hp0.le]
  have h3 : (∫⁻ y : Space n, ‖v y‖ₑ ^ q) ^ (1 / q) = eLpNorm v (ENNReal.ofReal q) volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.toReal_ofReal hq0.le]
  rw [h2, h3] at h1
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top hu.eLpNorm_lt_top hv.eLpNorm_lt_top)

/-- `y ↦ heatK n t (x - y) * u y` is integrable for `t > 0` and `u ∈ L^p` (`1 < p`). -/
lemma integrable_heatK_mul {n : ℕ} {u : Space n → ℝ} {p : ℝ} (hp : 1 < p)
    (hup : MemLp u (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) (x : Space n) :
    Integrable (fun y : Space n => heatK n t (x - y) * u y) volume := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]; field_simp [hp0.ne', this]; ring⟩
  refine ⟨((continuous_heatK t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
    hup.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h1 : (∫⁻ y : Space n, ‖heatK n t (x - y) * u y‖ₑ) ≤
      ENNReal.ofReal ((4 * π * t) ^ (-(n : ℝ) / 2 * (1 / p))) *
        eLpNorm u (ENNReal.ofReal p) volume := by
    calc (∫⁻ y : Space n, ‖heatK n t (x - y) * u y‖ₑ)
        = ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖u y‖ₑ := by
          refine lintegral_congr fun y => ?_; simp [enorm_mul]
      _ ≤ _ := lintegral_heatK_mul_le ht hpq hup.aestronglyMeasurable x
  exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hup.eLpNorm_lt_top)

/-- Weak integration by parts twice for any test function `φ` under `HasWeakGradient` and the PDE. -/
lemma integral_u_laplacian_test {n : ℕ} {u f : Space n → ℝ} {du : Space n → Space n}
    (hdu_lp : MemLp du 2 volume)
    (hu_lp : ∃ p : ℝ, 1 < p ∧ MemLp u (ENNReal.ofReal p) volume)
    (hgrad : OMA.S_mo_397058.HasWeakGradient u du)
    (hpde : ∀ φ : Space n → ℝ, OMA.S_mo_397058.IsTest φ →
      (∫ y, inner ℝ (du y) (gradient φ y)) = ∫ y, f y * φ y)
    {φ : Space n → ℝ} (hφ : OMA.S_mo_397058.IsTest φ) :
    (∫ y, u y * ∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i)) =
      -(∫ y, f y * φ y) := by
  rcases hu_lp with ⟨p, hp1, hup⟩
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'
    dsimp [q]; field_simp [hp0.ne', this]; ring⟩
  have hint_u : ∀ i : Fin n,
      Integrable (fun y => u y * fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i)) := by
    intro i
    have htest2 := isTest_fderiv_apply (isTest_fderiv_apply hφ (stdBasis n i)) (stdBasis n i)
    have hq_lp : MemLp (fun y => fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i))
        (ENNReal.ofReal q) volume :=
      htest2.1.continuous.memLp_of_hasCompactSupport htest2.2
    exact integrable_mul_of_memLp hpq hup hq_lp
  have hint_du : ∀ i : Fin n,
      Integrable (fun y => inner ℝ (du y) (stdBasis n i) * fderiv ℝ φ y (stdBasis n i)) := by
    intro i
    have htest1 := isTest_fderiv_apply hφ (stdBasis n i)
    have hdu_i : MemLp (fun y => inner ℝ (du y) (stdBasis n i)) (ENNReal.ofReal 2) volume := by
      have h2eq : (ENNReal.ofReal (2 : ℝ)) = (2 : ℝ≥0∞) := by norm_num
      rw [h2eq]
      refine hdu_lp.of_le_mul (c := 1) ?_ (.of_forall fun y => ?_)
      · exact hdu_lp.aestronglyMeasurable.inner aestronglyMeasurable_const
      · rw [one_mul, Real.norm_eq_abs]
        calc |inner ℝ (du y) (stdBasis n i)|
            ≤ ‖du y‖ * ‖stdBasis n i‖ := abs_real_inner_le_norm _ _
          _ = ‖du y‖ := by
              rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, mul_one]
    have hphi_i : MemLp (fun y => fderiv ℝ φ y (stdBasis n i)) (ENNReal.ofReal 2) volume :=
      htest1.1.continuous.memLp_of_hasCompactSupport htest1.2
    have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    exact integrable_mul_of_memLp h22 hdu_i hphi_i
  have hsum_u :
      (∫ y, u y * ∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i)) =
        ∑ i : Fin n, ∫ y, u y * fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i) := by
    simp_rw [Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => hint_u i
  have hsum_du :
      (∑ i : Fin n, ∫ y, inner ℝ (du y) (stdBasis n i) * fderiv ℝ φ y (stdBasis n i)) =
        ∫ y, inner ℝ (du y) (gradient φ y) := by
    rw [← integral_finsetSum _ fun i _ => hint_du i]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact (inner_gradient_eq_sum ((hφ.1.differentiable (by simp)) y) (du y)).symm
  rw [hsum_u]
  have hstep : ∀ i : Fin n,
      (∫ y, u y * fderiv ℝ (fun z => fderiv ℝ φ z (stdBasis n i)) y (stdBasis n i)) =
        -(∫ y, inner ℝ (du y) (stdBasis n i) * fderiv ℝ φ y (stdBasis n i)) := fun i =>
    hgrad (stdBasis n i) (fun z => fderiv ℝ φ z (stdBasis n i)) (isTest_fderiv_apply hφ (stdBasis n i))
  simp_rw [hstep, Finset.sum_neg_distrib, hsum_du, hpde φ hφ]

/-- Scaling rule for directional `fderiv`. -/
lemma fderiv_comp_const_smul {n : ℕ} {g : Space n → ℝ} {c : ℝ} {y v : Space n}
    (hg : DifferentiableAt ℝ g (c • y)) :
    fderiv ℝ (fun z => g (c • z)) y v = c * fderiv ℝ g (c • y) v := by
  have hsmul : HasFDerivAt (fun z : Space n => c • z) (c • ContinuousLinearMap.id ℝ (Space n)) y :=
    (hasFDerivAt_id y).const_smul c
  have hcomp := hg.hasFDerivAt.comp y hsmul
  have hf := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hcomp.fderiv
  change fderiv ℝ (g ∘ HSMul.hSMul c) y v = c * fderiv ℝ g (c • y) v
  simpa [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul] using hf

/-- Eventual constancy of scaled bump `z ↦ b (((M : ℝ) + 1)⁻¹ • z)` near any point `y`. -/
lemma bump_scaled_eventually_one {n : ℕ} (b : ContDiffBump (0 : Space n)) (hb1 : b.rIn = 1)
    (y : Space n) :
    ∀ᶠ M : ℕ in atTop,
      b (((M : ℝ) + 1)⁻¹ • y) = 1 ∧ ∀ i : Fin n,
        fderiv ℝ (fun z => b (((M : ℝ) + 1)⁻¹ • z)) y (stdBasis n i) = 0 ∧
        fderiv ℝ (fun z => fderiv ℝ (fun w => b (((M : ℝ) + 1)⁻¹ • w)) z (stdBasis n i))
          y (stdBasis n i) = 0 := by
  filter_upwards [eventually_gt_atTop (Nat.ceil ‖y‖)] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hnorm : ‖((M : ℝ) + 1)⁻¹ • y‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hMpos),
      inv_mul_lt_iff₀ hMpos, mul_one]
    have hceil : ‖y‖ ≤ (Nat.ceil ‖y‖ : ℝ) := Nat.le_ceil ‖y‖
    have hM' : (Nat.ceil ‖y‖ : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hM
    linarith
  have heq_ev : (fun z => b (((M : ℝ) + 1)⁻¹ • z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    have hopen : IsOpen {z : Space n | ‖((M : ℝ) + 1)⁻¹ • z‖ < 1} :=
      isOpen_lt ((continuous_id.const_smul (((M : ℝ) + 1)⁻¹)).norm) continuous_const
    filter_upwards [hopen.mem_nhds hnorm] with z hz
    have hmem : ((M : ℝ) + 1)⁻¹ • z ∈ Metric.closedBall (0 : Space n) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, hb1]
      exact hz.le
    exact b.one_of_mem_closedBall hmem
  refine ⟨heq_ev.self_of_nhds, fun i => ?_⟩
  have hfd_ev : (fun z => fderiv ℝ (fun w => b (((M : ℝ) + 1)⁻¹ • w)) z (stdBasis n i)) =ᶠ[𝓝 y]
      fun _ => (0 : ℝ) := by
    filter_upwards [heq_ev.fderiv (𝕜 := ℝ)] with z hz
    rw [hz, fderiv_const_apply]
    rfl
  exact ⟨hfd_ev.self_of_nhds, by rw [hfd_ev.fderiv_eq, fderiv_const_apply]; rfl⟩

/-- Sequence of smooth compactly supported radial cutoffs `χ : ℕ → Space n → ℝ` with uniform bounds
on `χ`, `∂_i χ`, `∂_i^2 χ`, and eventually equal to `1` (with vanishing derivatives) at each `y`. -/
lemma exists_smooth_cutoff_seq (n : ℕ) :
    ∃ (χ : ℕ → Space n → ℝ) (C1 C2 : ℝ),
      0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ M, OMA.S_mo_397058.IsTest (χ M)) ∧
      (∀ M y, 0 ≤ χ M y ∧ χ M y ≤ 1) ∧
      (∀ M i y, |fderiv ℝ (χ M) y (stdBasis n i)| ≤ C1) ∧
      (∀ M i y, |fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i)| ≤ C2) ∧
      (∀ y, ∀ᶠ M in atTop, χ M y = 1 ∧ ∀ i : Fin n,
        fderiv ℝ (χ M) y (stdBasis n i) = 0 ∧
        fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i) = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, zero_lt_one, by norm_num⟩
  have hb_cd : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (b : Space n → ℝ) := b.contDiff
  have hb_cs : HasCompactSupport (b : Space n → ℝ) := b.hasCompactSupport
  have ⟨C1, hC1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ i : Fin n, ∀ z : Space n,
      |fderiv ℝ (b : Space n → ℝ) z (stdBasis n i)| ≤ C1 := by
    have hbd : ∀ i : Fin n, ∃ c : ℝ, ∀ z : Space n,
        ‖fderiv ℝ (b : Space n → ℝ) z (stdBasis n i)‖ ≤ c := fun i =>
      (isTest_fderiv_apply ⟨hb_cd, hb_cs⟩ (stdBasis n i)).2.exists_bound_of_continuous
        (isTest_fderiv_apply ⟨hb_cd, hb_cs⟩ (stdBasis n i)).1.continuous
    choose c hc using hbd
    refine ⟨∑ i : Fin n, max (c i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i z => ?_⟩
    calc |fderiv ℝ (b : Space n → ℝ) z (stdBasis n i)|
        = ‖fderiv ℝ (b : Space n → ℝ) z (stdBasis n i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ c i := hc i z
      _ ≤ max (c i) 0 := le_max_left _ _
      _ ≤ ∑ j : Fin n, max (c j) 0 :=
          Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  have ⟨C2, hC2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧ ∀ i : Fin n, ∀ z : Space n,
      |fderiv ℝ (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i)) z (stdBasis n i)| ≤ C2 := by
    have hbd : ∀ i : Fin n, ∃ c : ℝ, ∀ z : Space n,
        ‖fderiv ℝ (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i)) z (stdBasis n i)‖ ≤ c :=
      fun i =>
        let ht2 := isTest_fderiv_apply (isTest_fderiv_apply ⟨hb_cd, hb_cs⟩ (stdBasis n i)) (stdBasis n i)
        ht2.2.exists_bound_of_continuous ht2.1.continuous
    choose c hc using hbd
    refine ⟨∑ i : Fin n, max (c i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i z => ?_⟩
    calc |fderiv ℝ (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i)) z (stdBasis n i)|
        = ‖fderiv ℝ (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i)) z (stdBasis n i)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ c i := hc i z
      _ ≤ max (c i) 0 := le_max_left _ _
      _ ≤ ∑ j : Fin n, max (c j) 0 :=
          Finset.single_le_sum (fun j _ => le_max_right _ _) (Finset.mem_univ i)
  let χ : ℕ → Space n → ℝ := fun M y => b ((((M : ℝ) + 1)⁻¹) • y)
  have hMpos : ∀ M : ℕ, (0 : ℝ) < (M : ℝ) + 1 := fun M => by positivity
  have hinv_le : ∀ M : ℕ, ((M : ℝ) + 1)⁻¹ ≤ 1 := fun M =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hχ_d1_eq : ∀ M i y, fderiv ℝ (χ M) y (stdBasis n i) =
      ((M : ℝ) + 1)⁻¹ * fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • y) (stdBasis n i) := by
    intro M i y
    exact fderiv_comp_const_smul ((hb_cd.differentiable (by simp)) _)
  refine ⟨χ, C1, C2, hC1.1, hC2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    have hsc : (((M : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (hMpos M).ne'
    exact ⟨hb_cd.comp (contDiff_id.const_smul (((M : ℝ) + 1)⁻¹)),
      hb_cs.comp_homeomorph (Homeomorph.smulOfNeZero (((M : ℝ) + 1)⁻¹) hsc)⟩
  · exact fun M y => ⟨b.nonneg, b.le_one⟩
  · intro M i y
    rw [hχ_d1_eq M i y, abs_mul, abs_of_pos (inv_pos.mpr (hMpos M))]
    calc ((M : ℝ) + 1)⁻¹ * |fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • y) (stdBasis n i)|
        ≤ 1 * C1 := mul_le_mul (hinv_le M) (hC1.2 i _) (abs_nonneg _) zero_le_one
      _ = C1 := one_mul C1
  · intro M i y
    have hfun : (fun z => fderiv ℝ (χ M) z (stdBasis n i)) =
        fun z => ((M : ℝ) + 1)⁻¹ *
          fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • z) (stdBasis n i) := by
      ext z; exact hχ_d1_eq M i z
    rw [hfun]
    have hcd1 : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i)) :=
      (isTest_fderiv_apply ⟨hb_cd, hb_cs⟩ (stdBasis n i)).1
    have hfd_cm : fderiv ℝ (fun z => ((M : ℝ) + 1)⁻¹ *
          fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • z) (stdBasis n i)) y (stdBasis n i) =
        ((M : ℝ) + 1)⁻¹ * fderiv ℝ (fun z => fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • z)
          (stdBasis n i)) y (stdBasis n i) := by
      have hd : DifferentiableAt ℝ
          (fun z => fderiv ℝ (b : Space n → ℝ) (((M : ℝ) + 1)⁻¹ • z) (stdBasis n i)) y :=
        ((hcd1.comp (contDiff_id.const_smul (((M : ℝ) + 1)⁻¹))).differentiable (by simp)) y
      rw [fderiv_mul_apply (differentiableAt_const _) hd]
      simp [fderiv_const_apply]
    rw [hfd_cm, fderiv_comp_const_smul ((hcd1.differentiable (by simp)) _),
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hMpos M))]
    calc ((M : ℝ) + 1)⁻¹ * (((M : ℝ) + 1)⁻¹ *
          |fderiv ℝ (fun w => fderiv ℝ (b : Space n → ℝ) w (stdBasis n i))
            (((M : ℝ) + 1)⁻¹ • y) (stdBasis n i)|)
        ≤ 1 * (1 * C2) :=
          mul_le_mul (hinv_le M)
            (mul_le_mul (hinv_le M) (hC2.2 i _) (abs_nonneg _) zero_le_one)
            (mul_nonneg (inv_nonneg.mpr (hMpos M).le) (abs_nonneg _)) zero_le_one
      _ = C2 := by ring
  · exact fun y => bump_scaled_eventually_one b rfl y

/-- Product rule for second partial derivative of `χ * heatK n t (x - ·)` in direction `e_i`. -/
lemma fderiv2_cutoff_mul_heatK {n : ℕ} {χ : Space n → ℝ} (hχ : OMA.S_mo_397058.IsTest χ)
    (i : Fin n) {t : ℝ} (ht : 0 < t) (x y : Space n) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => χ w * heatK n t (x - w)) z (stdBasis n i)) y (stdBasis n i) =
      fderiv ℝ (fun z => fderiv ℝ χ z (stdBasis n i)) y (stdBasis n i) * heatK n t (x - y) +
      2 * fderiv ℝ χ y (stdBasis n i) * (-heatKD1 n i t (x - y)) +
      χ y * heatKD2 n i t (x - y) := by
  have h1 : (fun z => fderiv ℝ (fun w => χ w * heatK n t (x - w)) z (stdBasis n i)) =
      fun z => fderiv ℝ χ z (stdBasis n i) * heatK n t (x - z) + χ z * (-heatKD1 n i t (x - z)) := by
    ext z
    rw [fderiv_mul_apply ((hχ.1.differentiable (by simp)) z)
      (((contDiff_heatK_sub t x).differentiable (by simp)) z)]
    rw [fderiv_heatK_sub_basis i ht x z]
  rw [h1]
  have hd_χ1 : DifferentiableAt ℝ (fun z => fderiv ℝ χ z (stdBasis n i)) y :=
    ((isTest_fderiv_apply hχ (stdBasis n i)).1.differentiable (by simp)) y
  have hd_ψ : DifferentiableAt ℝ (fun z => heatK n t (x - z)) y :=
    ((contDiff_heatK_sub t x).differentiable (by simp)) y
  have hd_χ : DifferentiableAt ℝ χ y := ((hχ.1.differentiable (by simp)) y)
  have hd_ψ1 : DifferentiableAt ℝ (fun z => -heatKD1 n i t (x - z)) y :=
    ((contDiff_neg_heatKD1_sub i t x).differentiable (by simp)) y
  have hadd_app : fderiv ℝ (fun z => fderiv ℝ χ z (stdBasis n i) * heatK n t (x - z) +
      χ z * (-heatKD1 n i t (x - z))) y (stdBasis n i) =
      fderiv ℝ (fun z => fderiv ℝ χ z (stdBasis n i) * heatK n t (x - z)) y (stdBasis n i) +
      fderiv ℝ (fun z => χ z * (-heatKD1 n i t (x - z))) y (stdBasis n i) := by
    have h := congrArg (fun L : Space n →L[ℝ] ℝ => L (stdBasis n i))
      ((hd_χ1.mul hd_ψ).hasFDerivAt.add (hd_χ.mul hd_ψ1).hasFDerivAt).fderiv
    exact h
  rw [hadd_app, fderiv_mul_apply hd_χ1 hd_ψ, fderiv_mul_apply hd_χ hd_ψ1,
    fderiv_heatK_sub_basis i ht x y, fderiv_neg_heatKD1_sub_basis i ht x y]
  ring

/-- Key PDE identity tested against the Gaussian `y ↦ heatK n t (x - y)` via smooth cutoffs. -/
lemma integral_u_heatKDt {n : ℕ} {u f : Space n → ℝ} {du : Space n → Space n}
    {p pf : ℝ} (hp : 1 < p) (hpf : 1 < pf)
    (hup : MemLp u (ENNReal.ofReal p) volume) (hdu_lp : MemLp du 2 volume)
    (hfp : MemLp f (ENNReal.ofReal pf) volume)
    (hgrad : OMA.S_mo_397058.HasWeakGradient u du)
    (hpde : ∀ φ : Space n → ℝ, OMA.S_mo_397058.IsTest φ →
      (∫ y, inner ℝ (du y) (gradient φ y)) = ∫ y, f y * φ y)
    {t : ℝ} (ht : 0 < t) (x : Space n) :
    (∫ y : Space n, u y * heatKDt n t (x - y)) = -(∫ y : Space n, f y * heatK n t (x - y)) := by
  rcases exists_smooth_cutoff_seq n with ⟨χ, C1, C2, hC1, hC2, hχ_test, hχ_01, hχ_d1, hχ_d2, hχ_ev⟩
  let φ : ℕ → Space n → ℝ := fun M y => χ M y * heatK n t (x - y)
  have hφ_test : ∀ M : ℕ, OMA.S_mo_397058.IsTest (φ M) := fun M =>
    ⟨(hχ_test M).1.mul (contDiff_heatK_sub t x), (hχ_test M).2.mul_right⟩
  let Lseq : ℕ → Space n → ℝ := fun M y =>
    u y * ∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)
  let Rseq : ℕ → Space n → ℝ := fun M y => -(f y * φ M y)
  have hLR : ∀ M : ℕ, (∫ y, Lseq M y) = ∫ y, Rseq M y := by
    intro M
    dsimp [Lseq, Rseq]
    rw [integral_neg]
    exact integral_u_laplacian_test hdu_lp ⟨p, hp, hup⟩ hgrad hpde (hφ_test M)
  have hK2t_u : Integrable (fun y : Space n => |u y| * heatK n (2 * t) (x - y)) := by
    have h1 := integrable_heatK_mul hp hup.abs (by linarith : (0 : ℝ) < 2 * t) x
    simpa [mul_comm] using h1
  let C_L : ℝ := (n : ℝ) * (C2 * (√2) ^ n + 2 * C1 * ((√2) ^ n * (1 + 8 * t) / (2 * t)) +
      5 * (√2) ^ n / (2 * t))
  have hL_dom : ∀ M : ℕ, ∀ᵐ y : Space n, ‖Lseq M y‖ ≤ C_L * (|u y| * heatK n (2 * t) (x - y)) := by
    intro M
    refine .of_forall fun y => ?_
    dsimp [Lseq]
    rw [abs_mul]
    have hψ_le : heatK n t (x - y) ≤ (√2) ^ n * heatK n (2 * t) (x - y) := by
      have h := heatK_le_heatK_of_le (n := n) ht le_rfl (by linarith : t ≤ 2 * t) (x - y)
      have hdiv : 2 * t / t = 2 := by field_simp [ht.ne']
      rw [hdiv, ← sqrt_eq_rpow] at h
      exact h
    have hterm : ∀ i : Fin n,
        |fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)| ≤
          (C2 * (√2) ^ n + 2 * C1 * ((√2) ^ n * (1 + 8 * t) / (2 * t)) +
            5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) (x - y) := by
      intro i
      rw [fderiv2_cutoff_mul_heatK (hχ_test M) i ht x y]
      have ha1 : |fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i) *
            heatK n t (x - y)| ≤ C2 * (√2) ^ n * heatK n (2 * t) (x - y) := by
        rw [abs_mul, abs_of_pos (heatK_pos ht (x - y))]
        calc |fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i)| *
              heatK n t (x - y)
            ≤ C2 * ((√2) ^ n * heatK n (2 * t) (x - y)) :=
              mul_le_mul (hχ_d2 M i y) hψ_le (heatK_nonneg ht _) hC2
          _ = C2 * (√2) ^ n * heatK n (2 * t) (x - y) := by ring
      have ha2 : |2 * fderiv ℝ (χ M) y (stdBasis n i) * (-heatKD1 n i t (x - y))| ≤
          2 * C1 * ((√2) ^ n * (1 + 8 * t) / (2 * t)) * heatK n (2 * t) (x - y) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |fderiv ℝ (χ M) y (stdBasis n i)| * |heatKD1 n i t (x - y)|
            ≤ (2 * C1) * (((√2) ^ n * (1 + 8 * t) / (2 * t)) * heatK n (2 * t) (x - y)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hχ_d1 M i y) (by norm_num))
                (abs_heatKD1_le i ht (x - y)) (abs_nonneg _) (by positivity)
          _ = 2 * C1 * ((√2) ^ n * (1 + 8 * t) / (2 * t)) * heatK n (2 * t) (x - y) := by ring
      have ha3 : |χ M y * heatKD2 n i t (x - y)| ≤
          (5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) (x - y) := by
        rw [abs_mul, abs_of_nonneg (hχ_01 M y).1]
        calc χ M y * |heatKD2 n i t (x - y)|
            ≤ 1 * ((5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) (x - y)) :=
              mul_le_mul (hχ_01 M y).2 (abs_heatKD2_le i ht (x - y)) (abs_nonneg _) zero_le_one
          _ = (5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) (x - y) := one_mul _
      have htri1 := abs_add_le
        (fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i) * heatK n t (x - y) +
          2 * fderiv ℝ (χ M) y (stdBasis n i) * (-heatKD1 n i t (x - y)))
        (χ M y * heatKD2 n i t (x - y))
      have htri2 := abs_add_le
        (fderiv ℝ (fun z => fderiv ℝ (χ M) z (stdBasis n i)) y (stdBasis n i) * heatK n t (x - y))
        (2 * fderiv ℝ (χ M) y (stdBasis n i) * (-heatKD1 n i t (x - y)))
      linarith
    have hsum_le : |∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)| ≤
        C_L * heatK n (2 * t) (x - y) := by
      calc |∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)|
          ≤ ∑ i : Fin n, |fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (C2 * (√2) ^ n + 2 * C1 * ((√2) ^ n * (1 + 8 * t) / (2 * t)) +
              5 * (√2) ^ n / (2 * t)) * heatK n (2 * t) (x - y) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = C_L * heatK n (2 * t) (x - y) := by simp [C_L, mul_assoc]
    calc |u y| * |∑ i : Fin n, fderiv ℝ (fun z => fderiv ℝ (φ M) z (stdBasis n i)) y (stdBasis n i)|
        ≤ |u y| * (C_L * heatK n (2 * t) (x - y)) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = C_L * (|u y| * heatK n (2 * t) (x - y)) := by ring
  have hL_tendsto : Tendsto (fun M => ∫ y, Lseq M y) atTop
      (𝓝 (∫ y, u y * heatKDt n t (x - y))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => C_L * (|u y| * heatK n (2 * t) (x - y)))
      (fun M => ?_) (hK2t_u.const_mul C_L) hL_dom (.of_forall fun y => ?_)
    · refine hup.aestronglyMeasurable.mul ?_
      refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun i _ => ?_)
      exact (isTest_fderiv_apply (isTest_fderiv_apply (hφ_test M) (stdBasis n i))
        (stdBasis n i)).1.continuous
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_ev y] with M ⟨hχ1, hχd⟩
      dsimp [Lseq]
      congr 1
      unfold heatKDt
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv2_cutoff_mul_heatK (hχ_test M) i ht x y, (hχd i).1, (hχd i).2, hχ1]
      unfold heatKD2
      ring
  have hKt_f : Integrable (fun y : Space n => |f y| * heatK n t (x - y)) := by
    have h1 := integrable_heatK_mul hpf hfp.abs ht x
    simpa [mul_comm] using h1
  have hR_tendsto : Tendsto (fun M => ∫ y, Rseq M y) atTop
      (𝓝 (∫ y, -(f y * heatK n t (x - y)))) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |f y| * heatK n t (x - y))
      (fun M => (hfp.aestronglyMeasurable.mul (hφ_test M).1.continuous.aestronglyMeasurable).neg)
      hKt_f (fun M => .of_forall fun y => ?_) (.of_forall fun y => ?_)
    · dsimp [Rseq, φ]
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (hχ_01 M y).1,
        abs_of_pos (heatK_pos ht (x - y))]
      calc |f y| * (χ M y * heatK n t (x - y))
          ≤ |f y| * (1 * heatK n t (x - y)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hχ_01 M y).2 (heatK_nonneg ht _)) (abs_nonneg _)
        _ = |f y| * heatK n t (x - y) := by rw [one_mul]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hχ_ev y] with M ⟨hχ1, _⟩
      dsimp [Rseq, φ]
      rw [hχ1, one_mul]
  have heq : (∫ y, u y * heatKDt n t (x - y)) = ∫ y, -(f y * heatK n t (x - y)) := by
    have hL' : Tendsto (fun M => ∫ y, Rseq M y) atTop (𝓝 (∫ y, u y * heatKDt n t (x - y))) := by
      simpa only [← hLR] using hL_tendsto
    exact tendsto_nhds_unique hL' hR_tendsto
  rw [heq, integral_neg]

/-- Differentiating `t ↦ hConv n t u x` gives `-(hConv n t f x)`. -/
lemma hasDerivAt_hConv_u {n : ℕ} {u f : Space n → ℝ} {du : Space n → Space n}
    {p pf : ℝ} (hp : 1 < p) (hpf : 1 < pf)
    (hup : MemLp u (ENNReal.ofReal p) volume) (hdu_lp : MemLp du 2 volume)
    (hfp : MemLp f (ENNReal.ofReal pf) volume)
    (hgrad : OMA.S_mo_397058.HasWeakGradient u du)
    (hpde : ∀ φ : Space n → ℝ, OMA.S_mo_397058.IsTest φ →
      (∫ y, inner ℝ (du y) (gradient φ y)) = ∫ y, f y * φ y)
    {t : ℝ} (ht : 0 < t) (x : Space n) :
    HasDerivAt (fun τ => hConv n τ u x) (-(hConv n t f x)) t := by
  have hint_K_u : ∀ τ : ℝ, 0 < τ → Integrable (fun y : Space n => heatK n τ (x - y) * u y) :=
    fun τ hτ => integrable_heatK_mul hp hup hτ x
  have hbound_int : Integrable (fun y : Space n =>
      (((n : ℝ) * (5 * (√2) ^ n / t)) * ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n) *
        (heatK n (4 * t) (x - y) * |u y|)) :=
    (integrable_heatK_mul hp hup.abs (by linarith) x).const_mul _
  have hs_mem : Set.Ioo (t / 2) (2 * t) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem
    (F := fun τ y => heatK n τ (x - y) * u y)
    (F' := fun τ y => heatKDt n τ (x - y) * u y)
    (bound := fun y => (((n : ℝ) * (5 * (√2) ^ n / t)) * ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n) *
      (heatK n (4 * t) (x - y) * |u y|))
    (Eventually.of_forall fun τ =>
      ((continuous_heatK τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hup.aestronglyMeasurable)
    (hint_K_u t ht)
    (by
      have hcd : Continuous (fun y : Space n => heatKDt n t (x - y)) := by
        unfold heatKDt
        refine continuous_finsetSum _ fun i _ => ?_
        have hcoord : Continuous (fun y : Space n => (x - y) i) :=
          (EuclideanSpace.proj i).continuous.comp (continuous_const.sub continuous_id)
        have h1 : Continuous (fun y : Space n => k1Dt t ((x - y) i)) := by
          unfold k1Dt
          exact (((hcoord.pow 2).div_const _).sub continuous_const).mul ((continuous_k1 t).comp hcoord)
        have h2 : Continuous (fun y : Space n => ∏ j ∈ Finset.univ.erase i, k1 t ((x - y) j)) :=
          continuous_finsetProd _ fun j _ =>
            (continuous_k1 t).comp ((EuclideanSpace.proj j).continuous.comp
              (continuous_const.sub continuous_id))
        exact h1.mul h2
      exact hcd.aestronglyMeasurable.mul hup.aestronglyMeasurable)
    (.of_forall fun y τ hτ => by
      have hτ0 : 0 < τ := lt_trans (by linarith) hτ.1
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_heatKDt_le (n := n) hτ0 (x - y)
      have h2 := heatK_le_heatK_of_le (n := n) (t₁ := t) (t := 2 * τ) (t₂ := 4 * t)
        ht (by linarith [hτ.1]) (by linarith [hτ.2]) (x - y)
      have hdiv : 4 * t / t = 4 := by field_simp [ht.ne']
      rw [hdiv] at h2
      have hcoef : (n : ℝ) * (5 * (√2) ^ n / (2 * τ)) ≤ (n : ℝ) * (5 * (√2) ^ n / t) := by
        gcongr; linarith [hτ.1]
      have hK_nn : 0 ≤ heatK n (2 * τ) (x - y) := heatK_nonneg (by linarith) (x - y)
      calc |heatKDt n τ (x - y)| * |u y|
          ≤ (((n : ℝ) * (5 * (√2) ^ n / (2 * τ))) * heatK n (2 * τ) (x - y)) * |u y| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (((n : ℝ) * (5 * (√2) ^ n / t)) *
              (((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n * heatK n (4 * t) (x - y))) * |u y| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hcoef h2 hK_nn (by positivity)) (abs_nonneg _)
        _ = (((n : ℝ) * (5 * (√2) ^ n / t)) * ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n) *
              (heatK n (4 * t) (x - y) * |u y|) := by ring)
    hbound_int
    (.of_forall fun y τ hτ =>
      (hasDerivAt_heatK_t (lt_trans (by linarith) hτ.1) (x - y)).mul_const (u y))
  have heq : (∫ y, heatKDt n t (x - y) * u y) = -(hConv n t f x) := by
    have hcomm1 : (fun y => heatKDt n t (x - y) * u y) = fun y => u y * heatKDt n t (x - y) := by
      ext y; ring
    have hcomm2 : (fun y => f y * heatK n t (x - y)) = fun y => heatK n t (x - y) * f y := by
      ext y; ring
    rw [hcomm1, integral_u_heatKDt hp hpf hup hdu_lp hfp hgrad hpde ht x, hcomm2]
    rfl
  rw [← heq]
  exact hderiv.2

/-- Continuity of `t ↦ hConv n t f x` on `Set.Ioi 0`. -/
lemma continuousOn_hConv {n : ℕ} {f : Space n → ℝ} {pf : ℝ} (hpf : 1 < pf)
    (hfp : MemLp f (ENNReal.ofReal pf) volume) (x : Space n) :
    ContinuousOn (fun t => hConv n t f x) (Set.Ioi 0) := by
  intro t₀ ht₀
  rw [Set.mem_Ioi] at ht₀
  have hbound : Integrable (fun y : Space n =>
      (((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n) * (heatK n (2 * t₀) (x - y) * |f y|)) :=
    (integrable_heatK_mul hpf hfp.abs (by linarith) x).const_mul _
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun y =>
      (((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n) * (heatK n (2 * t₀) (x - y) * |f y|))
    (Eventually.of_forall fun τ =>
      ((continuous_heatK τ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hfp.aestronglyMeasurable)
    ?_ hbound (.of_forall fun y => ?_)
  · filter_upwards [Ioo_mem_nhds (by linarith : t₀ / 2 < t₀) (by linarith : t₀ < 2 * t₀)] with τ hτ
    refine .of_forall fun y => ?_
    have hτ0 : 0 < τ := lt_trans (by linarith) hτ.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos hτ0 (x - y))]
    have hle := heatK_le_heatK_of_le (n := n) (t₁ := t₀ / 2) (t := τ) (t₂ := 2 * t₀)
      (by linarith) hτ.1.le hτ.2.le (x - y)
    have hdiv : 2 * t₀ / (t₀ / 2) = 4 := by field_simp [ht₀.ne']; ring
    rw [hdiv] at hle
    calc heatK n τ (x - y) * |f y|
        ≤ (((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n * heatK n (2 * t₀) (x - y)) * |f y| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ n * (heatK n (2 * t₀) (x - y) * |f y|) := by ring
  · have hk : ContinuousAt (fun τ => heatK n τ (x - y)) t₀ :=
      (hasDerivAt_heatK_t ht₀ (x - y)).continuousAt
    exact hk.mul continuousAt_const

/-- Main heat-semigroup `ENNReal` pointwise domination for `0 < ε < 1`:
`‖(K_ε * u)(x)‖ₑ ≤ (∫⁻_{Ioc 0 1} ∫⁻_y K_t(x - y) ‖f y‖ₑ) + (∫⁻_{Ioi 1} ∫⁻_y K_t(x - y) ‖f y‖ₑ)`. -/
lemma enorm_hConv_le {n : ℕ} (hn : 3 ≤ n) {u f : Space n → ℝ} {du : Space n → Space n}
    {p pf : ℝ} (hp : 1 < p) (hpf : 1 < pf)
    (hup : MemLp u (ENNReal.ofReal p) volume) (hdu_lp : MemLp du 2 volume)
    (hfp : MemLp f (ENNReal.ofReal pf) volume)
    (hgrad : OMA.S_mo_397058.HasWeakGradient u du)
    (hpde : ∀ φ : Space n → ℝ, OMA.S_mo_397058.IsTest φ →
      (∫ y, inner ℝ (du y) (gradient φ y)) = ∫ y, f y * φ y)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (x : Space n) :
    ‖hConv n ε u x‖ₑ ≤
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) +
      (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) := by
  let M : ℝ≥0∞ :=
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) +
    (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ)
  -- For every `R > 1`, FTC on `[ε, R]` gives `hConv n ε u x - hConv n R u x = ∫ t in ε..R, hConv n t f x`.
  have hftc : ∀ R : ℝ, 1 < R →
      ‖hConv n ε u x - hConv n R u x‖ₑ ≤ M := by
    intro R hR
    have hεR : ε ≤ R := le_trans hε1.le hR.le
    have hsub : ∫ t in ε..R, (-(hConv n t f x)) = hConv n R u x - hConv n ε u x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hεR] at ht
        exact hasDerivAt_hConv_u hp hpf hup hdu_lp hfp hgrad hpde (lt_of_lt_of_le hε0 ht.1) x
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hεR]
        exact ((continuousOn_hConv hpf hfp x).mono (fun t ht => lt_of_lt_of_le hε0 ht.1)).neg
    have hpos_int : hConv n ε u x - hConv n R u x = ∫ t in Set.Ioc ε R, hConv n t f x := by
      rw [intervalIntegral.integral_neg] at hsub
      rw [← intervalIntegral.integral_of_le hεR]
      linarith
    rw [hpos_int]
    have hsplit : Set.Ioc ε R ⊆ Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      intro t ht
      by_cases ht1 : t ≤ 1
      · exact Or.inl ⟨lt_trans hε0 ht.1, ht1⟩
      · exact Or.inr (lt_of_not_ge ht1)
    have hpoint : ∀ t : ℝ, ‖hConv n t f x‖ₑ ≤ ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ := by
      intro t
      calc ‖∫ y : Space n, heatK n t (x - y) * f y‖ₑ
          ≤ ∫⁻ y : Space n, ‖heatK n t (x - y) * f y‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ := by
            refine lintegral_congr fun y => ?_; simp [enorm_mul]
    calc ‖∫ t in Set.Ioc ε R, hConv n t f x‖ₑ
        ≤ ∫⁻ t in Set.Ioc ε R, ‖hConv n t f x‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t in Set.Ioc ε R, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ :=
          lintegral_mono hpoint
      _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ),
            ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ :=
          lintegral_mono_set hsplit
      _ ≤ M := lintegral_union_le _ _ _
  -- Send `R → ∞`: `hConv n R u x → 0` by Hölder!
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let qp := p / (p - 1)
  have hpqp : p.HolderConjugate qp := Real.holderConjugate_iff.mpr ⟨hp, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [qp]; field_simp [hp0.ne', this]; ring⟩
  have hdecay : Tendsto (fun R : ℝ => hConv n R u x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hu_fin : eLpNorm u (ENNReal.ofReal p) volume ≠ ⊤ := hup.eLpNorm_lt_top.ne
    let U : ℝ := (eLpNorm u (ENNReal.ofReal p) volume).toReal
    have hU0 : 0 ≤ U := ENNReal.toReal_nonneg
    have hexp_pos : 0 < (n : ℝ) / 2 * (1 / p) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have htend0 : Tendsto (fun R : ℝ => (4 * π * R) ^ (-(n : ℝ) / 2 * (1 / p)) * U) atTop (𝓝 0) := by
      have hmul : Tendsto (fun R : ℝ => 4 * π * R) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos (by norm_num) pi_pos)
      have hrp : Tendsto (fun z : ℝ => z ^ (-((n : ℝ) / 2 * (1 / p)))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hexp_pos
      have hcomp := (hrp.comp hmul).mul_const U
      simpa [Function.comp, neg_div, neg_mul] using hcomp
    rcases (Metric.tendsto_atTop.mp htend0) δ hδ with ⟨R₀, hR₀⟩
    refine ⟨max R₀ 1, fun R hR => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hR)
    rw [Real.dist_eq, sub_zero]
    have hle_e : ‖hConv n R u x‖ₑ ≤
        ENNReal.ofReal ((4 * π * R) ^ (-(n : ℝ) / 2 * (1 / p))) *
          eLpNorm u (ENNReal.ofReal p) volume := by
      calc ‖∫ y : Space n, heatK n R (x - y) * u y‖ₑ
          ≤ ∫⁻ y : Space n, ‖heatK n R (x - y) * u y‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y : Space n, ‖heatK n R (x - y)‖ₑ * ‖u y‖ₑ := by
            refine lintegral_congr fun y => ?_; simp [enorm_mul]
        _ ≤ ENNReal.ofReal ((4 * π * R) ^ (-(n : ℝ) / 2 * (1 / p))) *
              eLpNorm u (ENNReal.ofReal p) volume :=
            lintegral_heatK_mul_le hRpos hpqp hup.aestronglyMeasurable x
    have hle_r : |hConv n R u x| ≤ (4 * π * R) ^ (-(n : ℝ) / 2 * (1 / p)) * U := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu_fin) hle_e
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (rpow_pos_of_pos (four_pi_t_pos hRpos) _).le] at h1
      simpa [Real.norm_eq_abs, U] using h1
    have hlt := hR₀ R (le_trans (le_max_left _ _) hR)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hle_r hlt
  have hsub_tend : Tendsto (fun R : ℝ => ‖hConv n ε u x - hConv n R u x‖ₑ) atTop
      (𝓝 ‖hConv n ε u x‖ₑ) := by
    have h1 : Tendsto (fun R : ℝ => hConv n ε u x - hConv n R u x) atTop (𝓝 (hConv n ε u x)) := by
      simpa using tendsto_const_nhds.sub hdecay
    exact (continuous_enorm.tendsto _).comp h1
  exact le_of_tendsto hsub_tend (eventually_atTop.mpr ⟨2, fun R hR => hftc R (by linarith)⟩)

/-- Elementary `(a + b)^p ≤ 2^p * (a^p + b^p)` in `ℝ≥0∞` for `0 < p`. -/
lemma ennreal_add_rpow_le {a b : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    rw [two_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  calc (a + b) ^ p
      ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg 2 (max a b) hp.le
    _ ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact le_add_left le_rfl
        · rw [max_eq_left hba]; exact le_add_right le_rfl

/-- Elementary `(a + b + c)^p ≤ 3^p * (a^p + b^p + c^p)` in `ℝ≥0∞` for `0 < p`. -/
lemma ennreal_add3_rpow_le {a b c : ℝ≥0∞} {p : ℝ} (hp : 0 < p) :
    (a + b + c) ^ p ≤ (3 : ℝ≥0∞) ^ p * (a ^ p + b ^ p + c ^ p) := by
  let m := max (max a b) c
  have h1 : a + b + c ≤ 3 * m := by
    have h3 : (3 : ℝ≥0∞) * m = m + m + m := by
      rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    rw [h3]
    exact add_le_add
      (add_le_add (le_trans (le_max_left a b) (le_max_left _ c))
        (le_trans (le_max_right a b) (le_max_left _ c)))
      (le_max_right _ c)
  calc (a + b + c) ^ p
      ≤ (3 * m) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = (3 : ℝ≥0∞) ^ p * m ^ p := ENNReal.mul_rpow_of_nonneg 3 m hp.le
    _ ≤ (3 : ℝ≥0∞) ^ p * (a ^ p + b ^ p + c ^ p) := by
        gcongr
        rcases le_total (max a b) c with hmc | hcm
        · rw [show m = c from max_eq_right hmc]; exact le_add_left le_rfl
        · rw [show m = max a b from max_eq_left hcm]
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]; exact le_trans (le_add_left le_rfl) (le_add_right le_rfl)
          · rw [max_eq_left hba]; exact le_trans (le_add_right le_rfl) (le_add_right le_rfl)

/-- Exact Gaussian factorization `k1 t s = √2 * exp (-(s^2 / (8 * t))) * k1 (2 * t) s`. -/
lemma k1_eq_exp_mul_two {t : ℝ} (ht : 0 < t) (s : ℝ) :
    k1 t s = √2 * exp (-(s ^ 2 / (8 * t))) * k1 (2 * t) s := by
  have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
  unfold k1
  have hpref : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h4pi.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have hexp : exp (-(s ^ 2 / (4 * t))) =
      exp (-(s ^ 2 / (8 * t))) * exp (-(s ^ 2 / (4 * (2 * t)))) := by
    rw [← exp_add]; congr 1; ring
  rw [hpref, hexp]
  ring

/-- Exact `n`-dimensional Gaussian factorization with `‖y‖^2`. -/
lemma heatK_eq_exp_mul_two {n : ℕ} {t : ℝ} (ht : 0 < t) (y : Space n) :
    heatK n t y = (√2) ^ n * exp (-(‖y‖ ^ 2 / (8 * t))) * heatK n (2 * t) y := by
  unfold heatK
  have hprod : ∏ i : Fin n, k1 t (y i) =
      (∏ _i : Fin n, √2) * (∏ i : Fin n, exp (-((y i) ^ 2 / (8 * t)))) *
        (∏ i : Fin n, k1 (2 * t) (y i)) := by
    simp_rw [k1_eq_exp_mul_two ht, Finset.prod_mul_distrib]
  rw [hprod]
  congr 1
  congr 1
  · simp
  · rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]

/-- Tail integral bound for the heat kernel outside radius `r ≥ 0`. -/
lemma lintegral_heatK_tail_le {n : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) :
    (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ) ≤
      ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) := by
  have hmono : ∀ y ∈ {y : Space n | r ≤ ‖y‖},
      ‖heatK n t y‖ₑ ≤ ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) * ‖heatK n (2 * t) y‖ₑ := by
    intro y hy
    change r ≤ ‖y‖ at hy
    have hle : heatK n t y ≤ (√2) ^ n * exp (-(r ^ 2 / (8 * t))) * heatK n (2 * t) y := by
      rw [heatK_eq_exp_mul_two ht y]
      have hsq : r ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      have hexp : exp (-(‖y‖ ^ 2 / (8 * t))) ≤ exp (-(r ^ 2 / (8 * t))) := by
        apply exp_le_exp.mpr
        apply neg_le_neg
        exact div_le_div_of_nonneg_right hsq (by linarith)
      have h1 : (√2) ^ n * exp (-(‖y‖ ^ 2 / (8 * t))) ≤ (√2) ^ n * exp (-(r ^ 2 / (8 * t))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (heatK_nonneg (by linarith) y)
    rw [Real.enorm_of_nonneg (heatK_nonneg ht y),
      Real.enorm_of_nonneg (heatK_nonneg (by linarith) y),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle
  calc (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ)
      ≤ ∫⁻ y in {y : Space n | r ≤ ‖y‖},
          ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) * ‖heatK n (2 * t) y‖ₑ :=
        setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable) hmono
    _ ≤ ∫⁻ y : Space n,
          ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) * ‖heatK n (2 * t) y‖ₑ :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) *
          ∫⁻ y : Space n, ‖heatK n (2 * t) y‖ₑ :=
        lintegral_const_mul _ ((continuous_heatK (2 * t)).measurable.enorm)
    _ = ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) := by
        rw [lintegral_enorm_heatK (by linarith), mul_one]

/-- Continuity of `x ↦ hConv n t u x` for `t > 0` and `u ∈ L^p` (`1 < p`). -/
lemma continuous_hConv {n : ℕ} {u : Space n → ℝ} {p : ℝ} (hp : 1 < p)
    (hup : MemLp u (ENNReal.ofReal p) volume) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : Space n => hConv n t u x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let C : ℝ := (√2 * exp (1 / (4 * t))) ^ n
  have hbound : Integrable (fun y : Space n => C * (heatK n (2 * t) (x₀ - y) * |u y|)) volume :=
    (integrable_heatK_mul hp hup.abs (by linarith) x₀).const_mul C
  refine continuousAt_of_dominated (bound := fun y => C * (heatK n (2 * t) (x₀ - y) * |u y|))
    (Eventually.of_forall fun x =>
      ((continuous_heatK t).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hup.aestronglyMeasurable)
    ?_ hbound (.of_forall fun y => ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine .of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatK_pos ht (x - y))]
    have hK_le : heatK n t (x - y) ≤ C * heatK n (2 * t) (x₀ - y) := by
      unfold heatK
      have hcoord : ∀ i : Fin n,
          k1 t ((x - y) i) ≤ (√2 * exp (1 / (4 * t))) * k1 (2 * t) ((x₀ - y) i) := by
        intro i
        have hdiff : |(x₀ - x) i| ≤ 1 := by
          have h1 : |(x₀ - x) i| ≤ ‖x₀ - x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₀ - x) i
          have h2 : ‖x₀ - x‖ < 1 := by
            rw [← dist_eq_norm, dist_comm]; exact Metric.mem_ball.mp hx
          linarith
        have hsq : ((x₀ - y) i) ^ 2 ≤ 2 * ((x - y) i) ^ 2 + 2 := by
          have hsum : (x₀ - y) i = (x - y) i + (x₀ - x) i := by
            change x₀ i - y i = (x i - y i) + (x₀ i - x i); ring
          have h1 : ((x₀ - x) i) ^ 2 ≤ 1 := by nlinarith [sq_abs ((x₀ - x) i), abs_nonneg ((x₀ - x) i)]
          have h2 : 0 ≤ ((x - y) i - (x₀ - x) i) ^ 2 := sq_nonneg _
          rw [hsum]
          nlinarith
        have h4pi : 0 < 4 * π * t := four_pi_t_pos ht
        unfold k1
        have hpref : (4 * π * t) ^ (-(1 / 2 : ℝ)) = √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) := by
          have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
          rw [hmul, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h4pi.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (sqrt_ne_zero'.mpr (by norm_num)), one_mul]
        have hexp : exp (-(((x - y) i) ^ 2 / (4 * t))) ≤
            exp (1 / (4 * t)) * exp (-(((x₀ - y) i) ^ 2 / (4 * (2 * t)))) := by
          rw [← exp_add]
          apply exp_le_exp.mpr
          have hdiv : ((x₀ - y) i) ^ 2 / (8 * t) ≤ ((x - y) i) ^ 2 / (4 * t) + 1 / (4 * t) := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * t)]
            have hrhs : (((x - y) i) ^ 2 / (4 * t) + 1 / (4 * t)) * (8 * t) =
                2 * ((x - y) i) ^ 2 + 2 := by field_simp [ht.ne']; ring
            linarith
          have hring : -( ((x₀ - y) i) ^ 2 / (4 * (2 * t)) ) = -(((x₀ - y) i) ^ 2 / (8 * t)) := by ring
          linarith
        rw [hpref]
        calc √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(((x - y) i) ^ 2 / (4 * t)))
            ≤ √2 * (4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) *
                (exp (1 / (4 * t)) * exp (-(((x₀ - y) i) ^ 2 / (4 * (2 * t))))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = √2 * exp (1 / (4 * t)) *
                ((4 * π * (2 * t)) ^ (-(1 / 2 : ℝ)) * exp (-(((x₀ - y) i) ^ 2 / (4 * (2 * t))))) := by
              ring
      calc ∏ i : Fin n, k1 t ((x - y) i)
          ≤ ∏ i : Fin n, ((√2 * exp (1 / (4 * t))) * k1 (2 * t) ((x₀ - y) i)) :=
            Finset.prod_le_prod (fun i _ => k1_nonneg ht _) (fun i _ => hcoord i)
        _ = C * ∏ i : Fin n, k1 (2 * t) ((x₀ - y) i) := by
            rw [Finset.prod_mul_distrib]; simp [C]
    calc heatK n t (x - y) * |u y|
        ≤ (C * heatK n (2 * t) (x₀ - y)) * |u y| := mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
      _ = C * (heatK n (2 * t) (x₀ - y) * |u y|) := by ring
  · exact ((continuous_heatK t).comp (continuous_id.sub continuous_const)).continuousAt.mul
      continuousAt_const

/-- `L^p` approximate identity for continuous compactly supported functions `g`. -/
lemma tendsto_lintegral_hConv_sub_of_compact {n : ℕ} {g : Space n → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun t : ℝ => ∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]; field_simp [hp0.ne', this]; ring⟩
  have hg_lp : MemLp g (ENNReal.ofReal p) volume := hg_cont.memLp_of_hasCompactSupport hg_cs
  -- Uniform bound `Φ y := ∫⁻ x, ‖g (x - y) - g x‖ₑ ^ p ≤ B < ⊤`.
  let Φ : Space n → ℝ≥0∞ := fun y => ∫⁻ x : Space n, ‖g (x - y) - g x‖ₑ ^ p
  have hg_int_lt_top : (∫⁻ x : Space n, ‖g x‖ₑ ^ p) < ⊤ := by
    have h := hg_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at h
    simp only [ENNReal.toReal_ofReal hp0.le] at h
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp0.le h.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    exact hpow
  let B : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p * (2 * ∫⁻ x : Space n, ‖g x‖ₑ ^ p)
  have hB_lt_top : B < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp))
      (ENNReal.mul_lt_top (by simp) hg_int_lt_top)
  have hΦ_le_B : ∀ y : Space n, Φ y ≤ B := by
    intro y
    have hpt : ∀ x : Space n, ‖g (x - y) - g x‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖g (x - y)‖ₑ ^ p + ‖g x‖ₑ ^ p) := by
      intro x
      calc ‖g (x - y) - g x‖ₑ ^ p
          ≤ (‖g (x - y)‖ₑ + ‖g x‖ₑ) ^ p :=
            ENNReal.rpow_le_rpow enorm_sub_le hp0.le
        _ ≤ (2 : ℝ≥0∞) ^ p * (‖g (x - y)‖ₑ ^ p + ‖g x‖ₑ ^ p) := ennreal_add_rpow_le hp0
    calc Φ y
        ≤ ∫⁻ x : Space n, (2 : ℝ≥0∞) ^ p * (‖g (x - y)‖ₑ ^ p + ‖g x‖ₑ ^ p) := lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ p * ((∫⁻ x : Space n, ‖g (x - y)‖ₑ ^ p) + ∫⁻ x : Space n, ‖g x‖ₑ ^ p) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp)).ne,
            lintegral_add_left (f := fun x : Space n => ‖g (x - y)‖ₑ ^ p)
              (((hg_cont.comp (continuous_id.sub continuous_const)).measurable.enorm).pow_const p)]
      _ = B := by
          rw [lintegral_sub_right_eq_self (fun z => ‖g z‖ₑ ^ p) y, ← two_mul]
  -- Support radius `R > 0`: `‖z‖ > R → g z = 0`.
  rcases hg_cs.isBounded.subset_closedBall (0 : Space n) with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1
  have hR_zero : ∀ z : Space n, R < ‖z‖ → g z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hcb := hR₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hcb
    linarith [le_max_left R₀ 1]
  have hvol_lt_top : volume (Metric.closedBall (0 : Space n) (R + 1)) < ⊤ :=
    (isCompact_closedBall (0 : Space n) (R + 1)).measure_lt_top
  -- Key Tonelli inequality for every `t > 0`:
  have htonelli : ∀ t : ℝ, 0 < t →
      (∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p) ≤ ∫⁻ y : Space n, ‖heatK n t y‖ₑ * Φ y := by
    intro t ht
    have hdiff_eq : ∀ x : Space n, hConv n t g x - g x = ∫ y : Space n, heatK n t y * (g (x - y) - g x) := by
      intro x
      have hconv_eq : hConv n t g x = ∫ y : Space n, heatK n t y * g (x - y) := by
        unfold hConv
        have h := integral_sub_left_eq_self (fun y => heatK n t y * g (x - y)) volume x
        simpa [sub_sub_cancel] using h
      have hgx_eq : g x = ∫ y : Space n, heatK n t y * g x := by
        rw [integral_mul_const, integral_heatK ht, one_mul]
      have hint1 : Integrable (fun y : Space n => heatK n t y * g (x - y)) volume := by
        have h1 := (integrable_heatK_mul hp hg_lp ht x).comp_sub_left x
        simpa [Function.comp, sub_sub_cancel] using h1
      have hint2 : Integrable (fun y : Space n => heatK n t y * g x) volume :=
        (integrable_heatK_rpow ht (q := 1) zero_lt_one).congr (.of_forall fun y => by simp [rpow_one])
          |>.mul_const (g x)
      conv_lhs => rw [hconv_eq, hgx_eq]
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (.of_forall fun y => ?_); ring
    have hpt_x : ∀ x : Space n,
        ‖hConv n t g x - g x‖ₑ ^ p ≤ ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p := by
      intro x
      have h1 : ‖hConv n t g x - g x‖ₑ ≤ ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ := by
        rw [hdiff_eq x]
        calc ‖∫ y : Space n, heatK n t y * (g (x - y) - g x)‖ₑ
            ≤ ∫⁻ y : Space n, ‖heatK n t y * (g (x - y) - g x)‖ₑ := enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ := by
              refine lintegral_congr fun y => ?_; simp [enorm_mul]
      have hq0 : 0 < q := hpq.symm.pos
      have hsplit : ∀ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ =
          (‖heatK n t y‖ₑ ^ (1 / q)) * (‖heatK n t y‖ₑ ^ (1 / p) * ‖g (x - y) - g x‖ₑ) := by
        intro y
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (by positivity) (by positivity),
          one_div, one_div, hpq.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
      have hhold : (∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ) ≤
          (∫⁻ y : Space n, (‖heatK n t y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) *
          (∫⁻ y : Space n, (‖heatK n t y‖ₑ ^ (1 / p) * ‖g (x - y) - g x‖ₑ) ^ p) ^ (1 / p) := by
        simp_rw [hsplit]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq.symm
          (((continuous_heatK t).measurable.enorm.pow_const (1 / q)).aemeasurable)
          ((((continuous_heatK t).measurable.enorm.pow_const (1 / p)).mul
            ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).measurable.enorm).aemeasurable)
      have hleft_eq : (∫⁻ y : Space n, (‖heatK n t y‖ₑ ^ (1 / q)) ^ q) = 1 := by
        have : (fun y : Space n => (‖heatK n t y‖ₑ ^ (1 / q)) ^ q) = fun y => ‖heatK n t y‖ₑ := by
          ext y; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
        rw [this, lintegral_enorm_heatK ht]
      have hright_eq : (∫⁻ y : Space n, (‖heatK n t y‖ₑ ^ (1 / p) * ‖g (x - y) - g x‖ₑ) ^ p) =
          ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      rw [hleft_eq, ENNReal.one_rpow, one_mul, hright_eq] at hhold
      calc ‖hConv n t g x - g x‖ₑ ^ p
          ≤ ((∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow (le_trans h1 hhold) hp0.le
        _ = ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have hmeas_prod : AEMeasurable (Function.uncurry fun x y : Space n =>
        ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p) (volume.prod volume) := by
      have hc1 : Continuous (fun z : Space n × Space n => heatK n t z.2) :=
        (continuous_heatK t).comp continuous_snd
      have hc2 : Continuous (fun z : Space n × Space n => g (z.1 - z.2) - g z.1) :=
        (hg_cont.comp (continuous_fst.sub continuous_snd)).sub (hg_cont.comp continuous_fst)
      exact (hc1.measurable.enorm.mul (hc2.measurable.enorm.pow_const p)).aemeasurable
    calc (∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p)
        ≤ ∫⁻ x : Space n, ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p :=
          lintegral_mono hpt_x
      _ = ∫⁻ y : Space n, ∫⁻ x : Space n, ‖heatK n t y‖ₑ * ‖g (x - y) - g x‖ₑ ^ p :=
          lintegral_lintegral_swap hmeas_prod
      _ = ∫⁻ y : Space n, ‖heatK n t y‖ₑ * Φ y := by
          refine lintegral_congr fun y => ?_
          exact lintegral_const_mul' _ _ (by simp)
  -- Finish via `ENNReal.tendsto_nhds_zero`:
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · rw [hε_top]; exact Eventually.of_forall fun _ => le_top
  let δ : ℝ := ε.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
  have hε_eq : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal hε_top
  let M_r : ℝ := (volume (Metric.closedBall (0 : Space n) (R + 1))).toReal + 1
  have hM_pos : 0 < M_r := by positivity
  let η : ℝ := (δ / (2 * M_r)) ^ (1 / p)
  have hη : 0 < η := rpow_pos_of_pos (by positivity) _
  have huc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  rcases Metric.uniformContinuous_iff.mp huc η hη with ⟨r₀, hr₀, hdist⟩
  let r : ℝ := min r₀ 1
  have hr : 0 < r := lt_min hr₀ zero_lt_one
  -- For `‖y‖ < r`, `Φ y ≤ ENNReal.ofReal (δ / 2)`.
  have hΦ_small : ∀ y : Space n, ‖y‖ < r → Φ y ≤ ENNReal.ofReal (δ / 2) := by
    intro y hy
    have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right r₀ 1)
    have hy0 : ‖y‖ < r₀ := lt_of_lt_of_le hy (min_le_left r₀ 1)
    have hpt : ∀ x : Space n, ‖g (x - y) - g x‖ₑ ^ p ≤
        (Metric.closedBall (0 : Space n) (R + 1)).indicator (fun _ => ENNReal.ofReal (η ^ p)) x := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Space n) (R + 1)
      · rw [Set.indicator_of_mem hx]
        have hd : dist (x - y) x < r₀ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy0
        have hg_lt : ‖g (x - y) - g x‖ ≤ η := by
          have := hdist hd
          rw [Real.dist_eq, ← Real.norm_eq_abs] at this
          exact this.le
        have hen : ‖g (x - y) - g x‖ₑ ≤ ENNReal.ofReal η := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hg_lt
        calc ‖g (x - y) - g x‖ₑ ^ p
            ≤ (ENNReal.ofReal η) ^ p := ENNReal.rpow_le_rpow hen hp0.le
          _ = ENNReal.ofReal (η ^ p) := ENNReal.ofReal_rpow_of_nonneg hη.le hp0.le
      · rw [Set.indicator_of_notMem hx]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hx1 : R < ‖x‖ := by linarith
        have hx2 : R < ‖x - y‖ := by
          have := norm_sub_norm_le x y
          linarith
        rw [hR_zero x hx1, hR_zero (x - y) hx2, sub_self, enorm_zero, ENNReal.zero_rpow_of_pos hp0]
    have hηp : η ^ p = δ / (2 * M_r) := by
      dsimp [η]; rw [← rpow_mul (by positivity), one_div_mul_cancel hp0.ne', rpow_one]
    calc Φ y
        ≤ ∫⁻ x : Space n, (Metric.closedBall (0 : Space n) (R + 1)).indicator
            (fun _ => ENNReal.ofReal (η ^ p)) x := lintegral_mono hpt
      _ = ENNReal.ofReal (η ^ p) * volume (Metric.closedBall (0 : Space n) (R + 1)) := by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
      _ ≤ ENNReal.ofReal (δ / (2 * M_r)) * ENNReal.ofReal M_r := by
          rw [hηp]
          gcongr
          rw [← ENNReal.ofReal_toReal hvol_lt_top.ne]
          exact ENNReal.ofReal_le_ofReal (by dsimp [M_r]; linarith)
      _ = ENNReal.ofReal (δ / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hM_pos.ne']
  -- As `t → 0⁺`, `B * ofReal ((√2)^n * exp (-(r^2 / (8 * t)))) ≤ ofReal (δ / 2)`.
  have htail_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      B * ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) ≤ ENNReal.ofReal (δ / 2) := by
    let Br : ℝ := B.toReal + 1
    have hBr : 0 < Br := by positivity
    have hB_le : B ≤ ENNReal.ofReal Br := by
      rw [← ENNReal.ofReal_toReal hB_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [Br]; linarith)
    let target : ℝ := δ / (2 * Br * (√2) ^ n)
    have htarget : 0 < target := by positivity
    -- Need `exp (-(r^2 / (8 * t))) ≤ target`, i.e., for small `t > 0`, `r^2 / (8 * t) ≥ -log target`.
    let t₀ : ℝ := r ^ 2 / (8 * (max (-Real.log target) 1))
    have ht₀ : 0 < t₀ := by positivity
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    have hdiv : max (-Real.log target) 1 ≤ r ^ 2 / (8 * t) := by
      rw [le_div_iff₀ (by linarith [ht.1] : (0 : ℝ) < 8 * t)]
      have h1 : t < r ^ 2 / (8 * max (-Real.log target) 1) := ht.2
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * max (-Real.log target) 1)).mp h1
      linarith
    have hexp : exp (-(r ^ 2 / (8 * t))) ≤ target := by
      rw [← exp_log htarget]
      apply exp_le_exp.mpr
      linarith [le_max_left (-Real.log target) 1]
    calc B * ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t))))
        ≤ ENNReal.ofReal Br * ENNReal.ofReal ((√2) ^ n * target) :=
          mul_le_mul' hB_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by positivity)))
      _ = ENNReal.ofReal (Br * ((√2) ^ n * target)) :=
          (ENNReal.ofReal_mul hBr.le).symm
      _ = ENNReal.ofReal (δ / 2) := by
          congr 1; dsimp [target]
          field_simp [hBr.ne', (pow_pos (sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)) n).ne']
  filter_upwards [self_mem_nhdsWithin, htail_ev] with t ht htail
  have hmeas_lt : MeasurableSet {y : Space n | ‖y‖ < r} :=
    measurableSet_lt continuous_norm.measurable measurable_const
  have hsplit_set : (∫⁻ y : Space n, ‖heatK n t y‖ₑ * Φ y) =
      (∫⁻ y in {y : Space n | ‖y‖ < r}, ‖heatK n t y‖ₑ * Φ y) +
      (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ * Φ y) := by
    have hcompl : ({y : Space n | ‖y‖ < r} : Set (Space n))ᶜ = {y : Space n | r ≤ ‖y‖} := by
      ext y; simp [not_lt]
    rw [← hcompl, lintegral_add_compl _ hmeas_lt]
  have hpart1 : (∫⁻ y in {y : Space n | ‖y‖ < r}, ‖heatK n t y‖ₑ * Φ y) ≤ ENNReal.ofReal (δ / 2) := by
    calc (∫⁻ y in {y : Space n | ‖y‖ < r}, ‖heatK n t y‖ₑ * Φ y)
        ≤ ∫⁻ y in {y : Space n | ‖y‖ < r}, ‖heatK n t y‖ₑ * ENNReal.ofReal (δ / 2) :=
          setLIntegral_mono' hmeas_lt fun y hy => mul_le_mul' le_rfl (hΦ_small y hy)
      _ ≤ ∫⁻ y : Space n, ‖heatK n t y‖ₑ * ENNReal.ofReal (δ / 2) := setLIntegral_le_lintegral _ _
      _ = (∫⁻ y : Space n, ‖heatK n t y‖ₑ) * ENNReal.ofReal (δ / 2) :=
          lintegral_mul_const _ (continuous_heatK t).measurable.enorm
      _ = ENNReal.ofReal (δ / 2) := by rw [lintegral_enorm_heatK ht, one_mul]
  have hpart2 : (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ * Φ y) ≤ ENNReal.ofReal (δ / 2) := by
    have hmeas_ge : MeasurableSet {y : Space n | r ≤ ‖y‖} :=
      measurableSet_le measurable_const continuous_norm.measurable
    calc (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ * Φ y)
        ≤ ∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ * B :=
          setLIntegral_mono' hmeas_ge fun y _ => mul_le_mul' le_rfl (hΦ_le_B y)
      _ = B * ∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ := by
          rw [lintegral_mul_const _ (continuous_heatK t).measurable.enorm, mul_comm]
      _ ≤ B * ENNReal.ofReal ((√2) ^ n * exp (-(r ^ 2 / (8 * t)))) :=
          mul_le_mul' le_rfl (lintegral_heatK_tail_le ht hr.le)
      _ ≤ ENNReal.ofReal (δ / 2) := htail
  calc (∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p)
      ≤ ∫⁻ y : Space n, ‖heatK n t y‖ₑ * Φ y := htonelli t ht
    _ = (∫⁻ y in {y : Space n | ‖y‖ < r}, ‖heatK n t y‖ₑ * Φ y) +
        (∫⁻ y in {y : Space n | r ≤ ‖y‖}, ‖heatK n t y‖ₑ * Φ y) := hsplit_set
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hpart1 hpart2
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, hε_eq]

/-- `L^p` approximate identity for any `u ∈ L^p(ℝ^n)` (`1 < p`). -/
lemma tendsto_lintegral_hConv_sub {n : ℕ} {u : Space n → ℝ} {p : ℝ}
    (hp : 1 < p) (hup : MemLp u (ENNReal.ofReal p) volume) :
    Tendsto (fun t : ℝ => ∫⁻ x : Space n, ‖hConv n t u x - u x‖ₑ ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε_top : ε = ⊤
  · rw [hε_top]; exact Eventually.of_forall fun _ => le_top
  let δ : ℝ := ε.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
  have hε_eq : ENNReal.ofReal δ = ε := ENNReal.ofReal_toReal hε_top
  let η : ℝ := (δ / (4 * (3 : ℝ) ^ p)) ^ (1 / p)
  have hη : 0 < η := rpow_pos_of_pos (by positivity) _
  rcases hup.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hη).ne'
    with ⟨g, hg_cs, hg_sub, hg_cont, hg_lp⟩
  have hg_int_le : (∫⁻ x : Space n, ‖u x - g x‖ₑ ^ p) ≤ ENNReal.ofReal (δ / (4 * (3 : ℝ) ^ p)) := by
    have h1 := hg_sub
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top] at h1
    simp only [ENNReal.toReal_ofReal hp0.le] at h1
    have h2 := ENNReal.rpow_le_rpow h1 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hη.le hp0.le] at h2
    have hηp : η ^ p = δ / (4 * (3 : ℝ) ^ p) := by
      dsimp [η]; rw [← rpow_mul (by positivity), one_div_mul_cancel hp0.ne', rpow_one]
    rw [hηp] at h2
    exact h2
  have hg_tend := tendsto_lintegral_hConv_sub_of_compact hg_cont hg_cs hp
  have hg_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p) ≤ ENNReal.ofReal (δ / (2 * (3 : ℝ) ^ p)) :=
    (ENNReal.tendsto_nhds_zero.mp hg_tend) _ (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [self_mem_nhdsWithin, hg_ev] with t ht hgt
  have hsub_eq : ∀ x : Space n, hConv n t u x - hConv n t g x = hConv n t (u - g) x := by
    intro x
    unfold hConv
    rw [← integral_sub (integrable_heatK_mul hp hup ht x) (integrable_heatK_mul hp hg_lp ht x)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [Pi.sub_apply, mul_sub]
  have hpt : ∀ x : Space n, ‖hConv n t u x - u x‖ₑ ^ p ≤
      (3 : ℝ≥0∞) ^ p * (‖hConv n t (u - g) x‖ₑ ^ p + ‖hConv n t g x - g x‖ₑ ^ p + ‖u x - g x‖ₑ ^ p) := by
    intro x
    have htri : ‖hConv n t u x - u x‖ₑ ≤
        ‖hConv n t (u - g) x‖ₑ + ‖hConv n t g x - g x‖ₑ + ‖u x - g x‖ₑ := by
      have hid : hConv n t u x - u x =
          (hConv n t (u - g) x) + (hConv n t g x - g x) + (g x - u x) := by
        rw [← hsub_eq x]; ring
      rw [hid]
      calc ‖hConv n t (u - g) x + (hConv n t g x - g x) + (g x - u x)‖ₑ
          ≤ ‖hConv n t (u - g) x + (hConv n t g x - g x)‖ₑ + ‖g x - u x‖ₑ := enorm_add_le _ _
        _ ≤ ‖hConv n t (u - g) x‖ₑ + ‖hConv n t g x - g x‖ₑ + ‖u x - g x‖ₑ := by
            rw [show ‖g x - u x‖ₑ = ‖u x - g x‖ₑ by rw [← enorm_neg, neg_sub]]
            exact add_le_add (enorm_add_le _ _) le_rfl
    exact le_trans (ENNReal.rpow_le_rpow htri hp0.le) (ennreal_add3_rpow_le hp0)
  have hconv_ug : (∫⁻ x : Space n, ‖hConv n t (u - g) x‖ₑ ^ p) ≤ ∫⁻ x : Space n, ‖u x - g x‖ₑ ^ p := by
    have hpt2 : ∀ x : Space n, ‖hConv n t (u - g) x‖ₑ ^ p ≤
        (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖(u - g) y‖ₑ) ^ p := by
      intro x
      apply ENNReal.rpow_le_rpow _ hp0.le
      calc ‖∫ y : Space n, heatK n t (x - y) * (u - g) y‖ₑ
          ≤ ∫⁻ y : Space n, ‖heatK n t (x - y) * (u - g) y‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖(u - g) y‖ₑ := by
            refine lintegral_congr fun y => ?_; simp [enorm_mul]
    have hself := ENNReal.rpow_le_rpow
      (lintegral_heatK_conv_rpow_le_self ht hp (hup.sub hg_lp).aestronglyMeasurable) hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one] at hself
    calc (∫⁻ x : Space n, ‖hConv n t (u - g) x‖ₑ ^ p)
        ≤ ∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖(u - g) y‖ₑ) ^ p :=
          lintegral_mono hpt2
      _ ≤ ∫⁻ y : Space n, ‖(u - g) y‖ₑ ^ p := hself
      _ = ∫⁻ x : Space n, ‖u x - g x‖ₑ ^ p := rfl
  have hm1 : AEMeasurable (fun x : Space n => ‖hConv n t (u - g) x‖ₑ ^ p) volume :=
    ((continuous_hConv hp (hup.sub hg_lp) ht).measurable.enorm.pow_const p).aemeasurable
  have hm2 : AEMeasurable (fun x : Space n => ‖hConv n t g x - g x‖ₑ ^ p) volume :=
    ((((continuous_hConv hp hg_lp ht).sub hg_cont).measurable.enorm).pow_const p).aemeasurable
  have h3_eq : (3 : ℝ≥0∞) ^ p = ENNReal.ofReal ((3 : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hp0.le]
    norm_num
  calc (∫⁻ x : Space n, ‖hConv n t u x - u x‖ₑ ^ p)
      ≤ ∫⁻ x : Space n, (3 : ℝ≥0∞) ^ p *
          (‖hConv n t (u - g) x‖ₑ ^ p + ‖hConv n t g x - g x‖ₑ ^ p + ‖u x - g x‖ₑ ^ p) :=
        lintegral_mono hpt
    _ = (3 : ℝ≥0∞) ^ p *
          ((∫⁻ x : Space n, ‖hConv n t (u - g) x‖ₑ ^ p) +
           (∫⁻ x : Space n, ‖hConv n t g x - g x‖ₑ ^ p) +
           (∫⁻ x : Space n, ‖u x - g x‖ₑ ^ p)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le (by simp)).ne,
          lintegral_add_left' (f := fun x : Space n => ‖hConv n t (u - g) x‖ₑ ^ p + ‖hConv n t g x - g x‖ₑ ^ p)
            (hm1.add hm2),
          lintegral_add_left' (f := fun x : Space n => ‖hConv n t (u - g) x‖ₑ ^ p) hm1]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) *
          (ENNReal.ofReal (δ / (4 * (3 : ℝ) ^ p)) +
           ENNReal.ofReal (δ / (2 * (3 : ℝ) ^ p)) +
           ENNReal.ofReal (δ / (4 * (3 : ℝ) ^ p))) := by
        rw [h3_eq]
        exact mul_le_mul' le_rfl (add_le_add (add_le_add (le_trans hconv_ug hg_int_le) hgt) hg_int_le)
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← hε_eq]
        congr 1
        have h3p : (3 : ℝ) ^ p ≠ 0 := (rpow_pos_of_pos (by norm_num) p).ne'
        field_simp [h3p]
        ring

/-- Existence of a sequence `ε k ∈ (0, 1)` along which `hConv n (ε k) u x → u x` for a.e. `x`. -/
lemma exists_seq_hConv_tendsto_ae {n : ℕ} {u : Space n → ℝ} {p : ℝ}
    (hp : 1 < p) (hup : MemLp u (ENNReal.ofReal p) volume) :
    ∃ ε : ℕ → ℝ, (∀ k : ℕ, 0 < ε k ∧ ε k < 1) ∧
      ∀ᵐ x : Space n, Tendsto (fun k => hConv n (ε k) u x) atTop (𝓝 (u x)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have htend := tendsto_lintegral_hConv_sub hp hup
  -- For each `k : ℕ`, choose `ε k ∈ (0, 1)` with `∫⁻ x, ‖hConv n (ε k) u x - u x‖ₑ ^ p ≤ (2⁻¹)^k`.
  have hchoose : ∀ k : ℕ, ∃ t : ℝ, (0 < t ∧ t < 1) ∧
      (∫⁻ x : Space n, ‖hConv n t u x - u x‖ₑ ^ p) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by simp) k
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫⁻ x : Space n, ‖hConv n t u x - u x‖ₑ ^ p) ≤ (2 : ℝ≥0∞)⁻¹ ^ k :=
      (ENNReal.tendsto_nhds_zero.mp htend) _ hpos
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    rcases (hev2.and hev1).exists with ⟨t, ht, hle⟩
    exact ⟨t, ht, hle⟩
  choose ε hε hε_le using hchoose
  refine ⟨ε, hε, ?_⟩
  have hsum_fin : (∫⁻ x : Space n, ∑' k : ℕ, ‖hConv n (ε k) u x - u x‖ₑ ^ p) < ⊤ := by
    have hmeas : ∀ k : ℕ, AEMeasurable (fun x : Space n => ‖hConv n (ε k) u x - u x‖ₑ ^ p) volume := by
      intro k
      exact (((continuous_hConv hp hup (hε k).1).aestronglyMeasurable.sub
        hup.aestronglyMeasurable).enorm.pow_const p)
    rw [lintegral_tsum hmeas]
    calc ∑' k : ℕ, ∫⁻ x : Space n, ‖hConv n (ε k) u x - u x‖ₑ ^ p
        ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_le_tsum hε_le
      _ = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric (2 : ℝ≥0∞)⁻¹
      _ < ⊤ := by
          rw [ENNReal.inv_lt_top]
          exact tsub_pos_of_lt (by norm_num)
  have hae_fin : ∀ᵐ x : Space n, (∑' k : ℕ, ‖hConv n (ε k) u x - u x‖ₑ ^ p) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k =>
      (((continuous_hConv hp hup (hε k).1).aestronglyMeasurable.sub
        hup.aestronglyMeasurable).enorm.pow_const p)) hsum_fin.ne
  filter_upwards [hae_fin] with x hx
  have hterm0 : Tendsto (fun k : ℕ => ‖hConv n (ε k) u x - u x‖ₑ ^ p) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hen0 : Tendsto (fun k : ℕ => ‖hConv n (ε k) u x - u x‖ₑ) atTop (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ≥0∞ => z ^ (1 / p)) :=
      ENNReal.continuous_rpow_const
    have hcomp : Tendsto (fun k : ℕ => (‖hConv n (ε k) u x - u x‖ₑ ^ p) ^ (1 / p)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) ^ (1 / p) = 0 := ENNReal.zero_rpow_of_pos (by positivity)
      have h := (hcont.tendsto 0).comp hterm0
      rw [h0] at h
      exact h
    have heq : (fun k : ℕ => (‖hConv n (ε k) u x - u x‖ₑ ^ p) ^ (1 / p)) =
        fun k => ‖hConv n (ε k) u x - u x‖ₑ := by
      ext k; rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    rwa [heq] at hcomp
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hev := (ENNReal.tendsto_nhds_zero.mp hen0) (ENNReal.ofReal (δ / 2))
    (ENNReal.ofReal_pos.mpr (by positivity))
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hle_e := hN k hk
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle_e
  linarith

/-- Joint measurability of `(t, z) ↦ heatK n t z`. -/
lemma measurable_heatK_uncurry (n : ℕ) :
    Measurable (fun p : ℝ × Space n => heatK n p.1 p.2) := by
  unfold heatK
  refine Finset.measurable_prod Finset.univ fun i _ => ?_
  unfold k1
  have h1 : Measurable (fun p : ℝ × Space n => (4 * π * p.1) ^ (-(1 / 2 : ℝ))) :=
    (measurable_const.mul measurable_fst).pow_const (-(1 / 2 : ℝ))
  have hcoord : Measurable (fun p : ℝ × Space n => p.2 i) :=
    ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).continuous.measurable).comp measurable_snd
  have h2 : Measurable (fun p : ℝ × Space n => exp (-((p.2 i) ^ 2 / (4 * p.1)))) :=
    Real.measurable_exp.comp (((hcoord.pow_const 2).div (measurable_const.mul measurable_fst)).neg)
  exact h1.mul h2

/-- Dyadic proof that `∫⁻ t in Ioc 0 1, ofReal (t ^ (-γ)) < ⊤` whenever `γ < 1`. -/
lemma lintegral_Ioc_rpow_lt_top {γ : ℝ} (hγ : γ < 1) :
    (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-γ))) < ⊤ := by
  by_cases hγ0 : γ ≤ 0
  · have hle : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-γ)) ≤ 1 := by
      intro t ht
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (rpow_le_one ht.1.le ht.2 (by linarith))
    calc (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-γ)))
        ≤ ∫⁻ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := setLIntegral_mono' measurableSet_Ioc hle
      _ = volume (Set.Ioc (0 : ℝ) 1) := by rw [setLIntegral_one]
      _ < ⊤ := by simp
  · push Not at hγ0
    have hcov : Set.Ioc (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k) := by
      intro t ht
      rw [Set.mem_iUnion]
      have hpos : 0 < t := ht.1
      have hle1 : t ≤ 1 := ht.2
      have hex : ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) < t := by
        have htend : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ (k + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        rcases (tendsto_order.mp htend).2 t hpos |>.exists with ⟨k, hk⟩
        exact ⟨k, hk⟩
      classical
      let k₀ := Nat.find hex
      have hk₀ : ((2 : ℝ)⁻¹) ^ (k₀ + 1) < t := Nat.find_spec hex
      refine ⟨k₀, hk₀, ?_⟩
      cases hk : k₀ with
      | zero => simpa using hle1
      | succ m =>
        have hmin : ¬ (((2 : ℝ)⁻¹) ^ (m + 1) < t) := Nat.find_min hex (by omega)
        exact le_of_not_gt hmin
    have hstep : ∀ k : ℕ,
        (∫⁻ t in Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k), ENNReal.ofReal (t ^ (-γ))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1))) ^ k := by
      intro k
      have ha : 0 < ((2 : ℝ)⁻¹) ^ (k + 1) := by positivity
      have hmono : ∀ t ∈ Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k),
          ENNReal.ofReal (t ^ (-γ)) ≤ ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ (-γ)) := by
        intro t ht
        apply ENNReal.ofReal_le_ofReal
        rw [rpow_neg (lt_trans ha ht.1).le, rpow_neg ha.le]
        exact inv_anti₀ (rpow_pos_of_pos ha γ) (rpow_le_rpow ha.le ht.1.le hγ0.le)
      have hvol : volume (Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k)) =
          ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := by
        rw [Real.volume_Ioc]
        congr 1
        rw [pow_succ]; ring
      have hval : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (-γ) * ((2 : ℝ)⁻¹) ^ (k + 1) =
          (2 : ℝ) ^ (γ - 1) * ((2 : ℝ) ^ (γ - 1)) ^ k := by
        have h1 : (((2 : ℝ)⁻¹) ^ (k + 1)) ^ (-γ) = ((2 : ℝ) ^ γ) ^ (k + 1) := by
          rw [inv_pow, inv_rpow (by positivity), rpow_neg (by positivity), inv_inv,
            ← rpow_natCast, ← rpow_mul (by norm_num), mul_comm ((k + 1 : ℕ) : ℝ) γ,
            rpow_mul (by norm_num), rpow_natCast]
        have h2 : (2 : ℝ) ^ γ * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (γ - 1) := by
          rw [sub_eq_add_neg, rpow_add (by norm_num : (0 : ℝ) < 2), rpow_neg_one]
        rw [h1, ← mul_pow, h2, pow_succ']
      calc (∫⁻ t in Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k), ENNReal.ofReal (t ^ (-γ)))
          ≤ ∫⁻ _t in Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k),
              ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ (-γ)) :=
            setLIntegral_mono' measurableSet_Ioc hmono
        _ = ENNReal.ofReal ((((2 : ℝ)⁻¹) ^ (k + 1)) ^ (-γ)) *
              ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (k + 1)) := by rw [setLIntegral_const, hvol]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (γ - 1) * ((2 : ℝ) ^ (γ - 1)) ^ k) := by
            rw [← ENNReal.ofReal_mul (rpow_nonneg ha.le _), hval]
        _ = ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1))) ^ k := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
    have hr_lt1 : ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) < 1 := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
      exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    calc (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-γ)))
        ≤ ∫⁻ t in ⋃ k : ℕ, Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k),
            ENNReal.ofReal (t ^ (-γ)) := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ t in Set.Ioc (((2 : ℝ)⁻¹) ^ (k + 1)) (((2 : ℝ)⁻¹) ^ k),
            ENNReal.ofReal (t ^ (-γ)) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1))) ^ k :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (γ - 1))) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (γ - 1)))⁻¹ := by
          rw [ENNReal.tsum_geometric]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt1))

/-- Dyadic proof that `∫⁻ t in Ioi 1, ofReal (t ^ (-γ)) < ⊤` whenever `1 < γ`. -/
lemma lintegral_Ioi_rpow_lt_top {γ : ℝ} (hγ : 1 < γ) :
    (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-γ))) < ⊤ := by
  have hγ0 : 0 < γ := lt_trans zero_lt_one hγ
  have hcov : Set.Ioi (1 : ℝ) ⊆ ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    intro t ht
    rw [Set.mem_iUnion]
    have hex : ∃ k : ℕ, t ≤ (2 : ℝ) ^ (k + 1) := by
      have htend : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1)
      rcases (tendsto_atTop.mp htend t).exists with ⟨k, hk⟩
      exact ⟨k, hk⟩
    classical
    let k₀ := Nat.find hex
    have hk₀ : t ≤ (2 : ℝ) ^ (k₀ + 1) := Nat.find_spec hex
    refine ⟨k₀, ?_, hk₀⟩
    cases hk : k₀ with
    | zero => simpa using ht
    | succ m =>
      have hmin : ¬ (t ≤ (2 : ℝ) ^ (m + 1)) := Nat.find_min hex (by omega)
      exact lt_of_not_ge hmin
  have hstep : ∀ k : ℕ,
      (∫⁻ t in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (t ^ (-γ))) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ (1 - γ))) ^ k := by
    intro k
    have ha : 0 < (2 : ℝ) ^ k := by positivity
    have hmono : ∀ t ∈ Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        ENNReal.ofReal (t ^ (-γ)) ≤ ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) := by
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      rw [rpow_neg (lt_trans ha ht.1).le, rpow_neg ha.le]
      exact inv_anti₀ (rpow_pos_of_pos ha γ) (rpow_le_rpow ha.le ht.1.le hγ0.le)
    have hvol : volume (Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
      rw [Real.volume_Ioc]; congr 1; rw [pow_succ]; ring
    have hval : ((2 : ℝ) ^ k) ^ (-γ) * (2 : ℝ) ^ k = ((2 : ℝ) ^ (1 - γ)) ^ k := by
      have h1 : ((2 : ℝ) ^ k) ^ (-γ) = ((2 : ℝ) ^ (-γ)) ^ k := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num), mul_comm (k : ℝ) (-γ),
          rpow_mul (by norm_num), rpow_natCast]
      have h2 : (2 : ℝ) ^ (-γ) * (2 : ℝ) = (2 : ℝ) ^ (1 - γ) := by
        rw [sub_eq_add_neg, rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one, mul_comm]
      rw [h1, ← mul_pow, h2]
    calc (∫⁻ t in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (t ^ (-γ)))
        ≤ ∫⁻ _t in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) :=
          setLIntegral_mono' measurableSet_Ioc hmono
      _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-γ)) * ENNReal.ofReal ((2 : ℝ) ^ k) := by
          rw [setLIntegral_const, hvol]
      _ = ENNReal.ofReal (((2 : ℝ) ^ (1 - γ)) ^ k) := by
          rw [← ENNReal.ofReal_mul (rpow_nonneg ha.le _), hval]
      _ = (ENNReal.ofReal ((2 : ℝ) ^ (1 - γ))) ^ k := ENNReal.ofReal_pow (by positivity) k
  have hr_lt1 : ENNReal.ofReal ((2 : ℝ) ^ (1 - γ)) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  calc (∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-γ)))
      ≤ ∫⁻ t in ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (t ^ (-γ)) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ t in Set.Ioc ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (t ^ (-γ)) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (1 - γ))) ^ k := ENNReal.tsum_le_tsum hstep
    _ = (1 - ENNReal.ofReal ((2 : ℝ) ^ (1 - γ)))⁻¹ := ENNReal.tsum_geometric _
    _ < ⊤ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt1)

/-- Measurability of `t ↦ ∫⁻ y, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ` for measurable `f₀`. -/
lemma measurable_heatK_lintegral_t {n : ℕ} {f₀ : Space n → ℝ} (hf₀ : Measurable f₀) (x : Space n) :
    Measurable (fun t : ℝ => ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) := by
  have hker : Measurable (fun q : ℝ × Space n => ‖heatK n q.1 (x - q.2)‖ₑ * ‖f₀ q.2‖ₑ) :=
    ((measurable_heatK_uncurry n).comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).enorm.mul
      (hf₀.comp measurable_snd).enorm
  exact hker.lintegral_prod_right'

/-- Measurability of `(x, t) ↦ ∫⁻ y, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ` for measurable `f₀`. -/
lemma measurable_heatK_lintegral_xt {n : ℕ} {f₀ : Space n → ℝ} (hf₀ : Measurable f₀) :
    Measurable (fun q : Space n × ℝ => ∫⁻ y : Space n, ‖heatK n q.2 (q.1 - y)‖ₑ * ‖f₀ y‖ₑ) := by
  have hker : Measurable (fun q : (Space n × ℝ) × Space n =>
      ‖heatK n q.1.2 (q.1.1 - q.2)‖ₑ * ‖f₀ q.2‖ₑ) :=
    ((measurable_heatK_uncurry n).comp
      ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).sub measurable_snd))).enorm.mul
      (hf₀.comp measurable_snd).enorm
  exact hker.lintegral_prod_right'

/-- Unified `L^s` bound for time-integrated heat convolutions via weighted Hölder + Tonelli + Young. -/
lemma lintegral_time_hConv_rpow_lt_top {n : ℕ} {f : Space n → ℝ} {p s : ℝ}
    (hp : 1 < p) (hps : p < s) (hfp : MemLp f (ENNReal.ofReal p) volume)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (hS_fin : (∫⁻ t in S, ENNReal.ofReal (t ^ (-((n : ℝ) / 2 * (1 / p - 1 / s))))) < ⊤) :
    (∫⁻ x : Space n, (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) < ⊤ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hs1 : 1 < s := lt_trans hp hps
  have hs0 : 0 < s := lt_trans zero_lt_one hs1
  let s' : ℝ := s / (s - 1)
  have hs's : s'.HolderConjugate s := (Real.holderConjugate_iff.mpr ⟨hs1, by
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1.ne'
    dsimp [s']; field_simp [hs0.ne', this]; ring⟩).symm
  have hs'0 : 0 < s' := hs's.pos
  let γ : ℝ := (n : ℝ) / 2 * (1 / p - 1 / s)
  -- Replace `f` by its measurable version `f₀` so Tonelli has genuine `Measurable` integrand.
  let f₀ : Space n → ℝ := hfp.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hfp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae : f =ᵐ[volume] f₀ := hfp.aestronglyMeasurable.ae_eq_mk
  have hf₀_norm : eLpNorm f₀ (ENNReal.ofReal p) volume = eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_congr_ae hf_ae.symm
  have hT_eq : ∀ t x, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) =
      ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ := by
    intro t x
    refine lintegral_congr_ae ?_
    filter_upwards [hf_ae] with y hy
    rw [hy]
  simp_rw [hT_eq]
  let J : ℝ≥0∞ := ∫⁻ t in S, ENNReal.ofReal (t ^ (-γ))
  -- Pointwise weighted Hölder in `t`:
  have hpoint : ∀ x : Space n,
      (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s ≤
        J ^ (s / s') * ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
    intro x
    have hsplit : ∀ t ∈ S, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) =
        ENNReal.ofReal (t ^ (-(γ / s'))) * (ENNReal.ofReal (t ^ (γ / s')) *
          ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) := by
      intro t ht
      have ht0 : 0 < t := hS_pos ht
      rw [← mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg ht0.le _), ← rpow_add ht0,
        neg_add_cancel, rpow_zero, ENNReal.ofReal_one, one_mul]
    have hT_meas_x : Measurable (fun t : ℝ => ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) :=
      measurable_heatK_lintegral_t hf₀_meas x
    have hhold : (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ≤
        (∫⁻ t in S, (ENNReal.ofReal (t ^ (-(γ / s')))) ^ s') ^ (1 / s') *
        (∫⁻ t in S, (ENNReal.ofReal (t ^ (γ / s')) *
          ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) ^ (1 / s) := by
      rw [setLIntegral_congr_fun hS_meas hsplit]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hs's
        ((measurable_id.pow_const (-(γ / s'))).ennreal_ofReal.aemeasurable)
        (((measurable_id.pow_const (γ / s')).ennreal_ofReal.mul hT_meas_x).aemeasurable)
    have hleft_eq : (∫⁻ t in S, (ENNReal.ofReal (t ^ (-(γ / s')))) ^ s') = J := by
      refine setLIntegral_congr_fun hS_meas fun t ht => ?_
      have ht0 : 0 < t := hS_pos ht
      rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg ht0.le _) hs'0.le,
        ← rpow_mul ht0.le]
      congr 2; field_simp [hs'0.ne']
    have hright_eq : (∫⁻ t in S, (ENNReal.ofReal (t ^ (γ / s')) *
          ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) =
        ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
      refine setLIntegral_congr_fun hS_meas fun t ht => ?_
      have ht0 : 0 < t := hS_pos ht
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
        ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg ht0.le _) hs0.le,
        ← rpow_mul ht0.le]
      congr 3; ring
    rw [hleft_eq, hright_eq] at hhold
    calc (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s
        ≤ (J ^ (1 / s') * (∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
            (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) ^ (1 / s)) ^ s :=
          ENNReal.rpow_le_rpow hhold hs0.le
      _ = J ^ (s / s') * ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
            (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs0.ne', ENNReal.rpow_one, one_div_mul_eq_div]
  -- Swap `x` and `t` by Tonelli and apply Young's inequality for each `t ∈ S`:
  have hJ_lt_top : J < ⊤ := hS_fin
  have hJpow_ne : J ^ (s / s') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_lt_top.ne
  have hswap_meas : AEMeasurable (Function.uncurry fun (x : Space n) (t : ℝ) =>
      ENNReal.ofReal (t ^ (γ * (s / s'))) *
        (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) (volume.prod (volume.restrict S)) := by
    have h1 : Measurable (fun q : Space n × ℝ => ENNReal.ofReal (q.2 ^ (γ * (s / s')))) :=
      (measurable_snd.pow_const _).ennreal_ofReal
    have h2 : Measurable (fun q : Space n × ℝ =>
        (∫⁻ y : Space n, ‖heatK n q.2 (q.1 - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) :=
      (measurable_heatK_lintegral_xt hf₀_meas).pow_const s
    exact (h1.mul h2).aemeasurable
  have hinner_bound : ∀ t ∈ S,
      ENNReal.ofReal (t ^ (γ * (s / s'))) *
        (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s) ≤
        ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s *
          ENNReal.ofReal (t ^ (-γ)) := by
    intro t ht
    have ht0 : 0 < t := hS_pos ht
    have hyoung := lintegral_heatK_conv_rpow_le_young (n := n) ht0 hp hps hf₀_meas.aestronglyMeasurable
    have hyoung_s := ENNReal.rpow_le_rpow hyoung hs0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
      ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (four_pi_t_pos ht0).le _) hs0.le,
      ← rpow_mul (four_pi_t_pos ht0).le, hf₀_norm] at hyoung_s
    have hexp_eq : -(n : ℝ) / 2 * (1 / p - 1 / s) * s = -γ * s := by dsimp [γ]; ring
    rw [hexp_eq, mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le,
      ENNReal.ofReal_mul (rpow_nonneg (by positivity) _)] at hyoung_s
    have hcomb : ENNReal.ofReal (t ^ (γ * (s / s'))) * ENNReal.ofReal (t ^ (-γ * s)) =
        ENNReal.ofReal (t ^ (-γ)) := by
      rw [← ENNReal.ofReal_mul (rpow_nonneg ht0.le _), ← rpow_add ht0]
      congr 2
      have hss' : s / s' - s = -1 := by
        have hinv : s'⁻¹ + s⁻¹ = 1 := hs's.inv_add_inv_eq_one
        have : s / s' = s * s'⁻¹ := div_eq_mul_inv s s'
        have h1 : s * s'⁻¹ + s * s⁻¹ = s := by rw [← mul_add, hinv, mul_one]
        rw [mul_inv_cancel₀ hs0.ne'] at h1
        linarith
      calc γ * (s / s') + -γ * s = γ * (s / s' - s) := by ring
        _ = γ * (-1) := by rw [hss']
        _ = -γ := by ring
    calc ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s)
        ≤ ENNReal.ofReal (t ^ (γ * (s / s'))) *
            (ENNReal.ofReal ((4 * π) ^ (-γ * s)) * ENNReal.ofReal (t ^ (-γ * s)) *
              (eLpNorm f (ENNReal.ofReal p) volume) ^ s) :=
          mul_le_mul' le_rfl hyoung_s
      _ = ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s *
            (ENNReal.ofReal (t ^ (γ * (s / s'))) * ENNReal.ofReal (t ^ (-γ * s))) := by ring
      _ = ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s *
            ENNReal.ofReal (t ^ (-γ)) := by rw [hcomb]
  have hC_lt_top : ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hs0.le hfp.eLpNorm_lt_top.ne)
  calc (∫⁻ x : Space n, (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s)
      ≤ ∫⁻ x : Space n, J ^ (s / s') * ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s :=
        lintegral_mono hpoint
    _ = J ^ (s / s') * ∫⁻ x : Space n, ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s :=
        lintegral_const_mul' _ _ hJpow_ne
    _ = J ^ (s / s') * ∫⁻ t in S, ∫⁻ x : Space n, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
        rw [lintegral_lintegral_swap hswap_meas]
    _ = J ^ (s / s') * ∫⁻ t in S, ENNReal.ofReal (t ^ (γ * (s / s'))) *
          ∫⁻ x : Space n, (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
        congr 1
        refine setLIntegral_congr_fun hS_meas fun t _ => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ J ^ (s / s') * ∫⁻ t in S,
          ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s *
            ENNReal.ofReal (t ^ (-γ)) :=
        mul_le_mul' le_rfl (setLIntegral_mono' hS_meas hinner_bound)
    _ = J ^ (s / s') *
          ((ENNReal.ofReal ((4 * π) ^ (-γ * s)) * (eLpNorm f (ENNReal.ofReal p) volume) ^ s) * J) := by
        congr 1
        exact lintegral_const_mul' _ _ hC_lt_top.ne
    _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hJpow_ne) (ENNReal.mul_lt_top hC_lt_top hJ_lt_top)

/-- Unified pointwise `L^∞` bound for time-integrated heat convolutions. -/
lemma time_hConv_le_const {n : ℕ} {f : Space n → ℝ} {p : ℝ}
    (hp : 1 < p) (hfp : MemLp f (ENNReal.ofReal p) volume)
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_pos : S ⊆ Set.Ioi 0)
    (hS_fin : (∫⁻ t in S, ENNReal.ofReal (t ^ (-((n : ℝ) / 2 * (1 / p))))) < ⊤) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : Space n,
      (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ≤ C := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]; field_simp [hp0.ne', this]; ring⟩
  let γ : ℝ := (n : ℝ) / 2 * (1 / p)
  let C : ℝ≥0∞ :=
    ENNReal.ofReal ((4 * π) ^ (-γ)) * eLpNorm f (ENNReal.ofReal p) volume *
      ∫⁻ t in S, ENNReal.ofReal (t ^ (-γ))
  have hK_lt_top : ENNReal.ofReal ((4 * π) ^ (-γ)) * eLpNorm f (ENNReal.ofReal p) volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfp.eLpNorm_lt_top
  refine ⟨C, ENNReal.mul_lt_top hK_lt_top hS_fin, fun x => ?_⟩
  have hmono : ∀ t ∈ S,
      (∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ≤
        (ENNReal.ofReal ((4 * π) ^ (-γ)) * eLpNorm f (ENNReal.ofReal p) volume) *
          ENNReal.ofReal (t ^ (-γ)) := by
    intro t ht
    have ht0 : 0 < t := hS_pos ht
    have h1 := lintegral_heatK_mul_le ht0 hpq hfp.aestronglyMeasurable x
    have hexp : -(n : ℝ) / 2 * (1 / p) = -γ := by dsimp [γ]; ring
    rw [hexp, mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le,
      ENNReal.ofReal_mul (rpow_nonneg (by positivity) _)] at h1
    exact h1.trans_eq (by ring)
  calc (∫⁻ t in S, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ)
      ≤ ∫⁻ t in S, (ENNReal.ofReal ((4 * π) ^ (-γ)) * eLpNorm f (ENNReal.ofReal p) volume) *
          ENNReal.ofReal (t ^ (-γ)) := setLIntegral_mono' hS_meas hmono
    _ = C := lintegral_const_mul' _ _ hK_lt_top.ne

/-- If `ρ ∈ L^∞` and `u ∈ L^p`, then `lam * (ρ * u) ∈ L^p`. -/
lemma memLp_f_of_memLp_u {n : ℕ} {lam : ℝ} {ρ u : Space n → ℝ} {p : ℝ}
    (hρ_inf : MemLp ρ ⊤ volume) (hu : MemLp u (ENNReal.ofReal p) volume) :
    MemLp (fun x => lam * (ρ x * u x)) (ENNReal.ofReal p) volume := by
  have hρ_ae : ∀ᵐ x : Space n, ‖ρ x‖ₑ ≤ eLpNormEssSup ρ volume := ae_le_eLpNormEssSup
  have hρ_ne : eLpNormEssSup ρ volume ≠ ⊤ := by
    have h := hρ_inf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h
    exact h.ne
  let M : ℝ := |lam| * (eLpNormEssSup ρ volume).toReal
  refine hu.of_le_mul (c := M) ?_ ?_
  · exact aestronglyMeasurable_const.mul (hρ_inf.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  · filter_upwards [hρ_ae] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have hρx : |ρ x| ≤ (eLpNormEssSup ρ volume).toReal := by
      have h1 := ENNReal.toReal_mono hρ_ne hx
      simpa [Real.norm_eq_abs] using h1
    calc |lam| * (|ρ x| * |u x|)
        ≤ |lam| * ((eLpNormEssSup ρ volume).toReal * |u x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρx (abs_nonneg _)) (abs_nonneg _)
      _ = M * |u x| := by dsimp [M]; ring

/-- Initial Hölder step: `ρ ∈ L^{n/2}` and `u ∈ L^{2n/(n-2)}` implies `lam * (ρ * u) ∈ L^{2n/(n+2)}`. -/
lemma memLp_f_initial {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} {ρ u : Space n → ℝ}
    (hρ_lp : MemLp ρ (ENNReal.ofReal ((n : ℝ) / 2)) volume)
    (hu_lp : MemLp u (ENNReal.ofReal ((2 * (n : ℝ)) / ((n : ℝ) - 2))) volume) :
    MemLp (fun x => lam * (ρ x * u x)) (ENNReal.ofReal ((2 * (n : ℝ)) / ((n : ℝ) + 2))) volume := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let pf : ℝ := (2 * (n : ℝ)) / ((n : ℝ) + 2)
  let r1 : ℝ := (n : ℝ) / 2
  let r2 : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  have hpf1 : 1 < pf := by
    dsimp [pf]; rw [one_lt_div (by linarith)]; linarith
  have hpf0 : 0 < pf := lt_trans zero_lt_one hpf1
  have hr1_0 : 0 < r1 := by dsimp [r1]; linarith
  have hr2_0 : 0 < r2 := by dsimp [r2]; exact div_pos (by linarith) (by linarith)
  let a : ℝ := r1 / pf
  let b : ℝ := r2 / pf
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [a, r1, pf]
      have : (n : ℝ) / 2 / (2 * (n : ℝ) / ((n : ℝ) + 2)) = ((n : ℝ) + 2) / 4 := by
        field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) + 2 ≠ 0 by linarith]; ring
      rw [this]; linarith
    · dsimp [a, b, r1, r2, pf]
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) + 2 ≠ 0 by linarith,
        show (n : ℝ) - 2 ≠ 0 by linarith]
      ring
  have hprod : MemLp (fun x => ρ x * u x) (ENNReal.ofReal pf) volume := by
    refine ⟨hρ_lp.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpf0).ne' ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hpf0.le]
    have hint_lt : (∫⁻ x : Space n, ‖ρ x * u x‖ₑ ^ pf) < ⊤ := by
      have h1 : (∫⁻ x : Space n, ‖ρ x * u x‖ₑ ^ pf) ≤
          (∫⁻ x : Space n, (‖ρ x‖ₑ ^ pf) ^ a) ^ (1 / a) *
          (∫⁻ x : Space n, (‖u x‖ₑ ^ pf) ^ b) ^ (1 / b) := by
        have hrew : (fun x : Space n => ‖ρ x * u x‖ₑ ^ pf) =
            fun x => (‖ρ x‖ₑ ^ pf) * (‖u x‖ₑ ^ pf) := by
          ext x; rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpf0.le]
        rw [hrew]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume hab
          (hρ_lp.aestronglyMeasurable.enorm.pow_const pf)
          (hu_lp.aestronglyMeasurable.enorm.pow_const pf)
      have ha_eq : (fun x : Space n => (‖ρ x‖ₑ ^ pf) ^ a) = fun x => ‖ρ x‖ₑ ^ r1 := by
        ext x; rw [← ENNReal.rpow_mul]; congr 1; dsimp [a]; field_simp [hpf0.ne']
      have hb_eq : (fun x : Space n => (‖u x‖ₑ ^ pf) ^ b) = fun x => ‖u x‖ₑ ^ r2 := by
        ext x; rw [← ENNReal.rpow_mul]; congr 1; dsimp [b]; field_simp [hpf0.ne']
      rw [ha_eq, hb_eq] at h1
      have hρ_int : (∫⁻ x : Space n, ‖ρ x‖ₑ ^ r1) < ⊤ := by
        have h := hρ_lp.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr1_0).ne' ENNReal.ofReal_ne_top] at h
        simp only [ENNReal.toReal_ofReal hr1_0.le] at h
        have hp := ENNReal.rpow_lt_top_of_nonneg hr1_0.le h.ne
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr1_0.ne', ENNReal.rpow_one] at hp
        exact hp
      have hu_int : (∫⁻ x : Space n, ‖u x‖ₑ ^ r2) < ⊤ := by
        have h := hu_lp.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr2_0).ne' ENNReal.ofReal_ne_top] at h
        simp only [ENNReal.toReal_ofReal hr2_0.le] at h
        have hp := ENNReal.rpow_lt_top_of_nonneg hr2_0.le h.ne
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr2_0.ne', ENNReal.rpow_one] at hp
        exact hp
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hρ_int.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu_int.ne))
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint_lt.ne
  exact hprod.const_mul lam

/-- Finite-step bootstrap induction: from `∀ᵐ x, ‖u x‖ₑ ≤ I₁ f x + I₂ f x` to `u ∈ L^∞`. -/
lemma memLp_top_of_ae_le_heat_potential {n : ℕ} (hn : 3 ≤ n) {lam : ℝ} {ρ u : Space n → ℝ}
    (hρ_inf : MemLp ρ ⊤ volume)
    (hu_init : MemLp u (ENNReal.ofReal ((2 * (n : ℝ)) / ((n : ℝ) - 2))) volume)
    (hfp_init : MemLp (fun x => lam * (ρ x * u x))
      (ENNReal.ofReal ((2 * (n : ℝ)) / ((n : ℝ) + 2))) volume)
    (hae : ∀ᵐ x : Space n, ‖u x‖ₑ ≤
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖lam * (ρ y * u y)‖ₑ) +
      (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖lam * (ρ y * u y)‖ₑ)) :
    MemLp u ⊤ volume := by
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let f : Space n → ℝ := fun x => lam * (ρ x * u x)
  let p₀ : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  let pf : ℝ := (2 * (n : ℝ)) / ((n : ℝ) + 2)
  have hp₀1 : 1 < p₀ := by dsimp [p₀]; rw [one_lt_div (by linarith)]; linarith
  have hpf1 : 1 < pf := by dsimp [pf]; rw [one_lt_div (by linarith)]; linarith
  have h1pf : 1 / pf = ((n : ℝ) + 2) / (2 * (n : ℝ)) := by
    dsimp [pf]; field_simp [hn_pos.ne', show (n : ℝ) + 2 ≠ 0 by linarith]
  have h1p₀ : 1 / p₀ = ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
    dsimp [p₀]; field_simp [hn_pos.ne', show (n : ℝ) - 2 ≠ 0 by linarith]
  -- Base case: whenever `p₀ ≤ p`, `1 / p < 2 / n`, and `u ∈ L^p`, we get `u ∈ L^∞`!
  have hbase : ∀ p : ℝ, p₀ ≤ p → 1 / p < 2 / (n : ℝ) →
      MemLp u (ENNReal.ofReal p) volume → MemLp u ⊤ volume := by
    intro p hp₀p hlt hup
    have hp1 : 1 < p := lt_of_lt_of_le hp₀1 hp₀p
    have hp0 : 0 < p := lt_trans zero_lt_one hp1
    have hfp : MemLp f (ENNReal.ofReal p) volume := memLp_f_of_memLp_u hρ_inf hup
    have hγ1 : (n : ℝ) / 2 * (1 / p) < 1 := by
      have := mul_lt_mul_of_pos_left hlt (by positivity : (0 : ℝ) < (n : ℝ) / 2)
      have hr : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
      linarith
    have hγ2 : 1 < (n : ℝ) / 2 * (1 / pf) := by
      rw [h1pf]
      have hr : (n : ℝ) / 2 * (((n : ℝ) + 2) / (2 * (n : ℝ))) = ((n : ℝ) + 2) / 4 := by
        field_simp [hn_pos.ne']; ring
      rw [hr]; linarith
    rcases time_hConv_le_const hp1 hfp measurableSet_Ioc (fun _ ht => ht.1)
      (lintegral_Ioc_rpow_lt_top hγ1) with ⟨C1, hC1_lt, hC1⟩
    rcases time_hConv_le_const hpf1 hfp_init measurableSet_Ioi
      (fun _ ht => Set.mem_Ioi.mpr (lt_trans zero_lt_one ht))
      (lintegral_Ioi_rpow_lt_top hγ2) with ⟨C2, hC2_lt, hC2⟩
    refine ⟨hu_init.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_exponent_top]
    have hle : eLpNormEssSup u volume ≤ C1 + C2 := by
      unfold eLpNormEssSup
      exact essSup_le_of_ae_le (C1 + C2) (by
        filter_upwards [hae] with x hx
        exact le_trans hx (add_le_add (hC1 x) (hC2 x)))
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hC1_lt, hC2_lt⟩)
  -- Induction on `m : ℕ`: `1 / p < (2 + m) / n → u ∈ L^∞`.
  have hind : ∀ m : ℕ, ∀ p : ℝ, p₀ ≤ p → 1 / p < (2 + (m : ℝ)) / (n : ℝ) →
      MemLp u (ENNReal.ofReal p) volume → MemLp u ⊤ volume := by
    intro m
    induction m with
    | zero =>
      intro p hp₀p hlt hup
      apply hbase p hp₀p _ hup
      simpa using hlt
    | succ m ih =>
      intro p hp₀p hlt hup
      by_cases hbase_cond : 1 / p < 2 / (n : ℝ)
      · exact hbase p hp₀p hbase_cond hup
      · push Not at hbase_cond
        have hp1 : 1 < p := lt_of_lt_of_le hp₀1 hp₀p
        have hp0 : 0 < p := lt_trans zero_lt_one hp1
        let invs : ℝ := 1 / p - 1 / (n : ℝ)
        have hinvs_pos : 0 < invs := by
          have : 1 / (n : ℝ) < 2 / (n : ℝ) := div_lt_div_of_pos_right (by norm_num) hn_pos
          dsimp [invs]; linarith
        let s : ℝ := 1 / invs
        have hs_inv : 1 / s = 1 / p - 1 / (n : ℝ) := by dsimp [s, invs]; rw [one_div_one_div]
        have hs0 : 0 < s := by dsimp [s]; positivity
        have hps : p < s := by
          have h1 : 1 / s < 1 / p := by rw [hs_inv]; linarith [one_div_pos.mpr hn_pos]
          exact (one_div_lt_one_div hs0 hp0).mp h1
        have hp₀s : p₀ ≤ s := le_trans hp₀p hps.le
        have hpf_lt_s : pf < s := by
          have h1 : 1 / s < 1 / pf := by
            have hle : 1 / p ≤ 1 / p₀ := one_div_le_one_div_of_le (lt_trans zero_lt_one hp₀1) hp₀p
            rw [hs_inv, h1pf]
            have : 1 / p₀ < ((n : ℝ) + 2) / (2 * (n : ℝ)) := by
              rw [h1p₀]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
            linarith [one_div_pos.mpr hn_pos]
          exact (one_div_lt_one_div hs0 (lt_trans zero_lt_one hpf1)).mp h1
        have hγ1 : (n : ℝ) / 2 * (1 / p - 1 / s) < 1 := by
          rw [hs_inv]
          have : (n : ℝ) / 2 * (1 / p - (1 / p - 1 / (n : ℝ))) = 1 / 2 := by
            field_simp [hn_pos.ne']; ring
          linarith
        have hγ2 : 1 < (n : ℝ) / 2 * (1 / pf - 1 / s) := by
          have h1s_lt : 1 / s < 1 / p₀ := by
            have hle : 1 / p ≤ 1 / p₀ := one_div_le_one_div_of_le (lt_trans zero_lt_one hp₀1) hp₀p
            rw [hs_inv]; linarith [one_div_pos.mpr hn_pos]
          have hsub : 2 / (n : ℝ) < 1 / pf - 1 / s := by
            have hd : 1 / pf - 1 / p₀ = 2 / (n : ℝ) := by
              rw [h1pf, h1p₀]; field_simp [hn_pos.ne']; ring
            linarith
          have := mul_lt_mul_of_pos_left hsub (by positivity : (0 : ℝ) < (n : ℝ) / 2)
          have hr : (n : ℝ) / 2 * (2 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
          linarith
        have hfp : MemLp f (ENNReal.ofReal p) volume := memLp_f_of_memLp_u hρ_inf hup
        have hI1_lt := lintegral_time_hConv_rpow_lt_top hp1 hps hfp measurableSet_Ioc
          (fun _ ht => ht.1) (lintegral_Ioc_rpow_lt_top hγ1)
        have hI2_lt := lintegral_time_hConv_rpow_lt_top hpf1 hpf_lt_s hfp_init measurableSet_Ioi
          (fun _ ht => Set.mem_Ioi.mpr (lt_trans zero_lt_one ht)) (lintegral_Ioi_rpow_lt_top hγ2)
        have hus : MemLp u (ENNReal.ofReal s) volume := by
          refine ⟨hu_init.aestronglyMeasurable, ?_⟩
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top]
          simp only [ENNReal.toReal_ofReal hs0.le]
          have hint_u : (∫⁻ x : Space n, ‖u x‖ₑ ^ s) < ⊤ := by
            have hle_ae : ∀ᵐ x : Space n, ‖u x‖ₑ ^ s ≤ (2 : ℝ≥0∞) ^ s *
                ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s +
                 (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) := by
              filter_upwards [hae] with x hx
              exact le_trans (ENNReal.rpow_le_rpow hx hs0.le) (ennreal_add_rpow_le hs0)
            have hsum_lt : (∫⁻ x : Space n,
                (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s +
                (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) < ⊤ := by
              have hmeas1 : Measurable (fun x : Space n =>
                  (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) := by
                let f₀ := hfp.aestronglyMeasurable.mk f
                have hf₀_m : Measurable f₀ := hfp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
                have hf_eq : f =ᵐ[volume] f₀ := hfp.aestronglyMeasurable.ae_eq_mk
                have hfun : (fun x : Space n =>
                    (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) =
                    fun x => (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f₀ y‖ₑ) ^ s := by
                  ext x; congr 1
                  refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
                  refine lintegral_congr_ae ?_
                  filter_upwards [hf_eq] with y hy; rw [hy]
                rw [hfun]
                have hker : Measurable (fun q : (Space n × ℝ) × Space n =>
                    ‖heatK n q.1.2 (q.1.1 - q.2)‖ₑ * ‖f₀ q.2‖ₑ) :=
                  ((measurable_heatK_uncurry n).comp
                    ((measurable_snd.comp measurable_fst).prodMk
                      ((measurable_fst.comp measurable_fst).sub measurable_snd))).enorm.mul
                    (hf₀_m.comp measurable_snd).enorm
                exact (hker.lintegral_prod_right'.lintegral_prod_right').pow_const s
              rw [lintegral_add_left hmeas1]
              exact ENNReal.add_lt_top.mpr ⟨hI1_lt, hI2_lt⟩
            calc (∫⁻ x : Space n, ‖u x‖ₑ ^ s)
                ≤ ∫⁻ x : Space n, (2 : ℝ≥0∞) ^ s *
                    ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s +
                     (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) :=
                  lintegral_mono_ae hle_ae
              _ = (2 : ℝ≥0∞) ^ s * ∫⁻ x : Space n,
                    ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s +
                     (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) ^ s) :=
                  lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hs0.le (by simp)).ne
              _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs0.le (by simp)) hsum_lt
          exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hint_u.ne
        have hs_lt : 1 / s < (2 + (m : ℝ)) / (n : ℝ) := by
          rw [hs_inv]
          have : (2 + ((m + 1 : ℕ) : ℝ)) / (n : ℝ) - 1 / (n : ℝ) = (2 + (m : ℝ)) / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']; ring
          linarith
        exact ih s hp₀s hs_lt hus
  -- Instantiate induction at `m = n`, `p = p₀`:
  have hstart : 1 / p₀ < (2 + (n : ℝ)) / (n : ℝ) := by
    rw [h1p₀, div_lt_div_iff₀ (by linarith) hn_pos]
    nlinarith
  exact hind n p₀ le_rfl hstart hu_init

/-- Complete proof of `OMA.S_mo_397058.main`. -/
theorem mo_397058_main : type_of% @OMA.S_mo_397058.main := by
  intro n hn u ρ du lam _hlam hρ_lp hρ_inf hu_lp hdu_lp hgrad hpde
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  let p₀ : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  let pf : ℝ := (2 * (n : ℝ)) / ((n : ℝ) + 2)
  have hp₀1 : 1 < p₀ := by dsimp [p₀]; rw [one_lt_div (by linarith)]; linarith
  have hpf1 : 1 < pf := by dsimp [pf]; rw [one_lt_div (by linarith)]; linarith
  let f : Space n → ℝ := fun x => lam * (ρ x * u x)
  have hfp : MemLp f (ENNReal.ofReal pf) volume := memLp_f_initial hn hρ_lp hu_lp
  have hpde' : ∀ φ : Space n → ℝ, OMA.S_mo_397058.IsTest φ →
      (∫ y, inner ℝ (du y) (gradient φ y)) = ∫ y, f y * φ y := by
    intro φ hφ
    rw [hpde φ hφ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp [f]; ring
  rcases exists_seq_hConv_tendsto_ae hp₀1 hu_lp with ⟨ε, hε, hae_tend⟩
  have hae : ∀ᵐ x : Space n, ‖u x‖ₑ ≤
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) +
      (∫⁻ t in Set.Ioi (1 : ℝ), ∫⁻ y : Space n, ‖heatK n t (x - y)‖ₑ * ‖f y‖ₑ) := by
    filter_upwards [hae_tend] with x hx
    have hlim : Tendsto (fun k : ℕ => ‖hConv n (ε k) u x‖ₑ) atTop (𝓝 ‖u x‖ₑ) :=
      (continuous_enorm.tendsto (u x)).comp hx
    exact le_of_tendsto hlim (Eventually.of_forall fun k =>
      enorm_hConv_le hn hp₀1 hpf1 hu_lp hdu_lp hfp hgrad hpde' (hε k).1 (hε k).2 x)
  exact memLp_top_of_ae_le_heat_potential hn hρ_inf hu_lp hfp hae

end MO397058

theorem OMA.solution : type_of% @OMA.S_mo_397058.main :=
  MO397058.mo_397058_main
