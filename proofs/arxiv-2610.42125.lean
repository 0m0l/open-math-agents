import OMAStatements.S_arxiv_2610_42125
import Mathlib

/-!
# Failure of log-free decay for fractional Burgers rarefaction waves

Take order 3/2, end states 0 and 1, and the supremum norm.
For a nonnegative classical solution the claimed estimate would persist under
the rescaling v(t,x) = A u(A^3 t,A^2 x). It would keep v small on the left
and force v(t,z) ≥ 1/(2t) for z ≥ 1 throughout a long logarithmic time
interval. A negative minimum of v(t,x) + k(x+2)^2 - c log(t/b) contradicts
the equation because the positive tail of the symmetric integral is too large.

We also construct the required solution, starting from a smooth transition
and taking a limit of monotone time steps with a truncated kernel and a
backward difference. No well-posedness theorem is assumed.
-/

open MeasureTheory Set Filter OMA.S_arxiv_2610_42125
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Burgers

/- 1. Kernel estimates and the normalization constant -/

def ker (y : ℝ) := (y ^ (5/2 : ℝ))⁻¹

def den : ℝ := ∫ y in Ioi (0:ℝ), 2 * (1 - Real.cos y) / y ^ (1 + (3/2 : ℝ))

def symm (f : ℝ → ℝ) (x y : ℝ) := f (x+y) + f (x-y) - 2*f x

theorem ker_pos {y : ℝ} (h : 0 < y) : 0 < ker y :=
  inv_pos.mpr (Real.rpow_pos_of_pos h _)

theorem ker_eq {y : ℝ} (h : 0 < y) : ker y = y ^ (-(5/2) : ℝ) :=
  (Real.rpow_neg h.le _).symm

theorem sq_ker {y : ℝ} (hy : 0 < y) : y^2 * ker y = y ^ (-(1/2) : ℝ) := by
  rw [ker_eq hy, ← Real.rpow_natCast, ← Real.rpow_add hy]
  norm_num

theorem ker_tail {b : ℝ} (hb : 0 < b) :
    IntegrableOn ker (Ioi b) := by
  exact (integrableOn_Ioi_rpow_of_lt (a := -(5/2)) (by norm_num) hb).congr_fun
    (fun _ hy => (ker_eq (hb.trans hy)).symm) measurableSet_Ioi

theorem ker_int {b : ℝ} (hb : 0 < b) :
    (∫ y in Ioi b, ker y) = b ^ (-(3/2) : ℝ) * (2/3) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun y : ℝ => y ^ (-(5/2) : ℝ))
        (fun _ hy => ker_eq (hb.trans hy)),
    integral_Ioi_rpow_of_lt (by norm_num) hb]
  norm_num
  ring

theorem sq_near (b : ℝ) :
    IntegrableOn (fun y => y^2 * ker y) (Ioc 0 b) := by
  have H := (intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=b)
    (r:= -(1/2)) (by norm_num)).1
  exact H.congr_fun (fun _ hy => (sq_ker hy.1).symm) measurableSet_Ioc

theorem sq_int {b : ℝ} (hb : 0 < b) :
    (∫ y in Ioc 0 b, y^2 * ker y) = 2 * Real.sqrt b := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun y : ℝ => y ^ (-(1/2) : ℝ))
        (fun _ hy => sq_ker hy.1),
    ← intervalIntegral.integral_of_le hb.le, integral_rpow (Or.inl (by norm_num)),
    Real.sqrt_eq_rpow]
  norm_num
  ring

theorem ker_Integrable {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    {M N : ℝ} (hM : ∀ y : ℝ, 0 < y → |f y| ≤ M * (y ^ 2 * ker y))
    (hN : ∀ y : ℝ, 0 < y → |f y| ≤ N * ker y) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · apply ((sq_near 1).integrable.const_mul M).mono'
      (hf.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs]
    exact hM y hy.1
  · apply ((ker_tail zero_lt_one).integrable.const_mul N).mono'
      (hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs]
    exact hN y (zero_lt_one.trans hy)

theorem den_pos : 0 < den := by
  let f := fun y : ℝ => 2 * (1 - Real.cos y) / y ^ (1 + (3/2:ℝ))
  have hk : ∀ y, f y = 2 * (1 - Real.cos y) * ker y := by
    intro y
    unfold f ker
    rw [div_eq_mul_inv]
    norm_num
  have hf : ∀ y : ℝ, 0 < y → 0 ≤ f y := by
    intro y hy
    rw [hk]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one y)))
      (ker_pos hy).le
  have hi : IntegrableOn f (Ioi 0) := by
    apply ker_Integrable (M:=1) (N:=4) (by apply Measurable.aestronglyMeasurable; unfold f; fun_prop)
    · intro y hy
      rw [abs_of_nonneg (hf y hy), hk, one_mul]
      apply mul_le_mul_of_nonneg_right _ (ker_pos hy).le
      have he := Real.sin_sq_eq_half_sub (y/2)
      rw [show (2:ℝ) * (y/2) = y by ring] at he
      have hs := sq_le_sq.mpr (Real.abs_sin_le_abs (x:=y/2))
      nlinarith
    · intro y hy
      rw [abs_of_nonneg (hf y hy), hk]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos y]) (ker_pos hy).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 0 Real.pi) ?_)
    · rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by simpa using Real.pi_pos)
    · intro y hy
      refine ⟨?_,hy.1⟩
      change f y ≠ 0
      rw [hk]
      have h := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl _) hy.2.le hy.1
      rw [Real.cos_zero] at h
      exact (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (ker_pos hy.1)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using hf y hy

/- 2. Scaling of the integral and a lower bound from its positive tail -/

def D (f : ℝ → ℝ) (x : ℝ) := ∫ y in Ioi (0:ℝ), symm f x y * ker y

theorem D_eq (f : ℝ → ℝ) (x : ℝ) :
    fractionalLaplacian (3/2) f x = - D f x / den := by
  unfold fractionalLaplacian D den
  rw [← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  dsimp [symm, ker]
  rw [show (1:ℝ) + 3 / 2 = 5/2 by norm_num, div_eq_mul_inv]
  ring

theorem ker_scale {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    ker (a^2*y) = (a^5)⁻¹ * ker y := by
  unfold ker
  rw [Real.mul_rpow (sq_nonneg a) hy.le, mul_inv, ← Real.rpow_natCast_mul ha.le]
  norm_num

theorem D_scale {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (x : ℝ) :
    D (fun z => a * f (a^2*z)) x = a^4 * D f (a^2*x) := by
  let g := fun z => symm f (a^2*x) z * ker z
  have h : ∀ y ∈ Ioi (0:ℝ), symm (fun z => a * f (a^2*z)) x y * ker y =
      a^6 * g (a^2*y) := by
    intro y hy
    dsimp [g]
    rw [ker_scale ha hy]
    dsimp [symm]
    rw [mul_add, mul_sub]
    field_simp
  unfold D
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_comp_mul_left_Ioi g 0 (sq_pos_of_pos ha), mul_zero, smul_eq_mul]
  change a^6 * ((a^2)⁻¹ * D f (a^2*x)) = _
  field_simp
  rfl

def H : ℝ := ∫ y in Ioi (4:ℝ), ker y

theorem Hpos : 0 < H := by
  unfold H
  rw [ker_int (by norm_num)]
  positivity

theorem D_low {f : ℝ → ℝ} {x k l : ℝ}
    (hi : IntegrableOn (fun y => symm f x y * ker y) (Ioi 0))
    (hl : ∀ y : ℝ, 0 < y → -(2*k) * y^2 ≤ symm f x y)
    (hr : ∀ y : ℝ, 4 < y → l - 2*k ≤ symm f x y) :
    -(8*k) + (l - 2*k)*H ≤ D f x := by
  have hn := hi.mono_set (Ioc_subset_Ioi_self : Ioc (0:ℝ) 4 ⊆ Ioi 0)
  have ht := hi.mono_set (Ioi_subset_Ioi (show (0:ℝ) ≤ 4 by norm_num))
  have ha := setIntegral_mono_on ((sq_near 4).integrable.const_mul (-(2*k)))
    hn measurableSet_Ioc (fun y hy => by
      change -(2*k) * (y^2*ker y) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hl _ hy.1) (ker_pos hy.1).le)
  have hb := setIntegral_mono_on ((ker_tail (b:=4) (by norm_num)).integrable.const_mul (l - 2*k))
    ht measurableSet_Ioi (fun y hy =>
      mul_le_mul_of_nonneg_right (hr y hy) (ker_pos (lt_trans (by norm_num : (0:ℝ)<4) hy)).le)
  rw [integral_const_mul, sq_int (by norm_num)] at ha
  rw [integral_const_mul] at hb
  unfold D
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 4),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hn ht]
  apply add_le_add _ hb
  rw [show Real.sqrt 4 = 2 by norm_num] at ha
  linarith

/- 3. Contact with a quadratic in space and a logarithm in time -/

theorem past_deriv {a t d : ℝ} {f : ℝ → ℝ} (ha : a < t) (hd : HasDerivAt f d t)
    (hm : ∀ s ∈ Icc a t, f t ≤ f s) : d ≤ 0 := by
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm s ⟨hs.1.le, hs.2.le⟩))
    (sub_nonpos.mpr hs.2.le)

def barrier (c b t : ℝ) := c * (Real.log t - Real.log b)

structure Flow (v : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ)
  nn : ∀ t > 0, ∀ x, 0 ≤ v t x
  diff : ∀ t > 0, ∀ x, DifferentiableAt ℝ (v t) x
  int : ∀ t > 0, ∀ x, IntegrableOn (fun y => symm (v t) x y * ker y) (Ioi 0)
  dt : ∀ t > 0, ∀ x, HasDerivAt (fun s => v s x)
    (D (v t) x / den - v t x * deriv (v t) x) t

theorem low_touch {v : ℝ → ℝ → ℝ} (V : Flow v) {t x k l : ℝ} (ht : 0 < t)
    (hk : 0 < k) (hx : (x+2)^2 < 1) (hv : v t x ≤ k)
    (hm : ∀ z, v t x + k*(x+2)^2 ≤ v t z + k*(z+2)^2)
    (hr : ∀ z : ℝ, 1 ≤ z → l ≤ v t z) :
    -(8*k) + (l - 2*k)*H ≤ D (v t) x ∧ v t x * deriv (v t) x ≤ 2*k^2 := by
  have hxl : -1 < x+2 := by nlinarith
  constructor
  · apply D_low (V.int t ht x)
    · intro y _
      unfold symm
      linarith only [hm (x+y), hm (x-y)]
    · intro y hy
      unfold symm
      linarith only [hr (x+y) (by linarith), V.nn t ht (x-y), hv]
  · have hl : IsLocalMin (fun z : ℝ => v t z + k*(z+2)^2) x :=
      Eventually.of_forall hm
    have hd := hl.hasDerivAt_eq_zero ((V.diff t ht x).hasDerivAt.add
      ((((hasDerivAt_id' x).add_const 2).pow 2).const_mul k))
    norm_num at hd
    have hu : deriv (v t) x ≤ 2*k := by nlinarith
    calc
      _ ≤ k * (2*k) := mul_le_mul_of_nonneg_left hu (V.nn t ht x) |>.trans
          (mul_le_mul_of_nonneg_right hv (by positivity))
      _ = _ := by ring

theorem barrier_point {v : ℝ → ℝ → ℝ} (V : Flow v) {b T k c : ℝ}
    (hb : 0 < b) (hbT : b < T) (hk : 0 < k) (hc : 0 < c)
    (hT : barrier c b T = k)
    (hu : v T (-2) < k) :
    ∃ t ∈ Ioc b T, ∃ x : ℝ, (x+2)^2 < 1 ∧ v t x ≤ k ∧
      (∀ z, v t x + k*(x+2)^2 ≤ v t z + k*(z+2)^2) ∧
      D (v t) x / den - v t x * deriv (v t) x ≤ c * t⁻¹ := by
  let F : ℝ × ℝ → ℝ := fun p => v p.1 p.2 + k * (p.2+2)^2 - barrier c b p.1
  let S := Icc b T ×ˢ Icc (-3:ℝ) (-1)
  have hS : (T, (-2:ℝ)) ∈ S := ⟨⟨hbT.le, le_rfl⟩,by norm_num⟩
  have he : ContinuousOn F S := by
    have hav : ContinuousOn (Function.uncurry v) S :=
      V.cont.mono (fun z hz => ⟨hb.trans_le hz.1.1,mem_univ _⟩)
    have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1) S :=
      continuousOn_fst.log (fun _ hz => (hb.trans_le hz.1.1).ne')
    exact (hav.add (continuousOn_const.mul ((continuousOn_snd.add continuousOn_const).pow 2))).sub
      (continuousOn_const.mul (hlog.sub continuousOn_const))
  obtain ⟨⟨t,x⟩, ⟨⟨ht,htT⟩,hx⟩, hmin⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨_, hS⟩ he
  change b ≤ t at ht
  change t ≤ T at htT
  have htp := hb.trans_le ht
  have hn : v t x + k*(x+2)^2 < barrier c b t := by
    have hn := isMinOn_iff.mp hmin _ hS
    dsimp [F] at hn
    rw [hT] at hn
    linarith
  have hk' : barrier c b t ≤ k := by
    rw [← hT]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Real.log_le_log htp htT) le_rfl) hc.le
  have hbt : b < t := by
    by_contra! hl
    have hbe : barrier c b t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr (Real.log_le_log htp hl))
    nlinarith [V.nn t htp x, mul_nonneg hk.le (sq_nonneg (x+2))]
  refine ⟨t, ⟨hbt,htT⟩, x, ?_, ?_, ?_, ?_⟩
  · by_contra! hh
    nlinarith [V.nn t htp x]
  · nlinarith [mul_nonneg hk.le (sq_nonneg (x+2))]
  · intro z
    by_cases hz : z ∈ Icc (-3:ℝ) (-1)
    · have hs := isMinOn_iff.mp hmin (t,z) ⟨⟨ht,htT⟩,hz⟩
      dsimp [F] at hs
      linarith
    · have he' : 1 ≤ (z+2)^2 := by
        simp only [mem_Icc, not_and_or, not_le] at hz
        rcases hz with h|h <;> nlinarith
      nlinarith [V.nn t htp z]
  · have hd := ((V.dt t htp x).add_const (k*(x+2)^2)).sub
      (((Real.hasDerivAt_log htp.ne').sub_const (Real.log b)).const_mul c)
    apply sub_nonpos.mp
    apply past_deriv hbt hd
    intro s hs
    exact isMinOn_iff.mp hmin (s,x) ⟨⟨hs.1, hs.2.trans htT⟩,hx⟩

/- 4. Incompatibility of the contact inequalities at small rescaled times -/

theorem no_barrier {v : ℝ → ℝ → ℝ} (V : Flow v) {b T k c : ℝ}
    (hb : 0 < b) (hbT : b < T) (hk : 0 < k) (hc : 0 < c)
    (hT : barrier c b T = k) (hu : v T (-2) < k)
    (hr : ∀ t ∈ Ioc b T, ∀ z : ℝ, 1 ≤ z → t⁻¹ / 2 ≤ v t z)
    (he : (8*k + 2*k*H + 2*k^2*den)*T + c*den < H/2) : False := by
  obtain ⟨t, ht, x, hx, hv, hm, hd⟩ := barrier_point V hb hbT hk hc hT hu
  have ht0 := hb.trans ht.1
  obtain ⟨h1,h2⟩ := low_touch V ht0 hk hx hv hm (hr t ht)
  have h3 := (div_le_iff₀ den_pos).mp (sub_le_iff_le_add.mp hd)
  have h4 := mul_le_mul_of_nonneg_right h2 den_pos.le
  have h5 : t⁻¹ * (H/2 - c*den) ≤ 8*k + 2*k*H + 2*k^2*den := by
    linarith only [h1,h3,h4]
  have hp : 0 ≤ 8*k + 2*k*H + 2*k^2*den := by
    have := Hpos
    have := den_pos
    positivity
  have hs := (mul_le_mul_of_nonneg_left h5 ht0.le).trans (mul_le_mul_of_nonneg_right ht.2 hp)
  rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hs
  linarith

theorem small_time (C : ℝ) (hC : 0 < C) :
    ∃ r : ℝ, 1 ≤ r ∧ 2*C ≤ r^2 ∧
     let k := (C+1)*r
     (8*k + 2*k*H + 2*k^2*den) * (r^3)⁻¹ + (H/(4*den))*den < H/2 := by
  have hH := Hpos
  have hd := den_pos
  let m := 8*(C+1) + 2*(C+1)*H + 2*(C+1)^2*den
  let r := 1 + 2*C + 4*m/H
  have hm : 0 < m := by unfold m; positivity
  have h0 : 0 < 4*m/H := by positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hp : 0 < r := by linarith
  refine ⟨r,hr,?_,?_⟩
  · have h : 2*C < r := by dsimp [r]; linarith
    nlinarith
  · dsimp
    have hr' : 4*m/H < r := by dsimp [r]; linarith
    have he := (div_lt_iff₀ hH).mp hr'
    have he' : m * r^2 < (H/4) * r^3 := by
      linarith only [mul_lt_mul_of_pos_right he (sq_pos_of_pos hp)]
    have hl : 0 < 8*(C+1) + 2*(C+1)*H := by positivity
    have hl' := mul_le_mul_of_nonneg_left (show r ≤ r^2 by nlinarith) hl.le
    rw [show H/(4*den)*den = H/4 by field_simp]
    rw [← lt_sub_iff_add_lt, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    dsimp [m] at he'
    linarith only [hl',he']

/- 5. Parabolic rescaling at order 3/2 -/

def scale (a : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := a * u (a^3*t) (a^2*x)

theorem flow_scale {u : ℝ → ℝ → ℝ} (V : Flow u) {a : ℝ} (ha : 0 < a) :
    Flow (scale a u) := by
  constructor
  · let g := fun p : ℝ × ℝ => (a^3*p.1, a^2*p.2)
    have hc : Continuous g := by unfold g; fun_prop
    have hm : MapsTo g (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) :=
      fun p hp => ⟨mul_pos (pow_pos ha 3) (show (0:ℝ) < p.1 from hp.1),mem_univ _⟩
    exact continuousOn_const.mul (V.cont.comp hc.continuousOn hm)
  · intro t ht x
    exact mul_nonneg ha.le (V.nn _ (by positivity) _)
  · intro t ht x
    have h := (V.diff (a^3*t) (by positivity) (a^2*x)).comp
      (f:=fun z : ℝ => a^2*z) x (by fun_prop)
    exact h.const_mul _
  · intro t ht x
    let g := fun z => symm (u (a^3*t)) (a^2*x) z * ker z
    have I : IntegrableOn g (Ioi 0) := V.int _ (by positivity) _
    have J : IntegrableOn (fun y => g (a^2*y)) (Ioi 0) := by
      rw [integrableOn_Ioi_comp_mul_left_iff g 0 (sq_pos_of_pos ha), mul_zero]
      exact I
    apply (J.integrable.const_mul (a^6)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    dsimp [g, scale]
    rw [ker_scale ha hy]
    dsimp [symm, scale]
    rw [mul_add, mul_sub]
    field_simp
  · intro t ht x
    have hp : 0 < a^3*t := by positivity
    have hs := ((V.dt _ hp (a^2*x)).comp t ((hasDerivAt_id' t).const_mul (a^3))).const_mul a
    have hx := (((V.diff _ hp (a^2*x)).hasDerivAt.comp x
      ((hasDerivAt_id' x).const_mul (a^2))).const_mul a).deriv
    unfold scale
    rw [D_scale ha]
    simp only [Function.comp_def] at hs hx
    rw [hx]
    convert hs using 1 <;> first | rfl | ring

def edge (s : ℝ) := s ^ ((1:ℝ)/3)

theorem edge_cube {s : ℝ} (hs : 0 < s) : (edge s)^3 = s := by
  unfold edge
  rw [← Real.rpow_mul_natCast hs.le]
  norm_num

theorem edge_cancel {r : ℝ} (hr : 0 < r) : edge ((r^3)⁻¹) = r⁻¹ := by
  unfold edge
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hr.le]
  norm_num

theorem edge_pos {s : ℝ} (hs : 0 < s) : 0 < edge s :=
  Real.rpow_pos_of_pos hs _

theorem edge_mul {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    edge (a^3*s) = a*edge s := by
  unfold edge
  rw [Real.mul_rpow (by positivity) hs.le, ← Real.rpow_natCast_mul ha.le]
  norm_num

/- 6. Contradiction with a uniform scaled error bound -/

theorem scaled_est {C : ℝ} {u : ℝ → ℝ → ℝ}
    (h : ∀ t : ℝ, 0 < t → ∀ x : ℝ, |u t x - rarefaction 0 1 t x| ≤ C / edge t)
    {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    scale a u s (-2) ≤ C / edge s ∧
    (s⁻¹ ≤ a → ∀ z : ℝ, 1 ≤ z → s⁻¹ - C / edge s ≤ scale a u s z) := by
  have hq : 0 < a^3*s := by positivity
  have h' (x : ℝ) :
      |scale a u s x - a * rarefaction 0 1 (a^3*s) (a^2*x)| ≤ C / edge s := by
    have he := mul_le_mul_of_nonneg_left (h _ hq (a^2*x)) ha.le
    unfold scale
    rw [← mul_sub, abs_mul, abs_of_pos ha]
    rw [edge_mul hs ha, mul_div_assoc', mul_div_mul_left _ _ ha.ne'] at he
    exact he
  constructor
  · have hx := (abs_le.mp (h' (-2))).2
    have hh : a^2*(-2) ≤ 0 := by nlinarith
    simpa only [rarefaction, if_neg hq.ne', zero_mul, if_pos hh, mul_zero, sub_zero] using hx
  intro hb z hz
  have hx := (abs_le.mp (h' z)).1
  have hp : 0 < a^2*z := mul_pos (sq_pos_of_pos ha) (by linarith)
  have hm : s⁻¹ ≤ a * rarefaction 0 1 (a^3*s) (a^2*z) := by
    simp only [rarefaction,hq.ne',if_false,zero_mul,not_le.mpr hp,one_mul]
    split_ifs
    · simpa using hb
    · field_simp
      exact hz
  linarith

theorem contradiction {C : ℝ} (hC : 0 < C) {u : ℝ → ℝ → ℝ} (V : Flow u)
    (h : ∀ t : ℝ, 0 < t → ∀ x : ℝ, |u t x - rarefaction 0 1 t x| ≤ C / edge t) : False := by
  obtain ⟨r,hr,hrC,hsmall⟩ := small_time C hC
  let T := (r^3)⁻¹
  let k := (C+1)*r
  let c := H/(4*den)
  let b := T / Real.exp (k/c)
  have hrp : 0 < r := by linarith
  have ht : 0 < T := by dsimp [T]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 < c := div_pos Hpos (mul_pos (by norm_num) den_pos)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbt : b < T := div_lt_self ht (Real.one_lt_exp_iff.mpr (div_pos hk hc))
  have hbar : barrier c b T = k := by
    unfold barrier b
    rw [Real.log_div ht.ne' (Real.exp_pos _).ne',Real.log_exp]
    field_simp
    ring
  apply no_barrier (flow_scale V (inv_pos.mpr hb)) hb hbt hk hc hbar _ _ hsmall
  · have hf := (scaled_est h (inv_pos.mpr hb) ht).1
    unfold T at hf
    rw [edge_cancel hrp, div_inv_eq_mul] at hf
    unfold k T
    nlinarith
  · intro t ht' z hz
    have hp := hb.trans ht'.1
    have hv := (scaled_est h (inv_pos.mpr hb) hp).2
      (by simpa only [one_div] using one_div_le_one_div_of_le hb ht'.1.le) z hz
    have hle : edge t ≤ r⁻¹ := by
      rw [← edge_cancel hrp]
      exact Real.rpow_le_rpow hp.le ht'.2 (by norm_num)
    have hp' := edge_pos hp
    have hl : C / edge t ≤ t⁻¹ / 2 := by
      have h₁ : 2*C*(edge t)^2 ≤ 1 := by
        calc
          _ ≤ r^2 * (r⁻¹)^2 := mul_le_mul hrC (pow_le_pow_left₀ hp'.le hle _) (sq_nonneg _) (sq_nonneg _)
          _ = 1 := by field_simp
      field_simp
      linarith only [congrArg (fun z : ℝ => 2*C*z) (edge_cube hp), mul_le_mul_of_nonneg_right h₁ hp'.le]
    linarith

/- 7. Passage from the essential supremum to the pointwise estimate -/

theorem pointwise {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal M) (x : ℝ) : |f x| ≤ M := by
  rw [eLpNorm_exponent_top] at h
  have hh : (fun z => min |f z| M) =ᵐ[volume] (fun z => |f z|) := by
    filter_upwards [ae_le_eLpNormEssSup (μ:=volume) (f:=f)] with z hz
    rw [Real.enorm_eq_ofReal_abs] at hz
    exact min_eq_left ((ENNReal.ofReal_le_ofReal_iff hM).mp (hz.trans h))
  exact min_eq_left_iff.mp (congrFun (Measure.eq_of_ae_eq hh
    (hf.abs.min continuous_const) hf.abs) x)

theorem rare_cont {t : ℝ} (ht : 0 < t) : Continuous (rarefaction 0 1 t) := by
  have he : rarefaction 0 1 t = fun x => min 1 (max 0 (x/t)) := by
    funext x
    simp only [rarefaction,if_neg ht.ne',zero_mul, one_mul]
    split_ifs with h h'
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h ht.le),min_eq_right (by norm_num)]
    · exact (min_eq_left ((le_div_iff₀ ht).mpr (by simpa using h') |>.trans (le_max_right _ _))).symm
    · rw [max_eq_right (div_nonneg (le_of_not_ge h) ht.le),
        min_eq_right ((div_le_iff₀ ht).mpr (by simpa using le_of_not_ge h'))]
  rw [he]
  fun_prop

def good (u₀ : ℝ → ℝ) : Prop :=
  MemLp u₀ ⊤ volume ∧
  MemLp (fun x => u₀ x - rarefaction 0 1 0 x) ⊤ volume ∧
  weakLorentzNorm 2 (fun x => u₀ x - rarefaction 0 1 0 x) < ⊤

theorem refute {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (h₀ : good u₀)
    (hu : IsBurgersSolution (3/2) u₀ u) (V : Flow u) :
    ¬ (type_of% @OMA.S_arxiv_2610_42125.main) := by
  intro h
  obtain ⟨C,hC,hh⟩ := h (3/2) 0 1 (by norm_num) zero_lt_one ⊤ ENNReal.ofReal_lt_top
  norm_num at hh
  specialize hh u₀ u h₀.1 h₀.2.1 h₀.2.2 hu
  let w := fun x => u₀ x - rarefaction 0 1 0 x
  let B := 1 + eLpNorm w ⊤ volume + weakLorentzNorm 2 w
  have hf : B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top,h₀.2.1.2.ne⟩,h₀.2.2.ne⟩
  have hp : 0 < B.toReal := ENNReal.toReal_pos (by dsimp [B]; positivity) hf
  apply contradiction (mul_pos hC hp) V
  intro t ht x
  have htp := edge_pos ht
  apply pointwise ((show Continuous (u t) from continuous_iff_continuousAt.mpr fun z =>
    (V.diff _ ht z).continuousAt).sub (rare_cont ht)) (by positivity)
  apply le_trans (hh.1 t ht.le)
  change ENNReal.ofReal (C * (1+t) ^ (-(1/3):ℝ)) * B ≤ _
  nth_rw 1 [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_right_comm, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ hp.le
  apply mul_le_mul_of_nonneg_left _ hC.le
  unfold edge
  rw [← Real.rpow_neg ht.le]
  apply Real.rpow_le_rpow_of_nonpos ht (by linarith) (by norm_num)

/- 8. A smooth transition from 0 to 1 satisfies the data hypotheses -/

abbrev seed := Real.smoothTransition

theorem seed_smooth : ContDiff ℝ ∞ seed := Real.smoothTransition.contDiff

theorem seed_val (x : ℝ) : 0 ≤ seed x ∧ seed x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem seed_good : good seed := by
  have hc := seed_smooth.continuous
  have h0 : MemLp seed ⊤ volume := memLp_top_of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (seed_val x).1]
      exact (seed_val x).2)
  let v := fun x => seed x - rarefaction 0 1 0 x
  have hv : ∀ x, |v x| ≤ 1 := by
    intro x
    have h := seed_val x
    simp only [v, rarefaction, if_true]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hs : ∀ x ∉ Icc (0:ℝ) 1, v x = 0 := by
    intro x hx
    simp only [v, rarefaction, if_true]
    split_ifs with h
    · exact sub_eq_zero.mpr (Real.smoothTransition.zero_of_nonpos h.le)
    · have he : 1 ≤ x := by contrapose! hx; exact ⟨le_of_not_gt h,hx.le⟩
      exact sub_eq_zero.mpr (Real.smoothTransition.one_of_one_le he)
  have hm : Measurable v := by
    apply hc.measurable.sub
    rw [show rarefaction 0 1 0 = fun x : ℝ => if x < 0 then (0:ℝ) else 1 by
      funext x; simp [rarefaction]]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine ⟨h0, memLp_top_of_bound hm.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hv _), ?_⟩
  apply lt_of_le_of_lt _ (show (1:ℝ≥0∞) < ⊤ from ENNReal.one_lt_top)
  refine iSup_le fun s => ?_
  change ENNReal.ofReal s.val * volume {x | s.val < |v x|} ^ ((1:ℝ)/2) ≤ 1
  by_cases he : s.val ≤ 1
  · have hq : volume {x | s.val < |v x|} ≤ 1 := by
      have ha : {x | s.val < |v x|} ⊆ Icc (0:ℝ) 1 := by
        intro x hx
        by_contra hl
        change s.val < |v x| at hx
        rw [hs x hl, abs_zero] at hx
        exact (not_lt_of_ge s.property.le) hx
      simpa [Real.volume_Icc] using measure_mono (μ:=volume) ha
    exact mul_le_one' (by simpa using ENNReal.ofReal_le_ofReal he)
      (by simpa using ENNReal.rpow_le_rpow hq (show (0:ℝ) ≤ 1/2 by norm_num))
  · have ha : {x | s.val < |v x|} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => he (lt_of_lt_of_le hx (hv x)).le
    rw [ha,measure_empty,ENNReal.zero_rpow_of_pos (by norm_num),mul_zero]
    exact zero_le

theorem seed_norm : 1 ≤ eLpNorm seed ⊤ volume := by
  by_contra! h
  have he := lt_trans h ENNReal.one_lt_top
  have hx := pointwise seed_smooth.continuous ENNReal.toReal_nonneg
    (by rw [ENNReal.ofReal_toReal he.ne]) 1
  rw [show seed 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl,abs_one] at hx
  have hi := (ENNReal.toReal_lt_toReal he.ne ENNReal.one_ne_top).mpr h
  rw [ENNReal.toReal_one] at hi
  exact not_lt_of_ge hx hi

theorem seed_bound (n : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ x, |iteratedDeriv n seed x| ≤ M := by
  have hc := seed_smooth.continuous_iteratedDeriv n (by exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨max 1 B, lt_max_of_lt_left zero_lt_one, fun x => ?_⟩
  by_cases h : x ∈ Icc (0:ℝ) 1
  · simpa only [Real.norm_eq_abs] using (hB x h).trans (le_max_right 1 B)
  simp only [mem_Icc, not_and_or,not_le] at h
  apply le_trans _ (le_max_left 1 B)
  rcases h with h|h
  · have he : seed =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    simp
  · have he : seed =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split <;> simp

/- 9. Bounded spatial derivatives of all orders -/

abbrev RFun := ℝ → ℝ

def Bd (f : RFun) (M : ℝ) : Prop := ∀ x, |f x| ≤ M

structure Reg (f : RFun) : Prop where
  sm : ContDiff ℝ ∞ f
  bd : ∀ n, ∃ M, Bd (iteratedDeriv n f) M

theorem Reg.every {f : RFun} (h : Reg f) (n : ℕ) {x : ℝ} : ContDiffAt ℝ n f x :=
  h.sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem Reg.diff {f : RFun} (h : Reg f) (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n f) :=
  h.sm.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))

theorem Reg.dx {f : RFun} (h : Reg f) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (h.diff n x).hasDerivAt

theorem Reg.der {f : RFun} (h : Reg f) : Reg (deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp h.sm).2,fun n => ?_⟩
  rw [← iteratedDeriv_succ']
  exact h.bd _

theorem Reg.jet {f : RFun} (h : Reg f) (n : ℕ) : Reg (iteratedDeriv n f) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.der

theorem Reg.b {f : RFun} (h : Reg f) : ∃ M, Bd f M := by simpa using h.bd 0

theorem Reg.add {f g : RFun} (hf : Reg f) (hg : Reg g) : Reg (fun x => f x + g x) := by
  refine ⟨hf.sm.add hg.sm, fun n => ?_⟩
  obtain ⟨B,hB⟩ := hf.bd n
  obtain ⟨A,hA⟩ := hg.bd n
  refine ⟨B+A, fun x => ?_⟩
  rw [iteratedDeriv_fun_add (hf.every n) (hg.every n)]
  exact (abs_add_le _ _).trans (add_le_add (hB x) (hA x))

theorem Reg.sub {f g : RFun} (hf : Reg f) (hg : Reg g) : Reg (fun x => f x - g x) := by
  refine ⟨hf.sm.sub hg.sm, fun n => ?_⟩
  obtain ⟨B,hB⟩ := hf.bd n
  obtain ⟨A,hA⟩ := hg.bd n
  refine ⟨B+A, fun x => ?_⟩
  rw [iteratedDeriv_fun_sub (hf.every n) (hg.every n)]
  exact (abs_sub _ _).trans (add_le_add (hB x) (hA x))

theorem Reg.scale {f : RFun} (hf : Reg f) (a : ℝ) : Reg (fun x => a*f x) := by
  refine ⟨contDiff_const.mul hf.sm, fun n => ?_⟩
  obtain ⟨B,hB⟩ := hf.bd n
  refine ⟨|a| * B, fun x => ?_⟩
  rw [iteratedDeriv_const_mul a (hf.every n),abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

theorem Reg.shift {f : RFun} (hf : Reg f) (a : ℝ) : Reg (fun x => f (x-a)) := by
  refine ⟨hf.sm.comp (contDiff_id.sub contDiff_const), fun n => ?_⟩
  obtain ⟨B,hB⟩ := hf.bd n
  refine ⟨B, ?_⟩
  rw [iteratedDeriv_comp_sub_const]
  exact fun x => hB _

theorem Reg.mul {f g : RFun} (hf : Reg f) (hg : Reg g) : Reg (fun x => f x*g x) := by
  refine ⟨hf.sm.mul hg.sm, fun n => ?_⟩
  choose B hB using hf.bd
  choose A hA using hg.bd
  refine ⟨∑ i ∈ Finset.range (n+1), |(n.choose i : ℝ)| * B i * A (n-i),fun x => ?_⟩
  rw [iteratedDeriv_fun_mul (hf.every n) (hg.every n)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB i _) (abs_nonneg _)) (hA _ _)
    (abs_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hB i x)))

theorem seed_reg : Reg seed :=
  ⟨seed_smooth,fun n => (seed_bound n).imp fun _ h => h.2⟩

/- 10. Backward differences and their derivative bounds -/

def back (h : ℝ) (f : RFun) (x : ℝ) := h⁻¹ * (f x - f (x-h))

theorem Reg.backD {f : RFun} (hf : Reg f) (h : ℝ) : Reg (back h f) :=
  (hf.sub (hf.shift h)).scale _

theorem jet_back {f : RFun} (hf : Reg f) (h : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (back h f) x = back h (iteratedDeriv n f) x := by
  unfold back
  rw [iteratedDeriv_const_mul _ ((hf.sub (hf.shift h)).every n),
    iteratedDeriv_fun_sub (hf.every n) ((hf.shift h).every n), iteratedDeriv_comp_sub_const]

theorem lip {f : RFun} {M : ℝ} (hf : Differentiable ℝ f) (hM : Bd (deriv f) M)
    (x y : ℝ) : |f y - f x| ≤ M * |y - x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f:=f) (fun z _ => hf z) (fun z _ => by rw [Real.norm_eq_abs]; exact hM z)
      (mem_univ x) (mem_univ y)

theorem back_mvt {f : RFun} (hf : Differentiable ℝ f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ∃ z ∈ Ioo (x-h) x, back h f x = deriv f z := by
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope f (show x-h<x by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  refine ⟨z,hz,?_⟩
  rw [he, sub_sub_cancel, div_eq_inv_mul]
  rfl

theorem back_bound {f : RFun} {M : ℝ} (hf : Differentiable ℝ f) {h : ℝ} (hh : 0 < h)
    (hM : Bd (deriv f) M) : Bd (back h f) M := by
  intro x
  obtain ⟨z,_,he⟩ := back_mvt hf hh x
  rw [he]
  exact hM z

theorem tail_bound {f : RFun} {M : ℝ} (hM : Bd f M) (x y : ℝ) :
    |symm f x y| ≤ 4*M := by
  have ha := abs_le.mp (hM (x+y))
  have hb := abs_le.mp (hM (x-y))
  have hc := abs_le.mp (hM x)
  unfold symm
  rw [abs_le]
  constructor <;> linarith

theorem quad_bound {f : RFun} {M : ℝ} (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) (hM : Bd (deriv (deriv f)) M)
    (x : ℝ) {y : ℝ} (hy : 0 < y) : |symm f x y| ≤ (2*M)*y^2 := by
  obtain ⟨p,hp,ep⟩ := exists_deriv_eq_slope f (show x < x+y by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  obtain ⟨q,hq,eq⟩ := exists_deriv_eq_slope f (show x-y < x by linarith)
    hf.continuous.continuousOn hf.differentiableOn
  rw [add_sub_cancel_left, eq_div_iff hy.ne'] at ep
  rw [sub_sub_cancel, eq_div_iff hy.ne'] at eq
  have he : symm f x y = (deriv f p - deriv f q)*y := by
    unfold symm
    linarith
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hx : |p-q| ≤ 2*y := by rw [abs_le]; constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
  rw [he,abs_mul,abs_of_pos hy]
  apply le_trans (mul_le_mul_of_nonneg_right ((lip hd hM q p).trans
    (mul_le_mul_of_nonneg_left hx hm)) hy.le)
  exact le_of_eq (by ring)

/- 11. Truncated symmetric integrals with bounds independent of the cutoff -/

def major (B M y : ℝ) := min ((2*M) * (y^2 * ker y)) ((4*B) * ker y)

theorem major_i {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    IntegrableOn (major B M) (Ioi 0) := by
  apply ker_Integrable (M:=2*M) (N:=4*B)
  · apply Measurable.aestronglyMeasurable
    unfold major ker
    fun_prop
  · intro y hy
    have hp := ker_pos hy
    rw [abs_of_nonneg (by unfold major; positivity)]
    exact min_le_left _ _
  · intro y hy
    have hp := ker_pos hy
    rw [abs_of_nonneg (by unfold major; positivity)]
    exact min_le_right _ _

theorem Reg.d {f : RFun} (hf : Reg f) : Differentiable ℝ f :=
  hf.sm.differentiable (by simp)

theorem Bd.nn {f : RFun} {M : ℝ} (h : Bd f M) : 0 ≤ M := (abs_nonneg _).trans (h 0)

theorem maj {f : RFun} {B M : ℝ} (h : Reg f)
    (hB : Bd f B) (hM : Bd (deriv (deriv f)) M) (x y : ℝ) (hy : 0 < y) :
    ‖symm f x y * ker y‖ ≤ major B M y := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (ker_pos hy)]
  unfold major
  rw [← mul_assoc]
  exact le_min (mul_le_mul_of_nonneg_right (quad_bound h.d h.der.d hM x hy) (ker_pos hy).le)
    (mul_le_mul_of_nonneg_right (tail_bound hB x y) (ker_pos hy).le)

theorem Reg.di {f : RFun} (hf : Reg f) (x : ℝ) :
    IntegrableOn (fun y => symm f x y * ker y) (Ioi 0) := by
  obtain ⟨B,hB⟩ := hf.b
  obtain ⟨M,hM⟩ := hf.der.der.b
  apply (major_i hB.nn hM.nn).integrable.mono'
  · have hc := hf.sm.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold symm ker
    unfold RFun at f
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using maj hf hB hM x y hy

def cut (a : ℝ) (f : RFun) (x : ℝ) := ∫ y in Ioi a, symm f x y * ker y

theorem Reg.ci {f : RFun} (hf : Reg f) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    IntegrableOn (fun y => symm f x y * ker y) (Ioi a) :=
  (hf.di x).mono_set (Ioi_subset_Ioi ha)

def dBound (B M : ℝ) := ∫ y in Ioi (0:ℝ), major B M y

theorem cut_b {a : ℝ} (ha : 0 ≤ a) {f : RFun} {B M : ℝ} (h : Reg f)
    (hB : Bd f B) (hM : Bd (deriv (deriv f)) M) :
    Bd (cut a f) (dBound B M) := by
  intro x
  have hi := major_i hB.nn hM.nn
  rw [← Real.norm_eq_abs]
  apply le_trans _ (setIntegral_mono_set hi _ (Eventually.of_forall (Ioi_subset_Ioi ha)))
  · apply norm_integral_le_of_norm_le (hi.mono_set (Ioi_subset_Ioi ha))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using maj h hB hM x y (ha.trans_lt hy)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (norm_nonneg _).trans (maj h hB hM x y hy)

theorem cut_dx {a : ℝ} (ha : 0 ≤ a) {f : RFun} (h : Reg f) (x : ℝ) :
    HasDerivAt (cut a f) (cut a (deriv f) x) x := by
  obtain ⟨B,hB⟩ := h.der.b
  obtain ⟨M,hM⟩ := h.der.der.der.b
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x y => symm f x y * ker y) (F':=fun x y => symm (deriv f) x y * ker y)
    (μ:=volume.restrict (Ioi a)) (x₀:=x) (s:=univ) (bound:=major B M)
    univ_mem (Eventually.of_forall fun z => (h.ci ha z).aestronglyMeasurable)
    (h.ci ha x) (h.der.ci ha x).aestronglyMeasurable ?_
    ((major_i hB.nn hM.nn).mono_set (Ioi_subset_Ioi ha)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact fun z _ => maj h.der hB hM z y (ha.trans_lt hy)
  · refine Eventually.of_forall fun y z _ => ?_
    exact ((((h.d (z+y)).hasDerivAt.comp_add_const z y).add
      ((h.d (z-y)).hasDerivAt.comp_sub_const z y)).sub
      ((h.d z).hasDerivAt.const_mul 2)).mul_const _

theorem cut_jet {a : ℝ} (ha : 0 ≤ a) {f : RFun} (h : Reg f) (n : ℕ) :
    iteratedDeriv n (cut a f) = cut a (iteratedDeriv n f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (cut_dx ha (h.jet n) x).deriv

theorem cut_sm {a : ℝ} (ha : 0 ≤ a) {f : RFun} (h : Reg f) (n : ℕ) :
    ContDiff ℝ n (cut a f) := by
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun x => (cut_dx ha h x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (cut_dx ha h x).differentiableAt, fun h' => ?_, ?_⟩
    · simp at h'
    · rw [show deriv (cut a f) = cut a (deriv f) from funext fun x => (cut_dx ha h x).deriv]
      exact ih h.der

theorem Reg.cutD {a : ℝ} (ha : 0 ≤ a) {f : RFun} (h : Reg f) : Reg (cut a f) := by
  refine ⟨contDiff_iff_forall_nat_le.mpr fun n _ => cut_sm ha h n,fun n => ?_⟩
  rw [cut_jet ha h]
  obtain ⟨B,hB⟩ := h.bd n
  obtain ⟨M,hM⟩ := (h.jet n).der.der.b
  exact ⟨_,cut_b ha (h.jet n) hB hM⟩

/- 12. A positive explicit time step for the upwind approximation -/

def mass (h : ℝ) := ∫ y in Ioi h, ker y

def dt (h : ℝ) := (1 + 2*h⁻¹ + 2*den⁻¹*mass h)⁻¹

def rhs (h : ℝ) (f : RFun) (x : ℝ) := den⁻¹ * cut h f x - f x * back h f x

def step (h : ℝ) (f : RFun) (x : ℝ) := f x + dt h * rhs h f x

def liftStep (h : ℝ) (f g : RFun) (σ x : ℝ) :=
  g x + dt h * (den⁻¹ * cut h g x - f x * back h g x - σ*g x)

theorem mass_pos {h : ℝ} (hh : 0 < h) : 0 < mass h := by
  unfold mass
  rw [ker_int hh]
  positivity

theorem dt_pos {h : ℝ} (hh : 0 < h) : 0 < dt h := by
  have hm := mass_pos hh
  have hd := den_pos
  unfold dt
  positivity

theorem dt_le {h : ℝ} (hh : 0 < h) : dt h ≤ h := by
  have hm := mass_pos hh
  have hd := den_pos
  calc
    _ ≤ (h⁻¹)⁻¹ := by
      unfold dt
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      have hf : 0 < den⁻¹ * mass h := by positivity
      linarith [inv_pos.mpr hh]
    _ = _ := inv_inv _

theorem cfl {h : ℝ} (hh : 0 < h) {p σ : ℝ}
    (hp : p ≤ 1) (hs : σ ≤ h⁻¹) :
    0 ≤ 1 - dt h*(2*den⁻¹*mass h + p*h⁻¹ + σ) := by
  have hm := mass_pos hh
  have hd := den_pos
  unfold dt
  apply sub_nonneg.mpr
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hp (inv_pos.mpr hh).le]

theorem cut_sandwich {g : RFun} {L U h : ℝ} (hg : Reg g) (hh : 0 < h)
    (hb : ∀ x, L ≤ g x ∧ g x ≤ U) (x : ℝ) :
    2*(L-g x)*mass h ≤ cut h g x ∧ cut h g x ≤ 2*(U-g x)*mass h := by
  unfold cut mass
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · apply setIntegral_mono_on ((ker_tail hh).integrable.const_mul _) (hg.ci hh.le x) measurableSet_Ioi
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (ker_pos (hh.trans hy)).le
    unfold symm
    linarith only [(hb (x+y)).1,(hb (x-y)).1]
  · apply setIntegral_mono_on (hg.ci hh.le x) ((ker_tail hh).integrable.const_mul _) measurableSet_Ioi
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (ker_pos (hh.trans hy)).le
    unfold symm
    linarith only [(hb (x+y)).2,(hb (x-y)).2]

theorem lift_sandwich {h : ℝ} (hh : 0 < h) {f g : RFun} {σ L U : ℝ}
    (hg : Reg g) (hb : ∀ x, L ≤ g x ∧ g x ≤ U)
    (x : ℝ) (hf : 0 ≤ f x ∧ f x ≤ 1) (hs : σ ≤ h⁻¹) :
    L - dt h*σ*L ≤ liftStep h f g σ x ∧ liftStep h f g σ x ≤ U - dt h*σ*U := by
  have hd := dt_pos hh
  have hi := den_pos
  have hq : 0 < dt h * den⁻¹ := by positivity
  have hp : 0 ≤ dt h * f x * h⁻¹ :=
    mul_nonneg (mul_nonneg hd.le hf.1) (inv_pos.mpr hh).le
  have ht := cfl hh hf.2 hs
  obtain ⟨hl,hu⟩ := cut_sandwich hg hh hb x
  unfold liftStep back
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hq.le,
      mul_le_mul_of_nonneg_left (hb x).1 ht, mul_le_mul_of_nonneg_left (hb (x-h)).1 hp]
  · linarith only [mul_le_mul_of_nonneg_left hu hq.le,
      mul_le_mul_of_nonneg_left (hb x).2 ht, mul_le_mul_of_nonneg_left (hb (x-h)).2 hp]

/- 13. Invariance of the range and a uniform bound on the nonnegative slope -/

theorem Reg.rhsD {f : RFun} (hf : Reg f) {h : ℝ} (hh : 0 < h) : Reg (rhs h f) :=
  ((hf.cutD hh.le).scale den⁻¹).sub (hf.mul (hf.backD h))

theorem Reg.stepD {f : RFun} (hf : Reg f) {h : ℝ} (hh : 0 < h) : Reg (step h f) :=
  hf.add ((hf.rhsD hh).scale (dt h))

theorem step_jet {f : RFun} (hf : Reg f) {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (step h f) x =
      iteratedDeriv n f x + dt h * iteratedDeriv n (rhs h f) x := by
  unfold step
  rw [iteratedDeriv_fun_add (hf.every n) (((hf.rhsD hh).scale _).every n),
    iteratedDeriv_const_mul _ ((hf.rhsD hh).every n)]

theorem rhs_jet {f : RFun} (hf : Reg f) {h : ℝ} (hh : 0 < h) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (rhs h f) x =
      den⁻¹ * cut h (iteratedDeriv n f) x -
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*iteratedDeriv i f x *
        back h (iteratedDeriv (n-i) f) x := by
  unfold rhs
  rw [iteratedDeriv_fun_sub (((hf.cutD hh.le).scale _).every n)
    ((hf.mul (hf.backD h)).every n), iteratedDeriv_const_mul _ ((hf.cutD hh.le).every n),
    cut_jet hh.le hf, iteratedDeriv_fun_mul (hf.every n) ((hf.backD h).every n)]
  simp_rw [jet_back hf]

def range01 (f : RFun) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem back_pos {f : RFun} (hf : Monotone f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ back h f x :=
  mul_nonneg (inv_pos.mpr hh).le (sub_nonneg.mpr (hf (by linarith : x-h ≤ x)))

theorem back_le {f : RFun} (hf : range01 f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    back h f x ≤ h⁻¹ := by
  unfold back
  exact mul_le_of_le_one_right (inv_pos.mpr hh).le (by linarith [(hf x).2,(hf (x-h)).1])

theorem step_range {f : RFun} (hf : Reg f) (hb : range01 f) {h : ℝ}
    (hh : 0 < h) : range01 (step h f) := by
  intro x
  have he := lift_sandwich hh (f:=f) hf hb x (hb x) (σ:=0) (inv_pos.mpr hh).le
  simpa [liftStep,step,rhs] using he

theorem step_one {f : RFun} (hf : Reg f) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    deriv (step h f) x = liftStep h f (deriv f) (back h f x) x := by
  have he := step_jet hf hh 1 x
  rw [rhs_jet hf hh] at he
  simp only [iteratedDeriv_one,Finset.sum_range_succ,Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_self, Nat.cast_one, one_mul, zero_add, Nat.sub_self, Nat.sub_zero, iteratedDeriv_zero] at he
  rw [he]
  unfold liftStep
  ring

theorem slope_step {f : RFun} (hf : Reg f) (hb : range01 f) {M : ℝ}
    (hM : ∀ x, 0 ≤ deriv f x ∧ deriv f x ≤ M) {h : ℝ} (hh : 0 < h) :
    ∀ x, 0 ≤ deriv (step h f) x ∧ deriv (step h f) x ≤ M := by
  intro x
  have hm := monotone_of_deriv_nonneg hf.d (fun z => (hM z).1)
  have hp := back_pos hm hh x
  have h0 := (hM x).1.trans (hM x).2
  obtain ⟨hl,hu⟩ := lift_sandwich hh (f:=f) hf.der hM x (hb x) (back_le hb hh x)
  rw [step_one hf hh]
  exact ⟨by simpa using hl, hu.trans (sub_le_self _ (mul_nonneg
    (mul_nonneg (dt_pos hh).le hp) h0))⟩

def state (h : ℝ) : ℕ → RFun
  | 0 => seed
  | n+1 => step h (state h n)

theorem state_reg {h : ℝ} (hh : 0 < h) (n : ℕ) : Reg (state h n) := by
  induction n with
  | zero => exact seed_reg
  | succ n ih => exact ih.stepD hh

theorem state_range {h : ℝ} (hh : 0 < h) (n : ℕ) : range01 (state h n) := by
  induction n with
  | zero => exact seed_val
  | succ n ih => exact step_range (state_reg hh n) ih hh

theorem state_one {M : ℝ} (hM : Bd (deriv seed) M) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∀ x, 0 ≤ deriv (state h n) x ∧ deriv (state h n) x ≤ M := by
  induction n with
  | zero =>
    exact fun x => ⟨Real.smoothTransition.monotone.deriv_nonneg,(le_abs_self _).trans (hM x)⟩
  | succ n ih => exact slope_step (state_reg hh n) (state_range hh n) ih hh

/- 14. Higher spatial derivatives by a discrete Gronwall estimate -/

def comb (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((n+1).choose (i+1) : ℝ)

theorem comb_nn (n : ℕ) : 0 ≤ comb n :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

def err (h : ℝ) (f : RFun) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, ((n+1).choose (i+1):ℝ) * iteratedDeriv (i+1) f x *
    back h (iteratedDeriv (n-i) f) x

theorem split_step {h : ℝ} (hh : 0 < h) {f : RFun} (hf : Reg f) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n+1) (step h f) x =
    liftStep h f (iteratedDeriv (n+1) f) 0 x -
       dt h * (iteratedDeriv (n+1) f x * back h f x + err h f n x) := by
  rw [step_jet hf hh, rhs_jet hf hh, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self,Nat.choose_zero_right,Nat.sub_self,Nat.sub_zero, Nat.add_sub_add_right,
    iteratedDeriv_zero, Nat.cast_one,one_mul]
  unfold liftStep err
  ring

theorem err_bound {h : ℝ} (hh : 0 < h) {f : RFun} (hf : Reg f) (n : ℕ)
    {B M : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ j ≤ n, Bd (iteratedDeriv j f) B) (hhi : Bd (iteratedDeriv (n+1) f) M)
    (x : ℝ) : |err h f n x| ≤ comb n * B * (M+B) := by
  unfold err comb
  rw [Finset.sum_mul, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  replace hi := Finset.mem_range.mp hi
  rw [abs_mul,abs_mul,Nat.abs_cast]
  have hh₁ := hlo (i+1) hi
  have hm : Bd (deriv (iteratedDeriv (n-i) f)) (M+B) := by
    rw [← iteratedDeriv_succ]
    intro y
    by_cases he : n-i+1 = n+1
    · rw [he]
      exact (hhi y).trans (le_add_of_nonneg_right hB)
    · exact (hlo _ (by omega) y).trans (le_add_of_nonneg_left hhi.nn)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hh₁ x) (Nat.cast_nonneg _))
    (back_bound (hf.diff _) hh hm x) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)

theorem high_step {h : ℝ} (hh : 0 < h) {f : RFun} (hf : Reg f) (hr : range01 f) (n : ℕ)
    {B M : ℝ} (hB : 0 ≤ B)
    (hlo : ∀ j ≤ n, Bd (iteratedDeriv j f) B) (hhi : Bd (iteratedDeriv (n+1) f) M)
    (hd : Bd (deriv f) B) :
    Bd (iteratedDeriv (n+1) (step h f)) (M + dt h * ((1 + comb n)*B*(M+B))) := by
  intro x
  rw [split_step hh hf]
  have hs := lift_sandwich hh (f:=f) (hf.jet _) (fun z => abs_le.mp (hhi z))
    x (hr x) (σ:=0) (inv_pos.mpr hh).le
  simp only [mul_zero,zero_mul,sub_zero] at hs
  apply (abs_sub _ _).trans
  apply add_le_add (abs_le.mpr hs)
  rw [abs_mul,abs_of_pos (dt_pos hh)]
  apply mul_le_mul_of_nonneg_left _ (dt_pos hh).le
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply le_trans (add_le_add (mul_le_mul (hhi x) (back_bound hf.d hh hd x)
    (abs_nonneg _) hhi.nn) (err_bound hh hf n hB hlo hhi x))
  nlinarith [sq_nonneg B]

def span (h : ℝ) (n : ℕ) : ℝ := n * dt h

theorem span_zero (h : ℝ) : span h 0 = 0 := by simp [span]
theorem span_next (h : ℝ) (n : ℕ) : span h (n+1) = span h n + dt h := by
  simp [span,add_mul]
theorem span_nn {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 ≤ span h n :=
  mul_nonneg (Nat.cast_nonneg _) (dt_pos hh).le

theorem state_bounded (T : ℝ) (n : ℕ) : ∃ B : ℝ, 0 < B ∧
    ∀ (h : ℝ), 0 < h → ∀ m, span h m ≤ T →
      ∀ i ≤ n, Bd (iteratedDeriv i (state h m)) B := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,fun h hh m _ i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi, iteratedDeriv_zero]
    intro x
    rw [abs_of_nonneg (state_range hh m x).1]
    exact (state_range hh m x).2
  | succ n ih =>
    obtain ⟨B,hB,hlo⟩ := ih
    obtain ⟨L,hL,hL'⟩ := seed_bound 1
    rw [iteratedDeriv_one] at hL'
    obtain ⟨A,hA,hA'⟩ := seed_bound (n+1)
    let P := B+L
    have hp : 0 < P := add_pos hB hL
    let K := (1 + comb n)*P
    have hk : 0 ≤ K := mul_nonneg (add_nonneg zero_le_one (comb_nn n)) hp.le
    let U := fun t => (A+P)*Real.exp (K*t) - P
    refine ⟨max B (U T), lt_max_of_lt_left hB, ?_⟩
    intro h hh m hm i hi
    by_cases he : i ≤ n
    · exact fun x => (hlo h hh m hm i he x).trans (le_max_left _ _)
    rw [show i = n+1 by omega]
    have hx : Bd (iteratedDeriv (n+1) (state h m)) (U (span h m)) := by
      clear hi he
      induction m with
      | zero =>
        rw [span_zero]
        simpa [U,state,Bd] using hA'
      | succ m ih =>
        rw [span_next] at hm
        have he := dt_pos hh
        have hm' : span h m ≤ T := by linarith
        have hb : ∀ j ≤ n, Bd (iteratedDeriv j (state h m)) P :=
          fun j hj x => (hlo h hh m hm' j hj x).trans (le_add_of_nonneg_right hL.le)
        have hd : Bd (deriv (state h m)) P := by
          intro x
          obtain ⟨hu,hw⟩ := state_one (M:=L) hL' hh m x
          rw [abs_of_nonneg hu]
          exact hw.trans (le_add_of_nonneg_left hB.le)
        have hh' := high_step hh (state_reg hh m) (state_range hh m) n hp.le hb (ih hm') hd
        intro x
        rw [state, span_next]
        apply le_trans (hh' x)
        have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (K*dt h))
          (show 0 ≤ (A+P)*Real.exp (K*span h m) by positivity)
        change U (span h m) + dt h * (K*(U (span h m)+P)) ≤ U (span h m+dt h)
        dsimp [U]
        rw [mul_add K (span h m), Real.exp_add]
        linarith only [ha]
    intro x
    apply le_trans (hx x)
    apply le_trans _ (le_max_right _ _)
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hk)) (by positivity : 0 ≤ A+P)) le_rfl

/- 15. Space and time moduli for the step functions -/

def tick (h t : ℝ) := ⌊t / dt h⌋₊

def approx (h : ℝ) (i : ℕ) (t : ℝ) : RFun := iteratedDeriv i (state h (tick h t))

def inc (h : ℝ) (i : ℕ) (t : ℝ) : RFun := iteratedDeriv i (rhs h (state h (tick h t)))

theorem span_mono {h : ℝ} (hh : 0 < h) : Monotone (span h) :=
  fun _ _ he => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (dt_pos hh).le

theorem tick_mono {h : ℝ} (hh : 0 < h) : Monotone (tick h) :=
  fun _ _ he => Nat.floor_mono (div_le_div_of_nonneg_right he (dt_pos hh).le)

theorem time_floor {h : ℝ} (hh : 0 < h) (t : ℝ) :
    span h (tick h t) ≤ max t 0 ∧ max t 0 ≤ span h (tick h t) + h := by
  have hd := dt_pos hh
  constructor
  · by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
    · rw [max_eq_right (le_of_not_ge ht),tick,Nat.floor_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ht) hd.le),span_zero]
  · apply max_le _ (add_nonneg (span_nn hh _) hh.le)
    apply le_trans _ (add_le_add_right (dt_le hh) _)
    have he := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/dt h))
    rw [add_mul,one_mul] at he
    exact he.le

theorem jet_B (T : ℝ) (i : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ h, 0 < h → ∀ t ≤ T, Bd (approx h i t) B := by
  obtain ⟨B,hB,hb⟩ := state_bounded (max T 0) i
  exact ⟨B,hB,fun h hh t ht => hb h hh _ ((time_floor hh t).1.trans
    (max_le_max ht le_rfl)) i le_rfl⟩

theorem jet_der {f : RFun} (k : ℕ) :
    deriv (iteratedDeriv k f) = iteratedDeriv (k+1) f := iteratedDeriv_succ.symm

theorem rhs_B (T : ℝ) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → ∀ m,
    span h m ≤ T → Bd (iteratedDeriv n (rhs h (state h m))) K := by
  obtain ⟨B,hB,hb⟩ := state_bounded T (n+2)
  let L := ∑ i ∈ Finset.range (n+1), ((n.choose i):ℝ) * B * B
  refine ⟨|den⁻¹| * |dBound B B| + L, ?_, ?_⟩
  · have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  intro h hh m hm x
  have H := state_reg hh m
  have H' := hb h hh m hm
  rw [rhs_jet H hh]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply le_trans _ (le_abs_self _)
    exact cut_b hh.le (H.jet n) (H' _ (by omega))
      (by rw [jet_der,jet_der]; exact H' _ (by omega)) x
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    replace hi := Finset.mem_range.mp hi
    rw [abs_mul,abs_mul,Nat.abs_cast]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (H' i (by omega) x) (Nat.cast_nonneg _))
      (back_bound (H.diff (n-i)) hh (by rw [jet_der]; exact H' _ (by omega)) x)
      (abs_nonneg _) (by positivity)

theorem inc_B (T : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → ∀ t ≤ T, Bd (inc h n t) K := by
  obtain ⟨K,hK,hb⟩ := rhs_B (max T 0) n
  exact ⟨K,hK,fun h hh t ht => hb h hh _ ((time_floor hh t).1.trans
    (max_le_max ht le_rfl))⟩

theorem block {h : ℝ} (hh : 0 < h) (x : ℝ) (i p q : ℕ) (hpq : p ≤ q)
    {K : ℝ} (hb : ∀ m, p ≤ m → m < q → |iteratedDeriv i (rhs h (state h m)) x| ≤ K) :
    |iteratedDeriv i (state h q) x - iteratedDeriv i (state h p) x| ≤
      K * (span h q - span h p) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have he := ih (fun m a b => hb _ a (Nat.lt_succ_of_lt b))
    rw [state,step_jet (state_reg hh q) hh,span_next]
    have hi := (abs_le.mp (hb q hpq (Nat.lt_succ_self _)))
    have h₁ := mul_le_mul_of_nonneg_left hi.1 (dt_pos hh).le
    have h₂ := mul_le_mul_of_nonneg_left hi.2 (dt_pos hh).le
    rw [abs_le] at he ⊢
    constructor <;> linarith

theorem time_modulus (T : ℝ) (i : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h, 0 < h → ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      |approx h i s x - approx h i t x| ≤ K * (|s-t|+h) := by
  obtain ⟨K,hK,hb⟩ := rhs_B (max T 0) i
  refine ⟨K,hK,?_⟩
  intro h hh s hs t ht x
  wlog he : t ≤ s generalizing s t
  · rw [abs_sub_comm,abs_sub_comm s t]
    exact this t ht s hs (le_of_not_ge he)
  apply (block hh x i _ _ (tick_mono hh he) (K:=K) ?_).trans
  · apply mul_le_mul_of_nonneg_left _ hK
    have hl : max s 0 ≤ max t 0 + |s-t| := by
      apply max_le
      · linarith [le_max_left t 0,le_abs_self (s-t)]
      · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
    linarith [(time_floor hh s).1,(time_floor hh t).2]
  · intro m _ hm
    exact hb h hh m (((span_mono hh) hm.le).trans
      ((time_floor hh s).1.trans (max_le_max hs le_rfl))) x

theorem approx_dx {h : ℝ} (hh : 0 < h) (i : ℕ) (t x : ℝ) :
    HasDerivAt (approx h i t) (approx h (i+1) t x) x :=
  (state_reg hh _).dx _ _

theorem space_modulus (T : ℝ) (i : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ h, 0 < h → ∀ t ≤ T, ∀ x y,
      |approx h i t x - approx h i t y| ≤ B * |x-y| := by
  obtain ⟨B,hB,hb⟩ := jet_B T (i+1)
  refine ⟨B,hB,fun h hh t ht x y => ?_⟩
  exact lip (fun z => (approx_dx hh i t z).differentiableAt)
    (f:=approx h i t) (M:=B) (by
      intro z
      rw [(approx_dx hh i t z).deriv]
      exact hb h hh t ht z) y x

/- 16. A common subsequence for every spatial derivative -/

structure Lims (a : ℕ → ℝ) (v : ℕ → ℝ → RFun) : Prop where
  pos : ∀ n, 0 < a n
  small : Tendsto a atTop (𝓝 0)
  lim : ∀ i t x, Tendsto (fun n => approx (a n) i t x) atTop (𝓝 (v i t x))

theorem diagonal :
    ∃ (a : ℕ → ℝ) (w : ℕ × ℚ × ℚ → ℝ), (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ i (t x : ℚ), Tendsto (fun n => approx (a n) i t x) atTop (𝓝 (w (i,t,x))) := by
  let h : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < h n := by dsimp [h]; positivity
  let F : ℕ → ℕ × ℚ × ℚ → ℝ := fun n p => approx (h n) p.1 p.2.1 p.2.2
  choose B hB hb using jet_B
  let s : ℕ × ℚ × ℚ → Set ℝ := fun p =>
    Icc (-B p.2.1 p.1) (B p.2.1 p.1)
  have hc : IsCompact {f : ℕ × ℚ × ℚ → ℝ | ∀ i, f i ∈ s i} :=
    isCompact_pi_infinite (s:=s) (fun _ => isCompact_Icc)
  have he : ∀ n, F n ∈ {f : ℕ × ℚ × ℚ → ℝ | ∀ i, f i ∈ s i} :=
    fun n p => abs_le.mp (hb _ _ _ (hp n) _ le_rfl _)
  obtain ⟨w,_,φ,hφ,hw⟩ := hc.tendsto_subseq he
  refine ⟨h ∘ φ, w, (fun _ => hp _), ?_, fun i t x => tendsto_pi_nhds.mp hw (i,t,x)⟩
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hφ.tendsto_atTop

theorem approx_mod (T : ℝ) (i : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h, 0 < h → ∀ s ≤ T, ∀ t ≤ T, ∀ x y,
      |approx h i s x - approx h i t y| ≤ K * (|s-t|+h+|x-y|) := by
  obtain ⟨A,hA,h₁⟩ := time_modulus T i
  obtain ⟨B,hB,h₂⟩ := space_modulus T i
  refine ⟨A+B,by positivity,?_⟩
  intro h hh s hs t ht x y
  apply (abs_sub_le _ (approx h i t x) _).trans
  apply (add_le_add (h₁ h hh s hs t ht x) (h₂ h hh t ht x y)).trans
  nlinarith [mul_nonneg hA (abs_nonneg (x-y)), mul_nonneg hB.le
    (add_nonneg (abs_nonneg (s-t)) hh.le)]

theorem get_limit : ∃ a v, Lims a v := by
  obtain ⟨a,w,hp,ha,hw⟩ := diagonal
  have all (i : ℕ) (t x : ℝ) : CauchySeq (fun n => approx (a n) i t x) := by
    obtain ⟨K,hK,h⟩ := approx_mod (t+1) i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := min 1 (ε / (12*K))
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨s,hs⟩ := Rat.denseRange_cast.exists_dist_lt t hd
    obtain ⟨y,hy⟩ := Rat.denseRange_cast.exists_dist_lt x hd
    rw [Real.dist_eq] at hs hy
    have hs' : (s:ℝ) ≤ t+1 := by linarith [abs_le.mp hs.le,min_le_left 1 (ε/(12*K))]
    have hδ : 12*K*δ ≤ ε := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hn : ∀ᶠ n in atTop, |approx (a n) i t x - w (i,s,y)| < ε/2 := by
      filter_upwards [ha.eventually (gt_mem_nhds hd),
        (Metric.tendsto_nhds.mp (hw i s y) (ε/4) (by positivity))] with n hn hq
      rw [Real.dist_eq] at hq
      have ha' : a n < δ := hn
      have hb := h _ (hp n) t (by linarith) s hs' x y
      apply (abs_sub_le _ (approx (a n) i s y) _).trans_lt
      linarith only [hq,hb,hδ,mul_lt_mul_of_pos_left hs hK,mul_lt_mul_of_pos_left hy hK,
        mul_lt_mul_of_pos_left ha' hK]
    obtain ⟨N,hN⟩ := eventually_atTop.1 hn
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    apply (abs_sub_le _ (w (i,s,y)) _).trans_lt
    rw [abs_sub_comm (w (i,s,y))]
    linarith [hN m hm,hN n hn]
  choose v hv using fun i t x => cauchySeq_tendsto_of_complete (all i t x)
  exact ⟨a,v,hp,ha,hv⟩

/- 17. Identification of the spatial derivatives and the trace at zero -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}

theorem Lims.range (V : Lims a v) (t : ℝ) : range01 (v 0 t) := by
  intro x
  refine ⟨ge_of_tendsto (V.lim 0 t x) ?_, le_of_tendsto (V.lim 0 t x) ?_⟩
  · exact Eventually.of_forall fun n => by
      simp only [approx, iteratedDeriv_zero]
      exact (state_range (V.pos n) _ _).1
  · exact Eventually.of_forall fun n => by
      simp only [approx, iteratedDeriv_zero]
      exact (state_range (V.pos n) _ _).2

theorem Lims.zero (V : Lims a v) : v 0 0 = seed := by
  funext x
  apply tendsto_nhds_unique (V.lim 0 0 x)
  simp [approx, tick, state]

theorem Lims.bd (V : Lims a v) (i : ℕ) (T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≤ T, Bd (v i t) B := by
  obtain ⟨B,hB,h⟩ := jet_B T i
  exact ⟨B,hB,fun t ht x => le_of_tendsto (V.lim i t x).abs
    (Eventually.of_forall fun n => h _ (V.pos n) t ht x)⟩

theorem Lims.modulus (V : Lims a v) (T : ℝ) (i : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s ≤ T, ∀ t ≤ T, ∀ x y,
      |v i s x - v i t y| ≤ K * (|s-t|+|x-y|) := by
  obtain ⟨K,hK,h⟩ := approx_mod T i
  refine ⟨K,hK,fun s hs t ht x y => ?_⟩
  have hc := le_of_tendsto_of_tendsto' ((V.lim i s x).sub (V.lim i t y)).abs
    (((tendsto_const_nhds (x:=|s-t|)).add V.small).add_const |x-y| |>.const_mul K)
    (fun n => h _ (V.pos n) s hs t ht x y)
  simpa using hc

theorem Lims.to_lim (V : Lims a v) (i : ℕ)
    {ι : Type} {l : Filter ι} {p : ι → ℕ} {r q : ι → ℝ} {t x : ℝ}
    (hn : Tendsto p l atTop) (ht : Tendsto r l (𝓝 t)) (hx : Tendsto q l (𝓝 x)) :
    Tendsto (fun j => approx (a (p j)) i (r j) (q j)) l (𝓝 (v i t x)) := by
  obtain ⟨K,_,h⟩ := approx_mod (t+1) i
  apply ((V.lim i t x).comp hn).congr_dist
  have hw := ((((tendsto_const_nhds (x:=t)).sub ht).abs.add
    (V.small.comp hn)).add ((tendsto_const_nhds (x:=x)).sub hx).abs).const_mul K
  simp only [sub_self, abs_zero, zero_add,mul_zero] at hw
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hw
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : t < t+1))] with j hj
  rw [Real.dist_eq]
  exact h _ (V.pos (p j)) t (by linarith) _ (le_of_lt hj) x (q j)

theorem Lims.cont (V : Lims a v) (i : ℕ) : Continuous (Function.uncurry (v i)) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨K,_,h⟩ := V.modulus (t+1) i
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto Prod.fst (𝓝 (t,x)) (𝓝 t) := continuousAt_fst
  have hx : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuousAt_snd
  have hw := ((ht.sub_const t).abs.add (hx.sub_const x).abs).const_mul K
  simp only [sub_self, abs_zero, zero_add,mul_zero] at hw
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hw
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : t < t+1))] with z hz
  rw [Real.norm_eq_abs]
  exact h z.1 (le_of_lt hz) t (by linarith) z.2 x

theorem Lims.dx (V : Lims a v) (i : ℕ) (t x : ℝ) : HasDerivAt (v i t) (v (i+1) t x) x := by
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (l:=atTop)
    (f:=fun n => approx (a n) i t) (f':=fun n => approx (a n) (i+1) t)
    isOpen_univ _ (Eventually.of_forall fun n z _ => approx_dx (V.pos n) i t z)
    (fun y _ => V.lim i t y) (mem_univ x)
  rw [tendstoLocallyUniformlyOn_univ,tendstoLocallyUniformly_iff_forall_tendsto]
  intro y
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  have hc : Continuous (v (i+1) t) :=
    (V.cont (i+1)).comp (continuous_const.prodMk continuous_id)
  have hu := (hc.tendsto y).comp (tendsto_snd (f:=atTop (α:=ℕ)))
  have hw := hu.dist (V.to_lim (i+1) tendsto_fst (tendsto_const_nhds (x:=t)) tendsto_snd)
  rw [dist_self] at hw
  exact hw

end

/- 18. Convergence of the backward differences and the singular integrals -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}

theorem Lims.der (V : Lims a v) (i : ℕ) (t : ℝ) : deriv (v i t) = v (i+1) t :=
  funext fun x => (V.dx i t x).deriv

theorem Lims.jet (V : Lims a v) (i : ℕ) (t : ℝ) : iteratedDeriv i (v 0 t) = v i t := by
  induction i with
  | zero => exact iteratedDeriv_zero
  | succ i ih => rw [iteratedDeriv_succ,ih,V.der]

theorem Lims.sm (V : Lims a v) (n i : ℕ) (t : ℝ) : ContDiff ℝ n (v i t) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun x => (V.dx i t x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,V.der]
    exact ⟨fun z => (V.dx i t z).differentiableAt,fun he => by simp at he,ih _⟩

theorem Lims.reg (V : Lims a v) (t : ℝ) (i : ℕ) : Reg (v i t) := by
  rw [← V.jet i t]
  apply Reg.jet
  refine ⟨contDiff_iff_forall_nat_le.mpr (fun n _ => V.sm n 0 t),fun n => ?_⟩
  obtain ⟨B,_,hB⟩ := V.bd n t
  rw [V.jet]
  exact ⟨B,hB t le_rfl⟩

theorem Lims.back_lim (V : Lims a v) (i : ℕ) (t x : ℝ) :
    Tendsto (fun n => back (a n) (approx (a n) i t) x) atTop (𝓝 (v (i+1) t x)) := by
  choose z hz he using fun n => back_mvt
    (show Differentiable ℝ (approx (a n) i t) from fun y => (approx_dx (V.pos n) i t y).differentiableAt)
    (V.pos n) x
  have ht : Tendsto z atTop (𝓝 x) := by
    have hs := (tendsto_const_nhds (x:=x)).sub V.small
    rw [sub_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs tendsto_const_nhds
      (fun n => (hz n).1.le) (fun n => (hz n).2.le)
  apply (V.to_lim (i+1) tendsto_id tendsto_const_nhds ht).congr'
  exact Eventually.of_forall fun n =>
    ((approx_dx (V.pos n) i t (z n)).deriv.symm.trans (he n).symm)

theorem Lims.cut_lim (V : Lims a v) (i : ℕ) (t x : ℝ) :
    Tendsto (fun n => cut (a n) (approx (a n) i t) x) atTop (𝓝 (D (v i t) x)) := by
  let f := fun n => approx (a n) i t
  let G := fun n y => symm (f n) x y * ker y
  let F := fun n => (Ioi (a n)).indicator (G n)
  have hr (n : ℕ) : Reg (f n) := (state_reg (V.pos n) _).jet _
  obtain ⟨B,hB,hb⟩ := jet_B t i
  obtain ⟨M,hM,hm⟩ := jet_B t (i+1+1)
  have eq : (fun n => cut (a n) (approx (a n) i t) x) =
      fun n => ∫ y in Ioi (0:ℝ), F n y := by
    funext n
    unfold F
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_self_of_subset_right
      (Ioi_subset_Ioi (V.pos n).le)]
    rfl
  rw [eq]
  unfold D
  apply tendsto_integral_of_dominated_convergence (major B M)
    (fun n => ((hr n).di x).aestronglyMeasurable.indicator measurableSet_Ioi)
    (major_i hB.le hM.le)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hh : Bd (deriv (deriv (f n))) M := by
      unfold f approx
      rw [jet_der,jet_der]
      exact hm _ (V.pos n) _ le_rfl
    have he := maj (hr n) (hb _ (V.pos n) _ le_rfl) hh x y hy
    by_cases h : y ∈ Ioi (a n)
    · rw [indicator_of_mem h]
      exact he
    · rw [indicator_of_notMem h,norm_zero]
      exact (norm_nonneg _).trans he
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have he := (((V.lim i t (x+y)).add (V.lim i t (x-y))).sub
      ((V.lim i t x).const_mul 2)).mul_const (ker y)
    apply he.congr'
    filter_upwards [V.small.eventually (gt_mem_nhds hy)] with n hn
    exact (indicator_of_mem (show y ∈ Ioi (a n) from hn) (G n)).symm

end

/- 19. Integration of the time increments and passage to the limit -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}

def eqn (v : ℕ → ℝ → RFun) (i : ℕ) (t x : ℝ) :=
  den⁻¹ * D (v i t) x -
    ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) * v j t x * v (i-j+1) t x

theorem Lims.inc_lim (V : Lims a v) (i : ℕ) (t x : ℝ) :
    Tendsto (fun n => inc (a n) i t x) atTop (𝓝 (eqn v i t x)) := by
  have hs := tendsto_finsetSum
    (f:=fun j n => (i.choose j:ℝ)*approx (a n) j t x*back (a n) (approx (a n) (i-j) t) x)
    (a:=fun j => (i.choose j:ℝ) * v j t x * v (i-j+1) t x)
    (Finset.range (i+1)) fun j _ =>
      ((V.lim j t x).const_mul _).mul (V.back_lim (i-j) t x)
  apply (((V.cut_lim i t x).const_mul den⁻¹).sub hs).congr'
  exact Eventually.of_forall fun n =>
    (rhs_jet (state_reg (V.pos n) (tick (a n) t)) (V.pos n) i x).symm

theorem inc_meas (h : ℝ) (i : ℕ) (x : ℝ) : Measurable (fun t => inc h i t x) :=
  (measurable_of_countable (fun m => iteratedDeriv i (rhs h (state h m)) x)).comp
    (Measurable.nat_floor (measurable_id.div_const (dt h)))

theorem inc_int {h : ℝ} (hh : 0 < h) (i : ℕ) (x b c : ℝ) :
    IntegrableOn (fun t => inc h i t x) (Ico b c) := by
  obtain ⟨B,_,hb⟩ := inc_B c i
  apply Integrable.mono' (g:=fun _ => B) (integrableOn_const (measure_Ico_lt_top.ne))
    (inc_meas h i x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact (Real.norm_eq_abs _).trans_le (hb h hh t ht.2.le x)

theorem inc_sum {h : ℝ} (hh : 0 < h) (i : ℕ) (x : ℝ) (m : ℕ) :
    (∫ s in Ico (0:ℝ) (span h m), inc h i s x) =
      iteratedDeriv i (state h m) x - iteratedDeriv i seed x := by
  induction m with
  | zero => simp [state,span_zero]
  | succ m ih =>
    have hle := span_mono hh (Nat.le_succ m)
    have he : EqOn (fun s => inc h i s x)
        (fun _ => iteratedDeriv i (rhs h (state h m)) x)
        (Ico (span h m) (span h (m+1))) := by
      intro s hs
      have ht : tick h s = m := by
        apply (Nat.floor_eq_iff (div_nonneg ((span_nn hh m).trans hs.1) (dt_pos hh).le)).mpr
        exact ⟨(le_div_iff₀ (dt_pos hh)).mpr hs.1,
          (div_lt_iff₀ (dt_pos hh)).mpr (by simpa [span] using hs.2)⟩
      dsimp [inc]
      rw [ht]
    rw [← Ico_union_Ico_eq_Ico (span_nn hh m) hle,setIntegral_union
      (Ico_disjoint_Ico.mpr ((min_le_left _ _).trans (le_max_right _ _))) measurableSet_Ico
      (inc_int hh i x _ _) (inc_int hh i x _ _),ih,setIntegral_congr_fun measurableSet_Ico he,
      setIntegral_const, Real.volume_real_Ico_of_le hle,smul_eq_mul,span_next,state,
      step_jet (state_reg hh m) hh]
    ring

theorem Lims.time_integral (V : Lims a v) (i : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (∫ s in (0:ℝ)..t, eqn v i s x) = v i t x - iteratedDeriv i seed x := by
  let J := fun n => Ico (0:ℝ) (span (a n) (tick (a n) t))
  let F := fun n => (J n).indicator (fun s => inc (a n) i s x)
  obtain ⟨B,hB,hb⟩ := inc_B t i
  have hlim : Tendsto (fun n => ∫ s in Ico (0:ℝ) t, F n s) atTop
      (𝓝 (∫ s in Ico (0:ℝ) t, eqn v i s x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((inc_meas (a n) i x).aestronglyMeasurable.indicator measurableSet_Ico))
      (integrableOn_const measure_Ico_lt_top.ne)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      by_cases hj : s ∈ J n
      · change ‖F n s‖ ≤ B
        unfold F
        rw [indicator_of_mem hj,Real.norm_eq_abs]
        exact hb _ (V.pos n) s hs.2.le x
      · change ‖F n s‖ ≤ B
        unfold F
        rw [indicator_of_notMem hj,norm_zero]
        exact hB
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      apply (V.inc_lim i s x).congr'
      filter_upwards [V.small.eventually (gt_mem_nhds (sub_pos.mpr hs.2))] with n hn
      have hf := (time_floor (V.pos n) t).2
      rw [max_eq_left ht] at hf
      exact (indicator_of_mem (show s ∈ J n from ⟨hs.1,by linarith⟩) (fun u => inc (a n) i u x)).symm
  rw [intervalIntegral.integral_of_le ht,← integral_Ico_eq_integral_Ioc]
  apply tendsto_nhds_unique hlim
  apply ((V.lim i t x).sub_const (iteratedDeriv i seed x)).congr'
  filter_upwards with n
  have he := (time_floor (V.pos n) t).1
  rw [max_eq_left ht] at he
  unfold F J
  rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right
    (Ico_subset_Ico le_rfl he), inc_sum (V.pos n)]
  rfl

end

/- 20. Uniform bounds and joint continuity for expressions in the spatial derivatives -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}

/- The algebra generated by the spatial derivatives of the limit and the
   symmetric integral operator is closed under differentiation in both variables. -/
inductive FieldExpr (v : ℕ → ℝ → RFun) : (ℝ → RFun) → Prop
  | base (i : ℕ) : FieldExpr v (v i)
  | const (c : ℝ) : FieldExpr v (fun _ _ => c)
  | add {f g} : FieldExpr v f → FieldExpr v g → FieldExpr v (fun t x => f t x + g t x)
  | sub {f g} : FieldExpr v f → FieldExpr v g → FieldExpr v (fun t x => f t x - g t x)
  | mul {f g} : FieldExpr v f → FieldExpr v g → FieldExpr v (fun t x => f t x * g t x)
  | op {f} : FieldExpr v f → FieldExpr v (fun t => D (f t))

variable {f g : ℝ → RFun}

theorem FieldExpr.reg (h : FieldExpr v f) (V : Lims a v) (t : ℝ) : Reg (f t) := by
  induction h with
  | base i => exact V.reg t i
  | const c =>
    refine ⟨contDiff_const,fun n => ⟨|c|,fun x => ?_⟩⟩
    rw [iteratedDeriv_const]
    split <;> simp
  | add _ _ hu hw => exact hu.add hw
  | sub _ _ hu hw => exact hu.sub hw
  | mul _ _ hu hw => exact hu.mul hw
  | op _ hu => exact hu.cutD (le_refl 0)

theorem Lims.spatial (V : Lims a v) (i n : ℕ) (t : ℝ) :
    iteratedDeriv n (v i t) = v (i+n) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih,V.der, Nat.add_assoc]

theorem FieldExpr.bound (h : FieldExpr v f) (V : Lims a v) (T : ℝ) (n : ℕ) :
    ∃ B, ∀ t ≤ T, Bd (iteratedDeriv n (f t)) B := by
  induction h generalizing n with
  | base i =>
    obtain ⟨B,_,hb⟩ := V.bd (i+n) T
    exact ⟨B,fun t ht => by rw [V.spatial]; exact hb t ht⟩
  | const c =>
    refine ⟨|c|, fun t _ x => ?_⟩
    rw [iteratedDeriv_const]
    split <;> simp
  | add hu hw iu iw =>
    obtain ⟨B,hB⟩ := iu n
    obtain ⟨A,hA⟩ := iw n
    refine ⟨B+A,fun t ht x => ?_⟩
    rw [iteratedDeriv_fun_add ((hu.reg V t).every n) ((hw.reg V t).every n)]
    exact (abs_add_le _ _).trans (add_le_add (hB t ht x) (hA t ht x))
  | sub hu hw iu iw =>
    obtain ⟨B,hB⟩ := iu n
    obtain ⟨A,hA⟩ := iw n
    refine ⟨B+A,fun t ht x => ?_⟩
    rw [iteratedDeriv_fun_sub ((hu.reg V t).every n) ((hw.reg V t).every n)]
    exact (abs_sub _ _).trans (add_le_add (hB t ht x) (hA t ht x))
  | mul hu hw iu iw =>
    choose B hB using iu
    choose A hA using iw
    refine ⟨∑ i ∈ Finset.range (n+1), |(n.choose i : ℝ)| * B i * A (n-i),fun t ht x => ?_⟩
    rw [iteratedDeriv_fun_mul ((hu.reg V t).every n) ((hw.reg V t).every n)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB i t ht x) (abs_nonneg _))
      (hA _ t ht _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (hB i t ht).nn)
  | @op u hu iu =>
    obtain ⟨B,hB⟩ := iu n
    obtain ⟨M,hM⟩ := iu (n+1+1)
    refine ⟨dBound B M,fun t ht => ?_⟩
    change Bd (iteratedDeriv n (cut 0 (u t))) _
    rw [cut_jet le_rfl (hu.reg V t)]
    exact cut_b le_rfl ((hu.reg V t).jet n) (hB t ht) (by rw [jet_der,jet_der]; exact hM t ht)

theorem FieldExpr.low (h : FieldExpr v f) (V : Lims a v) (T : ℝ) :
    ∃ B M : ℝ, (∀ t ≤ T, Bd (f t) B) ∧ (∀ t ≤ T, Bd (deriv (deriv (f t))) M) := by
  obtain ⟨B,hB⟩ := h.bound V T 0
  obtain ⟨M,hM⟩ := h.bound V T 2
  refine ⟨B,M,?_,?_⟩
  · simpa using hB
  · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hM

theorem FieldExpr.cont (h : FieldExpr v f) (V : Lims a v) :
    Continuous (Function.uncurry f) := by
  induction h with
  | base i => exact V.cont i
  | const c => exact continuous_const
  | add _ _ hu hw => exact hu.add hw
  | sub _ _ hu hw => exact hu.sub hw
  | mul _ _ hu hw => exact hu.mul hw
  | @op u hu iu =>
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨B,M,hB,hM⟩ := hu.low V (z.1+1)
    refine tendsto_integral_filter_of_dominated_convergence
      (F:=fun p : ℝ × ℝ => fun y => symm (u p.1) p.2 y * ker y)
      (f:=fun y => symm (u z.1) z.2 y * ker y) (μ:=volume.restrict (Ioi 0))
      (major B M) (Eventually.of_forall fun p => ((hu.reg V p.1).di p.2).aestronglyMeasurable)
      ?_ (major_i (hB _ le_rfl).nn (hM _ le_rfl).nn) ?_
    · filter_upwards [continuous_fst.continuousAt.eventually
        (gt_mem_nhds (show z.1 < z.1 + 1 by linarith))] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact maj (hu.reg V p.1) (hB _ hp.le) (hM _ hp.le) p.2 y hy
    · refine Eventually.of_forall fun y => ?_
      have hp : Continuous (fun p : ℝ × ℝ => u p.1 (p.2+y)) :=
        iu.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      have hm : Continuous (fun p : ℝ × ℝ => u p.1 (p.2-y)) :=
        iu.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
      exact (((hp.add hm).sub (continuous_const.mul iu)).mul continuous_const).continuousAt

end

/- 21. Closure under both space and time derivatives -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}
variable {f g : ℝ → RFun}

theorem field_sum (F : ℕ → ℝ → RFun) (h : ∀ i, FieldExpr v (F i)) (m : ℕ) :
    FieldExpr v (fun t x => ∑ i ∈ Finset.range m, F i t x) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact FieldExpr.const 0
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (h m)

theorem field_eqn (v : ℕ → ℝ → RFun) (i : ℕ) : FieldExpr v (eqn v i) := by
  unfold eqn
  exact ((FieldExpr.const den⁻¹).mul (FieldExpr.base i).op).sub
    (field_sum (fun j t x => (i.choose j : ℝ) * v j t x * v (i-j+1) t x)
      (fun j => ((FieldExpr.const _).mul (.base j)).mul (.base _)) _)

theorem Lims.time_deriv (V : Lims a v) (i : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => v i s x) (eqn v i t x) t := by
  have hc : Continuous (fun s => eqn v i s x) :=
    ((field_eqn v i).cont V).comp (continuous_id.prodMk continuous_const)
  apply ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).add_const
    (iteratedDeriv i seed x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [V.time_integral i hs.le x,sub_add_cancel]

theorem FieldExpr.space_closed (h : FieldExpr v f) (V : Lims a v) :
    ∃ g, FieldExpr v g ∧ ∀ t x, HasDerivAt (f t) (g t x) x := by
  induction h with
  | base i => exact ⟨_,.base (i+1),V.dx i⟩
  | const c => exact ⟨_,.const 0,fun t x => hasDerivAt_const x c⟩
  | add _ _ iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,hc.add he,fun t x => (hd t x).add (hf t x)⟩
  | sub _ _ iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,hc.sub he,fun t x => (hd t x).sub (hf t x)⟩
  | mul hu hw iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,(hc.mul hw).add (hu.mul he),fun t x => (hd t x).mul (hf t x)⟩
  | @op u hu iu =>
    obtain ⟨w,hc,hd⟩ := iu
    refine ⟨_,hc.op,fun t x => ?_⟩
    have he : deriv (u t) = w t := funext fun y => (hd t y).deriv
    rw [← he]
    exact cut_dx le_rfl (hu.reg V t) x

theorem FieldExpr.time_closed (h : FieldExpr v f) (V : Lims a v) :
    ∃ g, FieldExpr v g ∧ ∀ t > 0, ∀ x, HasDerivAt (fun s => f s x) (g t x) t := by
  induction h with
  | base i => exact ⟨_,field_eqn v i,fun _ ht => V.time_deriv i ht⟩
  | const c => exact ⟨_,.const 0,fun t _ _ => hasDerivAt_const t c⟩
  | add _ _ iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,hc.add he,fun t ht x => (hd t ht x).add (hf t ht x)⟩
  | sub _ _ iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,hc.sub he,fun t ht x => (hd t ht x).sub (hf t ht x)⟩
  | mul hu hw iu iw =>
    obtain ⟨_,hc,hd⟩ := iu
    obtain ⟨_,he,hf⟩ := iw
    exact ⟨_,(hc.mul hw).add (hu.mul he),fun t ht x => (hd t ht x).mul (hf t ht x)⟩
  | @op u hu iu =>
    obtain ⟨w,hc,hd⟩ := iu
    refine ⟨_,hc.op,fun t ht x => ?_⟩
    obtain ⟨B,M,hB,hM⟩ := hc.low V (t+1)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=fun s y => symm (u s) x y * ker y) (F':=fun s y => symm (w s) x y * ker y)
      (μ:=volume.restrict (Ioi 0)) (x₀:=t) (s:=Ioo 0 (t+1)) (bound:=major B M)
      (Ioo_mem_nhds ht (by linarith))
      (Eventually.of_forall fun s => ((hu.reg V s).di x).aestronglyMeasurable)
      ((hu.reg V t).di x) ((hc.reg V t).di x).aestronglyMeasurable ?_
      (major_i (hB _ le_rfl).nn (hM _ le_rfl).nn) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact fun s hs => maj (hc.reg V s) (hB s hs.2.le) (hM s hs.2.le) x y hy
    · refine Eventually.of_forall fun y s hs => ?_
      exact ((((hd s hs.1 (x+y)).add (hd s hs.1 (x-y))).sub
        ((hd s hs.1 x).const_mul 2))).mul_const _

end

/- 22. Joint smoothness and uniform bounds on the full derivatives -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}
variable {f g : ℝ → RFun}

def region : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

theorem region_open : IsOpen region := isOpen_Ioi.prod isOpen_univ

abbrev Grad := ℝ × ℝ →L[ℝ] ℝ

def dirT : ℝ →L[ℝ] Grad :=
  ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)

def dirX : ℝ →L[ℝ] Grad :=
  ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem FieldExpr.full (h : FieldExpr v f) (V : Lims a v) :
    ∃ g w, FieldExpr v g ∧ FieldExpr v w ∧
    ∀ z ∈ region, HasFDerivAt (Function.uncurry f)
      ((dirT ∘ Function.uncurry g + dirX ∘ Function.uncurry w) z) z := by
  obtain ⟨g,hg,hd⟩ := h.time_closed V
  obtain ⟨w,hw,he⟩ := h.space_closed V
  refine ⟨g,w,hg,hw,fun z hz => ?_⟩
  have hp : HasStrictFDerivAt (Function.uncurry f)
      ((ContinuousLinearMap.toSpanSingleton ℝ (g z.1 z.2)).coprod
       (ContinuousLinearMap.toSpanSingleton ℝ (w z.1 z.2))) z := by
    apply hasStrictFDerivAt_uncurry_coprod
      (f₁:=fun t x => ContinuousLinearMap.toSpanSingleton ℝ (g t x))
      (f₂:=fun t x => ContinuousLinearMap.toSpanSingleton ℝ (w t x))
    · filter_upwards [region_open.mem_nhds hz] with p hpos
      exact (hd _ hpos.1 _).hasFDerivAt
    · exact Eventually.of_forall fun p => (he p.1 p.2).hasFDerivAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ)).continuous.comp
        (hg.cont V)).continuousAt
    · exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ)).continuous.comp
        (hw.cont V)).continuousAt
  convert hp.hasFDerivAt using 1
  apply ContinuousLinearMap.ext
  intro p
  change g z.1 z.2 * p.1 + w z.1 z.2 * p.2 = p.1 * g z.1 z.2 + p.2 * w z.1 z.2
  ring

theorem FieldExpr.uniform (h : FieldExpr v f) (V : Lims a v) (n : ℕ) (T : ℝ) :
    ContDiffOn ℝ n (Function.uncurry f) region ∧
    ∃ B, ∀ z ∈ region, z.1 ≤ T → ‖iteratedFDeriv ℝ n (Function.uncurry f) z‖ ≤ B := by
  induction n generalizing f with
  | zero =>
    obtain ⟨B,_,hb,_⟩ := h.low V T
    refine ⟨by rw [Nat.cast_zero,contDiffOn_zero]; exact (h.cont V).continuousOn,
      B,fun z hz ht => ?_⟩
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact hb _ ht _
  | succ n ih =>
    obtain ⟨u,w,hu,hw,hf⟩ := h.full V
    obtain ⟨cu,B,hB⟩ := ih hu
    obtain ⟨cw,M,hM⟩ := ih hw
    have du := dirT.contDiff.comp_contDiffOn cu
    have dw := dirX.contDiff.comp_contDiffOn cw
    constructor
    · rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen region_open]
      exact ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,
        fun ha => by simp at ha,(du.add dw).congr (fun z hz => (hf z hz).fderiv)⟩
    · refine ⟨‖dirT‖ * B + ‖dirX‖ * M,fun z hz ht => ?_⟩
      have hmem := region_open.mem_nhds hz
      have he : fderiv ℝ (Function.uncurry f) =ᶠ[𝓝 z]
          dirT ∘ Function.uncurry u + dirX ∘ Function.uncurry w :=
        Eventually.mono hmem fun p hp => (hf p hp).fderiv
      rw [← norm_iteratedFDeriv_fderiv, (he.iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds,
          iteratedFDeriv_add_apply (du.contDiffAt hmem) (dw.contDiffAt hmem),
          dirT.iteratedFDeriv_comp_left (cu.contDiffAt hmem) le_rfl,
          dirX.iteratedFDeriv_comp_left (cw.contDiffAt hmem) le_rfl]
      exact (norm_add_le _ _).trans (add_le_add
        ((dirT.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_left (hB z hz ht) (norm_nonneg _)))
        ((dirX.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_left (hM z hz ht) (norm_nonneg _))))

end

/- 23. Verification of all the solution requirements -/

section

variable {a : ℕ → ℝ} {v : ℕ → ℝ → RFun}

theorem Lims.flow (V : Lims a v) : Flow (v 0) := by
  refine ⟨(V.cont 0).continuousOn,fun t _ x => (V.range t x).1,
    fun t _ => (V.reg t 0).d,fun t _ => (V.reg t 0).di,fun t ht x => ?_⟩
  have he := V.time_deriv 0 ht x
  simpa [eqn,V.der,div_eq_mul_inv,mul_comm] using he

theorem Lims.maximal (V : Lims a v) (t : ℝ) :
    eLpNorm (v 0 t) ⊤ volume ≤ eLpNorm seed ⊤ volume := by
  apply le_trans _ seed_norm
  have h : ∀ᵐ x ∂volume, ‖v 0 t x‖ ≤ 1 :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (V.range t x).1]
      exact (V.range t x).2
  simpa using eLpNorm_le_of_ae_bound (p:=⊤) h

theorem Lims.trace (V : Lims a v) (R : ℝ) (r : ℝ≥0∞) :
    Tendsto (fun t => eLpNorm (fun x => v 0 t x - seed x) r
      (volume.restrict (Icc (-R) R))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := volume.restrict (Icc (-R) R)
  obtain ⟨K,_,hK⟩ := V.modulus 1 0
  have hfin : μ univ ^ r.toReal⁻¹ ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    rw [show μ univ = volume (Icc (-R) R) by simp [μ]]
    exact measure_Icc_lt_top.ne
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (K * |t|)) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_id (α:=ℝ) (x:=𝓝 0)).abs.const_mul K)
  have h := ENNReal.Tendsto.const_mul hlim (Or.inr hfin)
  rw [mul_zero] at h
  apply tendsto_nhdsWithin_of_tendsto_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [gt_mem_nhds (zero_lt_one (α:=ℝ))] with t ht
  apply eLpNorm_le_of_ae_bound
  filter_upwards with x
  simpa [V.zero,Real.norm_eq_abs] using hK t ht.le 0 zero_le_one x x

theorem Lims.solution (V : Lims a v) : IsBurgersSolution (3/2) seed (v 0) := by
  have h : FieldExpr v (v 0) := .base 0
  refine ⟨Eventually.of_forall fun x => congrFun V.zero x,
    contDiffOn_iff_forall_nat_le.mpr (fun n _ => (h.uniform V n 0).1),
    fun t _ => V.maximal t,?_,fun R _ r _ _ => V.trace R r,?_⟩
  · intro τ T hτ _ n
    obtain ⟨B,hB⟩ := (h.uniform V n T).2
    exact ⟨B,fun z hz => hB z ⟨hτ.trans_le hz.1,mem_univ _⟩ hz.2⟩
  · intro t ht x
    rw [(V.flow.dt t ht x).deriv,D_eq,neg_div]
    ring

end

end Burgers
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_42125.main) := by
  obtain ⟨a, v, V⟩ := Burgers.get_limit
  exact Burgers.refute Burgers.seed_good V.solution V.flow
