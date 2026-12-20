import OMAStatements.S_mo_277470
import Mathlib
open OMA.S_mo_277470
open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable def mb (n : ℕ) : ℝ := 8 * ((n : ℝ) + 1)
noncomputable def ml (n : ℕ) : ℝ := Real.log (mb n)
noncomputable def mx (n : ℕ) (u : ℝ) : ℝ := Real.exp (ml n * u)
noncomputable def mi (n : ℕ) (u : ℝ) : ℕ := ⌊mx n u⌋₊ - 1
noncomputable def mw (i : ℕ) : ℝ := Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)
noncomputable def mf (n : ℕ) (u : ℝ) : ℝ := ml n / mw (mi n u)
noncomputable def mker (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  mf n z.1 * mf n z.2 * term n (mi n z.1) (mi n z.2)

lemma mb_pos (n : ℕ) : 0 < mb n := by unfold mb; positivity
lemma ml_pos (n : ℕ) : 0 < ml n := by
  apply Real.log_pos
  unfold mb
  have : 0 ≤ (n : ℝ) := by positivity
  linarith

lemma mw_bounds (i : ℕ) :
    1 / ((i : ℝ) + 2) ≤ mw i ∧ mw i ≤ 1 / ((i : ℝ) + 1) := by
  have a : 0 < (i : ℝ) + 1 := by positivity
  have b : 0 < (i : ℝ) + 2 := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos a b)
    rw [Real.log_div a.ne' b.ne'] at h
    unfold mw
    have e : ((i : ℝ) + 1) / ((i : ℝ) + 2) - 1 = -(1 / ((i : ℝ) + 2)) := by
      field_simp
      ring
    linarith [e]
  · have h := Real.log_le_sub_one_of_pos (div_pos b a)
    rw [Real.log_div b.ne' a.ne'] at h
    unfold mw
    have e : ((i : ℝ) + 2) / ((i : ℝ) + 1) - 1 = 1 / ((i : ℝ) + 1) := by
      field_simp
      ring
    linarith [e]

lemma mw_pos (i : ℕ) : 0 < mw i := lt_of_lt_of_le (by positivity) (mw_bounds i).1

lemma mi_bounds (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (mi n u : ℝ) + 1 ≤ mx n u ∧ mx n u < (mi n u : ℝ) + 2 := by
  have hx : 1 ≤ mx n u := Real.one_le_exp (mul_nonneg (ml_pos n).le hu)
  have hn : 1 ≤ ⌊mx n u⌋₊ := (Nat.le_floor_iff (by positivity : 0 ≤ mx n u)).2 (by simpa using hx)
  have he : mi n u + 1 = ⌊mx n u⌋₊ := Nat.sub_add_cancel hn
  have he' : (mi n u : ℝ) + 1 = (⌊mx n u⌋₊ : ℝ) := by exact_mod_cast he
  constructor
  · rw [he']
    exact Nat.floor_le (by positivity)
  · have h := Nat.lt_floor_add_one (mx n u)
    linarith

lemma point_half (i : ℕ) : ((i : ℝ) + 1) / 2 ≤ point i := by
  unfold point
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by positivity)
  rw [Real.log_inv] at h
  norm_num at h
  have h' : Real.log 2 ≤ Real.log ((i : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by
      have : 0 ≤ (i:ℝ) := by positivity
      linarith)
  nlinarith [mul_nonneg (show 0 ≤ (i : ℝ) by positivity) (show 0 ≤ Real.log ((i : ℝ) + 2) - 1 / 2 by linarith)]

lemma point_pos_m (i : ℕ) : 0 < point i := lt_of_lt_of_le (by positivity) (point_half i)

lemma mf_nonneg (n : ℕ) (u : ℝ) : 0 ≤ mf n u :=
  (div_pos (ml_pos n) (mw_pos _)).le

lemma mf_bound (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    mf n u ≤ 2 * ml n * mx n u := by
  have h := (mi_bounds n hu).1
  have hw := (mw_bounds (mi n u)).1
  have hp : 0 < (mi n u : ℝ) + 2 := by positivity
  have hm := (div_le_iff₀ hp).mp hw
  have h₁ : mf n u ≤ ml n * ((mi n u : ℝ) + 2) := by
    apply (div_le_iff₀ (mw_pos _)).2
    nlinarith [mul_nonneg (ml_pos n).le (show 0 ≤ mw (mi n u) * ((mi n u : ℝ) + 2) - 1 by linarith)]
  have h₂ : (mi n u : ℝ) + 2 ≤ 2 * mx n u := by
    have : 0 ≤ (mi n u : ℝ) := by positivity
    linarith
  calc
    _ ≤ _ := h₁
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h₂ (ml_pos n).le]

lemma mf_point (n : ℕ) {u : ℝ} (hu : 0 < u) :
    mf n u / point (mi n u) ≤ 2 / u := by
  let i := mi n u
  have ha : 0 < (i : ℝ) + 1 := by positivity
  have hb : 0 < (i : ℝ) + 2 := by positivity
  have hw := (div_le_iff₀ hb).mp (mw_bounds i).1
  have hw' : 1 / 2 ≤ mw i * ((i : ℝ) + 1) := by nlinarith [mw_pos i]
  have hl : ml n * u ≤ Real.log ((i : ℝ) + 2) :=
    (Real.le_log_iff_exp_le hb).2 (mi_bounds n hu.le).2.le
  have hh : ml n * u ≤ 2 * (mw i * point i) := by
    unfold point
    nlinarith [mul_nonneg (show 0 ≤ Real.log ((i : ℝ) + 2) by linarith [mul_pos (ml_pos n) hu])
      (show 0 ≤ mw i * ((i : ℝ) + 1) - 1 / 2 by linarith)]
  unfold mf
  rw [div_div]
  apply (div_le_div_iff₀ (mul_pos (mw_pos i) (point_pos_m i)) hu).2
  exact hh

noncomputable def ma (n : ℕ) (x : ℝ) : ℝ := (⌊(n : ℝ) / x⌋ : ℝ) / n

lemma ma_bounds {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 ≤ ma n x ∧ ma n x ≤ 1 / x ∧ 1 / x - ma n x ≤ 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have e : (n : ℝ) / x / n = 1 / x := by field_simp
  have hf := Int.floor_le ((n : ℝ) / x)
  have hg := Int.lt_floor_add_one ((n : ℝ) / x)
  have hz : (0 : ℤ) ≤ ⌊(n : ℝ) / x⌋ := Int.floor_nonneg.mpr (by positivity)
  unfold ma
  refine ⟨div_nonneg (by exact_mod_cast hz) hn'.le, ?_, ?_⟩
  · rw [← e]
    exact div_le_div_of_nonneg_right hf hn'.le
  · rw [← e, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le

lemma ma_zero {n : ℕ} {x : ℝ} (h : (n : ℝ) < x) : ma n x = 0 := by
  have hx : 0 < x := lt_of_le_of_lt (by positivity) h
  have hf : ⌊(n : ℝ) / x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by positivity, (div_lt_one hx).2 h⟩
  simp [ma, hf]

lemma mt_bounds {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    |term n i j| ≤ 1 / point i * (1 / point j) ∧ |term n i j| ≤ 5 / (n : ℝ) := by
  have pi := point_pos_m i
  have pj := point_pos_m j
  have hi := ma_bounds hn pi
  have hj := ma_bounds hn pj
  have hij := ma_bounds hn (mul_pos pi pj)
  have e : 1 / (point i * point j) = 1 / point i * (1 / point j) := by ring
  have bi : 1 / point i ≤ 2 := (div_le_iff₀ pi).2 (by linarith [point_half i, show 0 ≤ (i : ℝ) by positivity])
  have bj : 1 / point j ≤ 2 := (div_le_iff₀ pj).2 (by linarith [point_half j, show 0 ≤ (j : ℝ) by positivity])
  by_cases h : i = j
  · subst j
    simp [term, show 0 ≤ (point i)⁻¹ * (point i)⁻¹ by positivity,
      show 0 ≤ 5 / (n : ℝ) by positivity]
  change |(if i = j then 0 else ma n (point i * point j) - ma n (point i) * ma n (point j))| ≤ _ ∧ |(if i = j then 0 else ma n (point i * point j) - ma n (point i) * ma n (point j))| ≤ _
  rw [if_neg h]
  rw [e] at hij
  have hp := mul_le_mul hi.2.1 hj.2.1 hj.1 (by positivity : 0 ≤ 1 / point i)
  have hq : 1 / point i * (1 / point j) - ma n (point i) * ma n (point j) ≤ 4 / (n : ℝ) := by
    have h₁ := mul_le_mul hi.2.2 bj (by positivity : 0 ≤ 1 / point j)
      (by positivity : 0 ≤ 1 / (n : ℝ))
    have h₂ := mul_le_mul hj.2.2 (hi.2.1.trans bi) hi.1
      (by positivity : 0 ≤ 1 / (n : ℝ))
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂]
  constructor
  · exact abs_sub_le_iff.mpr ⟨by linarith [mul_nonneg hi.1 hj.1], by linarith⟩
  · apply abs_sub_le_iff.mpr
    have h₁ := hij.2.1
    have h₂ := hij.2.2
    have h₃ : 0 ≤ (n : ℝ)⁻¹ := by positivity
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ hp hq ⊢
    constructor <;> nlinarith only [h₁, h₂, hp, hq, h₃]

lemma mk_bound_one {n : ℕ} (hn : 0 < n) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |mker n (u,v)| ≤ 4 / (u * v) := by
  unfold mker
  simp only [abs_mul, abs_of_nonneg (mf_nonneg _ _)]
  calc
    _ ≤ (mf n u * mf n v) * (1 / point (mi n u) * (1 / point (mi n v))) :=
      mul_le_mul_of_nonneg_left (mt_bounds hn _ _).1 (mul_nonneg (mf_nonneg _ _) (mf_nonneg _ _))
    _ = (mf n u / point (mi n u)) * (mf n v / point (mi n v)) := by ring
    _ ≤ (2 / u) * (2 / v) :=
      mul_le_mul (mf_point n hu) (mf_point n hv)
        (div_nonneg (mf_nonneg _ _) (point_pos_m _).le) (by positivity)
    _ = _ := by ring

lemma mk_bound_two {n : ℕ} (hn : 0 < n) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |mker n (u,v)| ≤ 320 * (ml n)^2 * Real.exp (-(ml n * (1-u-v))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : mb n / (n : ℝ) ≤ 16 := by
    apply (div_le_iff₀ hn').2
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold mb
    linarith
  unfold mker
  simp only [abs_mul, abs_of_nonneg (mf_nonneg _ _)]
  calc
    _ ≤ (2 * ml n * mx n u) * (2 * ml n * mx n v) * (5 / (n : ℝ)) :=
      mul_le_mul (mul_le_mul (mf_bound n hu) (mf_bound n hv) (mf_nonneg _ _) (by unfold mx; have := ml_pos n; positivity))
        (mt_bounds hn _ _).2 (abs_nonneg _) (by unfold mx; have := ml_pos n; positivity)
    _ = 20 * (ml n)^2 * Real.exp (-(ml n * (1-u-v))) * (mb n / (n : ℝ)) := by
      unfold mx
      rw [show -(ml n * (1-u-v)) = ml n * u + ml n * v - ml n by ring,
        Real.exp_sub, Real.exp_add]
      unfold ml
      rw [Real.exp_log (mb_pos n)]
      field_simp [(mb_pos n).ne']
      <;> ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hb
        (show 0 ≤ 20 * (ml n)^2 * Real.exp (-(ml n * (1-u-v))) by positivity)
      linarith
noncomputable def mm : Measure ℝ := volume.restrict (Ioo 0 1)
noncomputable def md (u v : ℝ) : ℝ := u ^ (-(3:ℝ)/4) * (1-v) ^ (-(1:ℝ)/2)

lemma mdom_order {n : ℕ} (hn : 0 < n) {u v : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) :
    |mker n (u,v)| ≤ 10240 + 10240 * md u v := by
  have ha := mk_bound_one hn hu.1 hv.1
  have hb := mk_bound_two hn hu.1.le hv.1.le
  have hnon : 0 ≤ md u v := mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
  have hex (d : ℝ) (hd : 0 < d) :
      320 * (ml n)^2 * Real.exp (-(ml n * d)) ≤ 640 / d^2 := by
    have hh := Real.quadratic_le_exp_of_nonneg (mul_nonneg (ml_pos n).le hd.le)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hd)).2
    nlinarith only [hh, mul_nonneg (ml_pos n).le hd.le]
  by_cases hv' : v ≤ 1/4
  · have hd : 0 < 1-u-v := by linarith
    have hc := hex _ hd
    have he : 640 / (1-u-v)^2 ≤ 10240 := by
      apply (div_le_iff₀ (sq_pos_of_pos hd)).2
      nlinarith [sq_nonneg (1-u-v-1/2), show 1/2 ≤ 1-u-v by linarith]
    linarith
  have hc : |mker n (u,v)| ≤ 16 / u := by
    refine ha.trans ?_
    apply (div_le_div_iff₀ (mul_pos hu.1 hv.1) hu.1).2
    nlinarith [mul_nonneg hu.1.le (show 0 ≤ v-1/4 by linarith)]
  let d := 1-v
  have hd : 0 < d := by dsimp [d]; linarith [hv.2]
  have hw : u ^ ((3:ℝ)/4) * d ^ ((1:ℝ)/2) ≤ max u (d^2) := by
    have hm : 0 ≤ max u (d^2) := hu.1.le.trans (le_max_left _ _)
    have h₁ := Real.rpow_le_rpow hu.1.le (le_max_left u (d^2)) (show (0:ℝ) ≤ 3/4 by norm_num)
    have h₂ := Real.rpow_le_rpow (sq_nonneg d) (le_max_right u (d^2)) (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le] at h₂
    norm_num at h₂
    calc
      _ ≤ (max u (d^2)) ^ ((3:ℝ)/4) * (max u (d^2)) ^ ((1:ℝ)/4) :=
        mul_le_mul h₁ h₂ (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hm _)
      _ = _ := by rw [← Real.rpow_add (hu.1.trans_le (le_max_left _ _))]; norm_num
  have hi : md u v = (u ^ ((3:ℝ)/4) * d ^ ((1:ℝ)/2))⁻¹ := by
    unfold md
    rw [show -(3:ℝ)/4 = -(3/4) by ring, show -(1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg hu.1.le, Real.rpow_neg hd.le, mul_inv]
  have hpos : 0 < u ^ ((3:ℝ)/4) * d ^ ((1:ℝ)/2) := mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos hd _)
  have hh : |mker n (u,v)| ≤ 10240 / max u (d^2) := by
    rcases le_total (d^2) u with h | h
    · rw [max_eq_left h]
      exact hc.trans (div_le_div_of_nonneg_right (by norm_num) hu.1.le)
    rw [max_eq_right h]
    by_cases hdu : d ≤ 2*u
    · have hdu' : d^2 ≤ 4*u := by
        nlinarith [mul_nonneg hd.le (show 0 ≤ 2*u-d by linarith),
          mul_nonneg hu.1.le (show 0 ≤ 2*u-d by linarith),
          mul_nonneg hu.1.le (show 0 ≤ 1-u by linarith [hu.2])]
      refine hc.trans ((div_le_div_iff₀ hu.1 (sq_pos_of_pos hd)).2 ?_)
      linarith
    · have he : 0 < 1-u-v := by dsimp [d] at hdu; linarith
      refine hb.trans ((hex _ he).trans ((div_le_div_iff₀ (sq_pos_of_pos he) (sq_pos_of_pos hd)).2 ?_))
      have hh' : d ≤ 2*(1-u-v) := by dsimp [d] at *; linarith
      nlinarith [mul_nonneg (show 0 ≤ 2*(1-u-v)-d by linarith)
        (show 0 ≤ 2*(1-u-v)+d by linarith)]
  have he := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 10240 by norm_num) hpos hw
  have he' : 10240 / max u (d^2) ≤ 10240 * md u v := by
    calc
      _ ≤ 10240 / (u ^ ((3:ℝ)/4) * d ^ ((1:ℝ)/2)) := he
      _ = _ := by rw [div_eq_mul_inv, ← hi]
  linarith

lemma mker_symm (n : ℕ) (u v : ℝ) : mker n (u,v) = mker n (v,u) := by
  unfold mker term
  dsimp
  by_cases h : mi n u = mi n v
  · simp [h]
  · have h' : mi n v ≠ mi n u := Ne.symm h
    rw [if_neg h, if_neg h']
    rw [mul_comm (point (mi n v)) (point (mi n u))]
    ring

lemma mi_meas (n : ℕ) : Measurable (mi n) := by
  exact (measurable_of_countable (fun k : ℕ => k - 1)).comp
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).nat_floor)

lemma mker_meas (n : ℕ) : Measurable (mker n) := by
  have hh : Measurable (mf n) := measurable_const.div ((measurable_of_countable mw).comp (mi_meas n))
  exact ((hh.comp measurable_fst).mul (hh.comp measurable_snd)).mul
    ((measurable_of_countable (fun p : ℕ × ℕ => term n p.1 p.2)).comp
      (((mi_meas n).comp measurable_fst).prodMk ((mi_meas n).comp measurable_snd)))

instance : IsFiniteMeasure mm := by unfold mm; infer_instance

noncomputable def mdomb (z : ℝ × ℝ) : ℝ := 10240 + 10240 * md z.1 z.2 + 10240 * md z.2 z.1

lemma mdom_bound {n : ℕ} (hn : 0 < n) :
    ∀ᵐ z ∂mm.prod mm, ‖mker n z‖ ≤ mdomb z := by
  have ha : ∀ᵐ u ∂mm, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (mker_meas n).norm (by unfold mdomb md; fun_prop))).2
  filter_upwards [ha] with u hu
  filter_upwards [ha] with v hv
  rw [Real.norm_eq_abs]
  unfold mdomb
  dsimp
  rcases le_total u v with h | h
  · linarith [mdom_order hn hu hv h, show 0 ≤ md v u from mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)]
  · rw [mker_symm]
    linarith [mdom_order hn hv hu h, show 0 ≤ md u v from mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)]

lemma mdom_int : Integrable mdomb (mm.prod mm) := by
  have h (r : ℝ) (hr : -1 < r) : Integrable (fun x : ℝ => x ^ r) mm := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 1 := intervalIntegral.intervalIntegrable_rpow' hr
    have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).1 hi
    exact hj.mono_set Ioo_subset_Ioc_self
  have h' : Integrable (fun x : ℝ => (1-x) ^ (-(1:ℝ)/2)) mm := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1:ℝ)/2)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hj : IntervalIntegrable (fun x : ℝ => (1-x) ^ (-(1:ℝ)/2)) volume 0 1 := by
      simpa using (hi.comp_sub_left (1:ℝ)).symm
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1)).1 hj).mono_set Ioo_subset_Ioc_self
  have h₁ := h (-(3:ℝ)/4) (by norm_num)
  unfold mdomb md
  have hh : Integrable (fun z : ℝ × ℝ => (z.2 ^ (-(3:ℝ)/4)) * (1-z.1) ^ (-(1:ℝ)/2)) (mm.prod mm) := by
    simpa only [mul_comm] using h'.mul_prod h₁
  exact ((integrable_const (μ := mm.prod mm) (10240:ℝ)).add (Integrable.const_mul (h₁.mul_prod h') 10240)).add (Integrable.const_mul hh 10240)
lemma ml_top : Tendsto ml atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  unfold mb
  exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop |>.const_mul_atTop (by norm_num)

lemma mexp_decay {d : ℝ} (hd : 0 < d) (k : ℕ) :
    Tendsto (fun n => (ml n)^k * Real.exp (-(ml n*d))) atTop (nhds 0) := by
  have ht : Tendsto (fun n => ml n*d) atTop atTop := ml_top.atTop_mul_const hd
  have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp ht).const_mul ((d^k)⁻¹)
  convert hh using 1
  · ext n
    dsimp
    rw [mul_pow]
    field_simp [hd.ne']
  · simp

lemma mlog_ratio {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => Real.log ((mi n u : ℝ)+2) / ml n) atTop (nhds u) := by
  have hh := (tendsto_inv_atTop_zero.comp ml_top)
  have ht : Tendsto (fun n => u + (ml n)⁻¹) atTop (nhds u) := by
    simpa using (tendsto_const_nhds (x := u)).add hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    apply (le_div_iff₀ (ml_pos n)).2
    exact (Real.le_log_iff_exp_le (by positivity)).2 (by simpa [mx,mul_comm] using (mi_bounds n hu).2.le)
  · filter_upwards with n
    have h := Real.log_le_sub_one_of_pos
      (show 0 < ((mi n u : ℝ)+2) / mx n u by unfold mx; positivity)
    rw [Real.log_div (show ((mi n u : ℝ)+2) ≠ 0 by positivity) (show mx n u ≠ 0 from (Real.exp_pos _).ne')] at h
    have hh : ((mi n u : ℝ)+2) / mx n u - 1 ≤ 1 := by
      have ha := (mi_bounds n hu).1
      have hb : 0 ≤ (mi n u : ℝ) := by positivity
      have hc : ((mi n u : ℝ)+2) / mx n u ≤ 2 :=
        (div_le_iff₀ (show 0 < mx n u from Real.exp_pos _)).2 (by linarith)
      linarith
    have he : Real.log (mx n u) = ml n*u := Real.log_exp _
    rw [he] at h
    apply (div_le_iff₀ (ml_pos n)).2
    calc
      _ ≤ ml n * u + 1 := by linarith
      _ = (u + (ml n)⁻¹) * ml n := by rw [add_mul, inv_mul_cancel₀ (ml_pos n).ne', mul_comm u]

lemma mweight_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => mw (mi n u) * ((mi n u : ℝ)+1)) atTop (nhds 1) := by
  have hx : Tendsto (fun n => mx n u) atTop atTop :=
    Real.tendsto_exp_atTop.comp (ml_top.atTop_mul_const hu)
  have hy : Tendsto (fun n => (mi n u : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => (mi_bounds n hu.le).2.le) hx
  have hz : Tendsto (fun n => 1 - (((mi n u : ℝ)+2)⁻¹)) atTop (nhds (1-0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hy)
  rw [sub_zero] at hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds
  · filter_upwards with n
    have hh := mul_le_mul_of_nonneg_right (mw_bounds (mi n u)).1
      (show 0 ≤ (mi n u : ℝ)+1 by positivity)
    convert hh using 1
    field_simp
    ring
  · filter_upwards with n
    simpa only [one_div, inv_mul_cancel₀ (show ((mi n u : ℝ)+1) ≠ 0 by positivity)] using
      mul_le_mul_of_nonneg_right (mw_bounds (mi n u)).2 (show 0 ≤ (mi n u : ℝ)+1 by positivity)

lemma mf_point_limit {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => mf n u / point (mi n u)) atTop (nhds (1/u)) := by
  have hh := (mweight_limit hu).mul (mlog_ratio hu.le)
  have he := (tendsto_const_nhds (x := (1:ℝ))).div hh (show 1*u ≠ 0 by positivity)
  simp only [one_mul] at he
  convert he using 1
  ext n
  simp only [Pi.div_apply]
  unfold mf point
  field_simp [(ml_pos n).ne', (mw_pos _).ne',
    (Real.log_pos (show (1:ℝ) < (mi n u : ℝ) + 2 by
      have : 0 ≤ (mi n u : ℝ) := by positivity
      linarith)).ne']

lemma mf_floor_limit {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => mf n u * ma n (point (mi n u))) atTop (nhds (1/u)) := by
  have hh := mexp_decay (show 0 < 1-u by linarith [hu.2]) 1
  have hh' : Tendsto (fun n => 32 * (ml n)^1 * Real.exp (-(ml n*(1-u)))) atTop (nhds 0) := by
    simpa [mul_assoc] using hh.const_mul 32
  have he : Tendsto (fun n => mf n u / point (mi n u) -
    32 * (ml n)^1 * Real.exp (-(ml n*(1-u)))) atTop (nhds (1/u)) := by
    simpa using (mf_point_limit hu.1).sub hh'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he (mf_point_limit hu.1)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hN : mb n / (n : ℝ) ≤ 16 := by
      apply (div_le_iff₀ hn').2
      have h : (1:ℝ) ≤ n := by exact_mod_cast hn
      unfold mb
      linarith
    have heq : mx n u = Real.exp (-(ml n*(1-u))) * mb n := by
      rw [show -(ml n*(1-u)) = ml n*u-ml n by ring, Real.exp_sub]
      unfold mx ml
      rw [Real.exp_log (mb_pos n), div_mul_cancel₀ _ (mb_pos n).ne']
    have hB : mf n u / (n:ℝ) ≤ 32 * (ml n)^1 * Real.exp (-(ml n*(1-u))) := by
      calc
        _ ≤ (2 * ml n * mx n u) / (n:ℝ) := div_le_div_of_nonneg_right (mf_bound n hu.1.le) hn'.le
        _ = (2 * ml n * Real.exp (-(ml n*(1-u)))) * (mb n / (n:ℝ)) := by rw [heq]; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hN
            (show 0 ≤ 2 * ml n * Real.exp (-(ml n*(1-u))) by have := ml_pos n; positivity)
          rw [pow_one]
          linarith
    have h := mul_le_mul_of_nonneg_left (ma_bounds hn (point_pos_m (mi n u))).2.2 (mf_nonneg n u)
    simp only [div_eq_mul_inv, one_mul, mul_sub] at h hB ⊢
    linarith only [h, hB]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := mul_le_mul_of_nonneg_left (ma_bounds hn (point_pos_m (mi n u))).2.1 (mf_nonneg n u)
    simpa only [one_div, div_eq_mul_inv, mul_one, one_mul] using h

noncomputable def mlim (z : ℝ × ℝ) : ℝ :=
  if 1 < z.1 + z.2 then -(1/z.1 * (1/z.2)) else 0

lemma mker_lim {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u ≠ v) (hs : u+v ≠ 1) :
    Tendsto (fun n => mker n (u,v)) atTop (nhds (mlim (u,v))) := by
  rcases lt_or_gt_of_ne hs with h | h
  · have hh := mexp_decay (show 0 < 1-u-v by linarith) 2
    have hb := hh.const_mul 320
    simp only [mul_zero, mul_assoc] at hb
    have h0 : Tendsto (fun n => |mker n (u,v)|) atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      · exact Eventually.of_forall (fun n => abs_nonneg _)
      · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        simpa [mul_assoc] using mk_bound_two hn hu.1.le hv.1.le
    simpa [mlim, not_lt_of_ge h.le, ← Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mpr h0
  · have hi : ∀ᶠ n in atTop, mi n u ≠ mi n v := by
      rcases lt_or_gt_of_ne huv with h' | h'
      · filter_upwards [(mlog_ratio hu.1.le).eventually_lt (mlog_ratio hv.1.le) h'] with n hn he
        rw [he] at hn
        exact (lt_irrefl _ hn)
      · filter_upwards [(mlog_ratio hv.1.le).eventually_lt (mlog_ratio hu.1.le) h'] with n hn he
        rw [he] at hn
        exact (lt_irrefl _ hn)
    have hp (n : ℕ) (w : ℝ) (hw : 0 ≤ w) : mx n w / 4 ≤ point (mi n w) := by
      have a := (mi_bounds n hw).2
      have b := point_half (mi n w)
      have c : 0 ≤ (mi n w : ℝ) := by positivity
      linarith
    have htop : Tendsto (fun n : ℕ => Real.exp (ml n * (u+v-1))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (ml_top.atTop_mul_const (by linarith))
    have hj : ∀ᶠ n : ℕ in atTop, (n:ℝ) < point (mi n u) * point (mi n v) := by
      filter_upwards [(tendsto_atTop.1 htop) 17] with n hn
      have he : mx n u * mx n v = Real.exp (ml n*(u+v-1)) * mb n := by
        unfold mx
        rw [← Real.exp_add, show ml n*u+ml n*v = ml n*(u+v-1)+ml n by ring, Real.exp_add]
        unfold ml
        rw [Real.exp_log (mb_pos n)]
      have hm := mul_le_mul (hp n u hu.1.le) (hp n v hv.1.le)
        (by unfold mx; positivity) (point_pos_m _).le
      have hm' := mul_le_mul_of_nonneg_right hn (mb_pos n).le
      have hmb : (n : ℝ) < mb n := by
        unfold mb
        have : 0 ≤ (n : ℝ) := by positivity
        linarith
      nlinarith only [hm, he, hm', hmb, mb_pos n]
    have ht := ((mf_floor_limit hu).mul (mf_floor_limit hv)).neg
    simp only [mlim, Prod.fst, Prod.snd, if_pos h]
    apply ht.congr'
    filter_upwards [hi, hj] with n hn hn'
    change -(mf n u * ma n (point (mi n u)) * (mf n v * ma n (point (mi n v)))) =
      mf n u * mf n v * (if mi n u = mi n v then 0 else
        ma n (point (mi n u) * point (mi n v)) - ma n (point (mi n u)) * ma n (point (mi n v)))
    rw [if_neg hn, ma_zero hn']
    ring
noncomputable def mc (n : ℕ) (i : ℕ) : Set ℝ := {u | mi n u = i}

lemma mc_meas (n i : ℕ) : MeasurableSet (mc n i) :=
  (mi_meas n) (measurableSet_singleton i)

lemma mc_measure (n i : ℕ) (hi : (i : ℝ)+2 ≤ mb n) :
    mm (mc n i) = ENNReal.ofReal (mw i / ml n) := by
  let a := Real.log ((i : ℝ)+1) / ml n
  let b := Real.log ((i : ℝ)+2) / ml n
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (by
    have : 0 ≤ (i : ℝ) := by positivity
    linarith)) (ml_pos n).le
  have hb : b ≤ 1 := (div_le_one (ml_pos n)).2
    (Real.log_le_log (by positivity) hi)
  have he (u : ℝ) (hu : 0 ≤ u) : u ∈ mc n i ↔ u ∈ Ico a b := by
    have h₁ : a ≤ u ↔ (i : ℝ)+1 ≤ mx n u := by
      dsimp [a,mx]
      rw [div_le_iff₀ (ml_pos n), mul_comm u, Real.log_le_iff_le_exp (by positivity)]
    have h₂ : u < b ↔ mx n u < (i : ℝ)+2 := by
      dsimp [b,mx]
      rw [lt_div_iff₀ (ml_pos n), mul_comm u, Real.lt_log_iff_exp_lt (by positivity)]
    change mi n u = i ↔ a ≤ u ∧ u < b
    rw [h₁,h₂]
    have hm := mi_bounds n hu
    constructor
    · rintro rfl
      exact hm
    · intro h
      by_contra hn
      rcases lt_or_gt_of_ne hn with h' | h'
      · have hk : (mi n u : ℝ)+2 ≤ (i : ℝ)+1 := by exact_mod_cast (show mi n u + 2 ≤ i + 1 by omega)
        linarith [hm.2, h.1]
      · have hk : (i : ℝ)+2 ≤ (mi n u : ℝ)+1 := by exact_mod_cast (show i + 2 ≤ mi n u + 1 by omega)
        linarith [hm.1, h.2]
  unfold mm
  rw [Measure.restrict_apply (mc_meas n i)]
  have h₁ : Ioo a b ⊆ mc n i ∩ Ioo (0:ℝ) 1 := by
    intro u hu
    have hp : 0 < u := ha.trans_lt hu.1
    exact ⟨(he u hp.le).2 ⟨hu.1.le,hu.2⟩,hp,hu.2.trans_le hb⟩
  have h₂ : mc n i ∩ Ioo (0:ℝ) 1 ⊆ Ico a b := fun u hu => (he u hu.2.1.le).1 hu.1
  have H := measure_mono (μ := volume) h₁
  have H' := measure_mono (μ := volume) h₂
  rw [Real.volume_Ioo] at H
  rw [Real.volume_Ico] at H'
  rw [show mw i / ml n = b-a by unfold mw; exact sub_div _ _ _]
  exact le_antisymm H' H

lemma mt_zero (n i j : ℕ) (h : mb n < (i : ℝ)+2 ∨ mb n < (j : ℝ)+2) :
    term n i j = 0 := by
  have aux (k : ℕ) (hk : mb n < (k : ℝ)+2) : 2*(n:ℝ) < point k := by
    have hn : 0 ≤ (n:ℝ) := by positivity
    unfold mb at hk
    linarith [point_half k]
  have low (k : ℕ) : 1/2 ≤ point k := by
    have : 0 ≤ (k:ℝ) := by positivity
    linarith [point_half k]
  change (if i = j then 0 else ma n (point i * point j) - ma n (point i) * ma n (point j)) = 0
  rcases h with h | h
  · have hh := aux i h
    have h₀ : (n:ℝ) ≤ 2*(n:ℝ) := by
      have : 0 ≤ (n:ℝ) := by positivity
      linarith
    have hp : (n:ℝ) < point i * point j := by
      nlinarith [mul_nonneg (point_pos_m i).le (show 0 ≤ point j - 1/2 by linarith [low j])]
    simp [ma_zero hp, ma_zero (h₀.trans_lt hh)]
  · have hh := aux j h
    have h₀ : (n:ℝ) ≤ 2*(n:ℝ) := by
      have : 0 ≤ (n:ℝ) := by positivity
      linarith
    have hp : (n:ℝ) < point i * point j := by
      nlinarith [mul_nonneg (point_pos_m j).le (show 0 ≤ point i - 1/2 by linarith [low i])]
    simp [ma_zero hp, ma_zero (h₀.trans_lt hh)]

lemma mintegral {n : ℕ} (hn : 0 < n) :
    (∫ z, mker n z ∂mm.prod mm) = ∑' ij : ℕ × ℕ, term n ij.1 ij.2 := by
  classical
  let S (ij : ℕ × ℕ) := mc n ij.1 ×ˢ mc n ij.2
  have hm (ij : ℕ × ℕ) : MeasurableSet (S ij) := (mc_meas _ _).prod (mc_meas _ _)
  have hu : ⋃ ij, S ij = univ := by
    ext z
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨(mi n z.1,mi n z.2), rfl,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro z h h'
    exact hij (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))
  have hi : IntegrableOn (mker n) (⋃ ij, S ij) (mm.prod mm) := by
    rw [hu, integrableOn_univ]
    exact mdom_int.mono' (mker_meas n).aestronglyMeasurable (mdom_bound hn)
  conv_lhs => rw [← setIntegral_univ, ← hu, integral_iUnion hm hd hi]
  apply tsum_congr
  intro ij
  have he : EqOn (mker n) (fun _ => (ml n / mw ij.1) * (ml n / mw ij.2) * term n ij.1 ij.2) (S ij) := by
    intro z hz
    have h₁ : mi n z.1 = ij.1 := hz.1
    have h₂ : mi n z.2 = ij.2 := hz.2
    simp [mker,mf,h₁,h₂]
  rw [setIntegral_congr_fun (hm _) he, setIntegral_const]
  by_cases h₁ : (ij.1 : ℝ)+2 ≤ mb n
  · by_cases h₂ : (ij.2 : ℝ)+2 ≤ mb n
    · rw [measureReal_def, Measure.prod_prod, mc_measure _ _ h₁, mc_measure _ _ h₂, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ((div_pos (mw_pos _) (ml_pos _)).le),
        ENNReal.toReal_ofReal ((div_pos (mw_pos _) (ml_pos _)).le), smul_eq_mul]
      field_simp [(mw_pos ij.1).ne', (mw_pos ij.2).ne', (ml_pos n).ne']
    · rw [mt_zero _ _ _ (Or.inr (lt_of_not_ge h₂))]
      simp
  · rw [mt_zero _ _ _ (Or.inl (lt_of_not_ge h₁))]
    simp

lemma mm_ne (x : ℝ) : ∀ᵐ y ∂mm, y ≠ x := by
  unfold mm
  rw [ae_iff]
  simpa using (measure_singleton (μ := volume.restrict (Ioo (0:ℝ) 1)) x)

theorem OMA.solution : type_of% @OMA.S_mo_277470.main := by
  refine ⟨∫ z, mlim z ∂mm.prod mm, ?_⟩
  have h : Tendsto (fun n => ∫ z, mker n z ∂mm.prod mm) atTop (nhds (∫ z, mlim z ∂mm.prod mm)) := by
    apply tendsto_integral_filter_of_dominated_convergence mdomb
    · exact Eventually.of_forall (fun n => (mker_meas n).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using mdom_bound hn
    · exact mdom_int
    · have ha : ∀ᵐ u ∂mm, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
      have hh : ∀ᵐ z : ℝ × ℝ ∂mm.prod mm,
          z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧ z.1 ≠ z.2 ∧ z.1+z.2 ≠ 1 := by
        apply (Measure.ae_prod_iff_ae_ae (by measurability)).2
        filter_upwards [ha] with u hu
        filter_upwards [ha, mm_ne u, mm_ne (1-u)] with v hv h₁ h₂
        exact ⟨hu,hv,Ne.symm h₁,fun h => h₂ (by linarith)⟩
      filter_upwards [hh] with z hz
      exact mker_lim hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using mintegral hn
