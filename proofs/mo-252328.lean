import OMAStatements.S_mo_252328

open MeasureTheory Set
open scoped ContDiff Topology
namespace OMA.S_mo_252328

noncomputable def heat (q r t : ℝ) : ℝ := t ^ q * Real.exp (-t - r ^ 2 / (4 * t))
noncomputable def rad (q r : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), heat q r t

lemma heat_pos (q r : ℝ) {t : ℝ} (ht : 0 < t) : 0 < heat q r t :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

lemma splitIoi : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · rintro (h | h)
    · exact h.1
    · linarith
  · intro ht
    exact (le_or_gt t 1).imp (fun h => ⟨ht, h⟩) id

lemma core_int {q : ℝ} (hq : q < -1) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-a / t)) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ => t ^ q * Real.exp (-a / t)) := by fun_prop
  rw [← splitIoi]
  apply IntegrableOn.union
  · obtain ⟨N, hN⟩ := exists_nat_gt (-q)
    let C : ℝ := (N.factorial : ℝ) / a ^ N
    have hi : IntegrableOn (fun _ : ℝ => C) (Ioc (0 : ℝ) 1) := integrableOn_const (by simp)
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hat : 0 < a / t := div_pos ha ht0
    have h := Real.pow_div_factorial_le_exp (a / t) hat.le N
    have hF : 0 < (N.factorial : ℝ) := by positivity
    have hE : Real.exp (-a / t) * (a / t) ^ N ≤ N.factorial := by
      rw [neg_div, Real.exp_neg]
      apply (inv_mul_le_iff₀ (Real.exp_pos _)).2
      linarith [(div_le_iff₀ hF).1 h]
    have hE' : Real.exp (-a / t) ≤ C * t ^ N := by
      rw [div_pow, ← mul_div_assoc] at hE
      have h1 := (div_le_iff₀ (pow_pos ht0 N)).mp hE
      dsimp [C]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (pow_pos ha N)).mpr h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ t ^ q * (C * t ^ N) := mul_le_mul_of_nonneg_left hE' (Real.rpow_nonneg ht0.le _)
      _ = C * t ^ (q + (N : ℝ)) := by rw [Real.rpow_add ht0, Real.rpow_natCast]; ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one ht0.le ht.2 (by linarith)) (by dsimp [C]; positivity)
      _ = C := mul_one _
  · refine (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg ha.le ht0.le)))

lemma heat_int {q r : ℝ} (hq : q < -1) (hr : 0 < r) : IntegrableOn (heat q r) (Ioi 0) := by
  have hm : Measurable (heat q r) := by unfold heat; fun_prop
  refine (core_int hq (show 0 < r^2/4 by positivity)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_pos (heat_pos q r ht0)]
  unfold heat
  gcongr
  rw [show r^2 / (4*t) = r^2/4/t by ring, neg_div]
  linarith

lemma rad_pos {q r : ℝ} (hq : q < -1) (hr : 0 < r) : 0 < rad q r := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ (heat_int hq hr)).2
  · have hs : Function.support (heat q r) ∩ Ioi 0 = Ioi 0 := by
      ext t; exact ⟨fun h => h.2, fun h => ⟨(heat_pos q r h).ne', h⟩⟩
    rw [hs]
    exact isOpen_Ioi.measure_pos volume ⟨1, (show (0:ℝ) < 1 by norm_num)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (heat_pos q r ht).le

lemma rad_anti {q r R : ℝ} (hq : q < -1) (hr : 0 < r) (h : r ≤ R) : rad q R ≤ rad q r := by
  apply setIntegral_mono_on (heat_int hq (hr.trans_le h)) (heat_int hq hr) measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  unfold heat
  gcongr

lemma scale_int {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g (t*a)) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hg ⊢
  have hh := hg.comp_mul_right' ha.ne'
  apply hh.congr
  filter_upwards with t
  have he : t*a ∈ Ioi (0 : ℝ) ↔ t ∈ Ioi (0 : ℝ) := by
    simp only [mem_Ioi]
    exact mul_pos_iff_of_pos_right ha
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem (he.mpr ht), indicator_of_mem ht]
  · rw [indicator_of_notMem (fun h => ht (he.mp h)), indicator_of_notMem ht]

lemma shift_int {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g (t+1)) (Ioi 1) ∧
      (∫ t in Ioi 1, g (t+1)) = ∫ t in Ioi 2, g t := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
  have he := (Homeomorph.addRight (1 : ℝ)).toMeasurableEquiv.measurableEmbedding
  change MeasurableEmbedding (fun t : ℝ => t+1) at he
  have hh : (fun t : ℝ => t+1) ⁻¹' Ioi 2 = Ioi 1 := by
    ext t; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  constructor
  · rw [← hh]
    exact (hp.integrableOn_comp_preimage he).2 (hg.mono_set (Ioi_subset_Ioi (by norm_num)))
  · simpa only [hh, Function.comp_def] using hp.setIntegral_preimage_emb he g (Ioi 2)

lemma heat_shift {q r R : ℝ} (hq : q < -1) (hr : 0 < r) (h : r ≤ R) (hR : R ≤ r+1) {t : ℝ}
    (ht : 1 < t) : heat q r t ≤ (2 : ℝ) ^ (-q) * Real.exp 2 * heat q R (t+1) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  have hq' : q ≤ 0 := by linarith
  have hpow : t ^ q ≤ 2 ^ (-q) * (t+1) ^ q := by
    have hh := Real.rpow_le_rpow_of_nonpos ht1 (show t+1 ≤ 2*t by linarith) hq'
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht0.le] at hh
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_mul_eq_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)).2
    rwa [mul_comm]
  have hratio : R^2 / (t+1) - r^2 / t ≤ 1 := by
    have hs : R^2 ≤ (r+1)^2 := pow_le_pow_left₀ (hr.le.trans h) hR 2
    apply (sub_le_iff_le_add).2
    apply (div_le_iff₀ ht1).2
    calc
      _ ≤ (r+1)^2 := hs
      _ ≤ (1 + r^2/t)*(t+1) := by
        field_simp
        nlinarith [sq_nonneg (r-t)]
  have he : Real.exp (-t - r^2/(4*t)) ≤ Real.exp 2 * Real.exp (-(t+1) - R^2/(4*(t+1))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show R^2/(4*(t+1)) = (R^2/(t+1))/4 by field_simp [ht1.ne'],
      show r^2/(4*t) = (r^2/t)/4 by ring]
    linarith
  unfold heat
  calc
    _ ≤ (2 ^ (-q) * (t+1)^q) * (Real.exp 2 * Real.exp (-(t+1) - R^2/(4*(t+1)))) :=
      mul_le_mul hpow he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

lemma heat_scale {q r R A t : ℝ} (hr : 0 < r) (h : r ≤ R) (hR : R ≤ A*r)
    (hA : 1 ≤ A) (ht : t ∈ Ioc (0 : ℝ) 1) :
    heat q r t ≤ ((A^2)^(-q) * Real.exp (A^2)) * heat q R (t*A^2) := by
  have ha : 0 < A^2 := by positivity
  have ht0 : 0 < t := ht.1
  have he : R^2/(4*(t*A^2)) ≤ r^2/(4*t) := by
    have hs : R^2 ≤ (A*r)^2 := pow_le_pow_left₀ (hr.le.trans h) hR 2
    apply (div_le_iff₀ (by positivity : 0 < 4*(t*A^2))).2
    calc
      _ ≤ (A*r)^2 := hs
      _ = _ := by field_simp
  have hh : -t - r^2/(4*t) ≤ A^2 + (-(t*A^2) - R^2/(4*(t*A^2))) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) ha.le]
  unfold heat
  rw [Real.mul_rpow ht0.le ha.le, Real.rpow_neg ha.le]
  calc
    _ ≤ t^q * Real.exp (A^2 + (-(t*A^2) - R^2/(4*(t*A^2)))) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (Real.rpow_nonneg ht0.le _)
    _ = _ := by rw [Real.exp_add]; field_simp [(Real.rpow_pos_of_pos ha q).ne']

lemma heat_mono_set {q r : ℝ} (hq : q < -1) (hr : 0 < r) {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    (∫ t in S, heat q r t) ≤ rad q r := by
  refine setIntegral_mono_set (heat_int hq hr) ?_ (ae_of_all _ hS)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (heat_pos q r ht).le

lemma rad_compare {q A : ℝ} (hq : q < -1) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r R : ℝ}, 0 < r → r ≤ R → R ≤ A*r → R ≤ r+1 →
      rad q r ≤ C * rad q R := by
  let a := A^2
  let M := a^(-q) * Real.exp a
  let N := (2 : ℝ)^(-q) * Real.exp 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨max 1 (M*a⁻¹+N), le_max_left .., ?_⟩
  intro r R hr h hR hrR
  have hR0 := hr.trans_le h
  have hrI := heat_int hq hr
  have hRI := heat_int hq hR0
  have hs : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ ht => ht.1
  have hl : (∫ t in Ioc (0:ℝ) 1, heat q r t) ≤ M * (a⁻¹ * rad q R) := by
    have hi := scale_int ha hRI
    calc
      _ ≤ ∫ t in Ioc (0:ℝ) 1, M * heat q R (t*a) :=
        setIntegral_mono_on (hrI.mono_set hs) ((hi.mono_set hs).const_mul M) measurableSet_Ioc
          (fun _ ht => heat_scale hr h hR hA ht)
      _ = M * (∫ t in Ioc (0:ℝ) 1, heat q R (t*a)) := integral_const_mul ..
      _ ≤ M * (∫ t in Ioi (0:ℝ), heat q R (t*a)) := by
        apply mul_le_mul_of_nonneg_left _ hM
        refine setIntegral_mono_set hi ?_ (ae_of_all _ hs)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (heat_pos q R (mul_pos ht ha)).le
      _ = _ := by rw [integral_comp_mul_right_Ioi _ _ ha, zero_mul]; rfl
  have hh : (∫ t in Ioi (1:ℝ), heat q r t) ≤ N * rad q R := by
    obtain ⟨hi,he⟩ := shift_int hRI
    calc
      _ ≤ ∫ t in Ioi (1:ℝ), N * heat q R (t+1) :=
        setIntegral_mono_on (hrI.mono_set (Ioi_subset_Ioi zero_le_one)) (hi.const_mul N) measurableSet_Ioi
          (fun _ ht => heat_shift hq hr h hrR ht)
      _ = N * (∫ t in Ioi (2:ℝ), heat q R t) := by rw [integral_const_mul,he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (heat_mono_set hq hR0 (Ioi_subset_Ioi (by norm_num))) hN
  have hsplit : rad q r = (∫ t in Ioc (0:ℝ) 1, heat q r t) + ∫ t in Ioi (1:ℝ), heat q r t := by
    unfold rad
    rw [← splitIoi, setIntegral_union _ measurableSet_Ioi (hrI.mono_set hs) (hrI.mono_set (Ioi_subset_Ioi zero_le_one))]
    exact disjoint_left.mpr (fun _ ht ht' => (not_lt_of_ge ht.2) ht')
  rw [hsplit]
  calc
    _ ≤ M * (a⁻¹ * rad q R) + N * rad q R := add_le_add hl hh
    _ = (M*a⁻¹+N)*rad q R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (rad_pos hq hR0).le

lemma rad_power {q : ℝ} (hq : q < -1) : ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r →
    rad q r ≤ B * r ^ (2*(q+1)) := by
  let g := fun t : ℝ => t^q * Real.exp (-(1/4)/t)
  let B := ∫ t in Ioi (0:ℝ), g t
  have hgi : IntegrableOn g (Ioi 0) := core_int hq (by norm_num)
  refine ⟨B, setIntegral_nonneg measurableSet_Ioi (fun t ht => by dsimp [g]; have : 0 < t := ht; positivity), ?_⟩
  intro r hr
  have ha : 0 < r^2 := by positivity
  have hcv : (∫ t in Ioi (0:ℝ), heat q r (t*r^2)) = (r^2)⁻¹ * rad q r := by
    rw [integral_comp_mul_right_Ioi _ _ ha, zero_mul]; rfl
  have hle : (∫ t in Ioi (0:ℝ), heat q r (t*r^2)) ≤ (r^2)^q * B := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (scale_int ha (heat_int hq hr)) (hgi.const_mul _) measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp [g]
    unfold heat
    rw [Real.mul_rpow ht0.le ha.le, show r^2/(4*(t*r^2)) = (1/4)/t by field_simp]
    rw [mul_comm (t^q), mul_assoc]
    gcongr
    rw [neg_div]
    linarith [mul_nonneg ht0.le ha.le]
  rw [hcv, inv_mul_eq_div] at hle
  have hh := (div_le_iff₀ ha).mp hle
  calc
    _ ≤ (r^2)^q * B * r^2 := hh
    _ = B * (r^2)^(q+1) := by rw [Real.rpow_add ha, Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

lemma rad_meas (q : ℝ) : Measurable (rad q) := by
  have h : Measurable (fun p : ℝ × ℝ => heat q p.1 p.2) := by unfold heat; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma bessel_rad {n : ℕ} (s : ℝ) {w : Rn n} (hw : w ≠ 0) :
    besselKernel s w = ((4 * Real.pi) ^ (-(n : ℝ) / 2) / Real.Gamma (s / 2)) *
      rad (s / 2 - 1 - (n : ℝ) / 2) ‖w‖ := by
  classical
  rw [besselKernel, if_neg hw, rad, ← integral_const_mul, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : 0 < t := ht
  change t ^ (s / 2 - 1) * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * _ / _ = _
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) h.le]
  unfold heat
  dsimp only
  rw [show s/2-1-(n:ℝ)/2 = (s/2-1)+(-(n:ℝ)/2) by ring, Real.rpow_add h (s/2-1)]
  ring

lemma kernel_properties {n : ℕ} (hn : 0 < n) {s A : ℝ} (hs : 0 < s) (hsn : s < n) (hA : 1 ≤ A) :
    LocallyIntegrable (besselKernel (n := n) s) volume ∧
    (∀ w : Rn n, 0 ≤ besselKernel s w) ∧
    (∃ m : ℝ, 0 < m ∧ ∀ w : Rn n, w ≠ 0 → ‖w‖ ≤ 5 → m ≤ besselKernel s w) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ w v : Rn n, 0 < ‖w‖ → 0 < ‖v‖ → ‖v‖ ≤ A*‖w‖ → ‖v‖ ≤ ‖w‖+1 →
      besselKernel s w ≤ C*besselKernel s v) := by
  classical
  let q := s/2-1-(n:ℝ)/2
  let k := (4 * Real.pi) ^ (-(n:ℝ)/2) / Real.Gamma (s/2)
  have hq : q < -1 := by dsimp [q]; linarith
  have hk : 0 < k := div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))
  have hform : ∀ w : Rn n, w ≠ 0 → besselKernel s w = k * rad q ‖w‖ := fun _ hw => bessel_rad s hw
  have hz : besselKernel (n := n) s 0 = 0 := by simp [besselKernel]
  have hpos : ∀ w : Rn n, 0 ≤ besselKernel s w := by
    intro w
    by_cases hw : w = 0
    · rw [hw,hz]
    · rw [hform w hw]
      exact mul_nonneg hk.le (rad_pos hq (norm_pos_iff.mpr hw)).le
  have hm : Measurable (besselKernel (n := n) s) := by
    have he : besselKernel (n := n) s = fun w => if w = 0 then 0 else k * rad q ‖w‖ := by
      funext w
      by_cases hw : w = 0
      · simp [hw,hz]
      · simp [hw,hform w hw]
    rw [he]
    exact measurable_const.ite (measurableSet_singleton 0) (measurable_const.mul ((rad_meas q).comp continuous_norm.measurable))
  obtain ⟨B,hB,hpow⟩ := rad_power hq
  have hloc : LocallyIntegrable (besselKernel (n := n) s) volume := by
    have hdim : 1 ≤ Module.finrank ℝ (Rn n) := by rw [finrank_euclideanSpace_fin]; omega
    have hpow' : -(2*(q+1)) < (Module.finrank ℝ (Rn n) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; dsimp [q]; linarith
    refine locallyIntegrable_of_norm_le_rpow hdim hpow' (C := k*B) ?_ hm.aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos w), neg_neg]
    by_cases hw : w = 0
    · rw [hw,hz]; positivity
    · rw [hform w hw, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpow (norm_pos_iff.mpr hw)) hk.le
  obtain ⟨C,hC,hcmp⟩ := rad_compare hq hA
  refine ⟨hloc, hpos, ⟨k * rad q 5, mul_pos hk (rad_pos hq (by norm_num)), ?_⟩, ⟨C,hC,?_⟩⟩
  · intro w hw h5
    rw [hform w hw]
    exact mul_le_mul_of_nonneg_left (rad_anti hq (norm_pos_iff.mpr hw) h5) hk.le
  · intro w v hw hv hrat hgap
    rw [hform w (norm_pos_iff.mp hw), hform v (norm_pos_iff.mp hv), mul_left_comm C k]
    apply mul_le_mul_of_nonneg_left _ hk.le
    by_cases h : ‖w‖ ≤ ‖v‖
    · exact hcmp hw h hrat hgap
    · exact (rad_anti hq hv (le_of_not_ge h)).trans (le_mul_of_one_le_left (rad_pos hq hv).le hC)

lemma cube_properties {n : ℕ} (hn : 0 < n) (a : Rn n) {r : ℝ} (hr : 0 < r) :
    IsCompact (closedCube a r) ∧ (closedCube a r).Nonempty ∧ 0 < Metric.diam (closedCube a r) := by
  classical
  have ha : a ∈ closedCube a r := fun i => ⟨le_rfl, by linarith⟩
  let i : Fin n := ⟨0, hn⟩
  let b : Rn n := a + EuclideanSpace.single i r
  have hb : b ∈ closedCube a r := by
    intro k
    change (a k + (EuclideanSpace.single i r : Rn n) k) ∈ Icc (a k) (a k + r)
    by_cases h : k = i
    · subst k; simp [hr.le]
    · simp [h, hr.le]
  have hab : a ≠ b := by
    intro h
    have hh := congrArg (fun z : Rn n => z i) h
    change a i = a i + (EuclideanSpace.single i r : Rn n) i at hh
    simp at hh
    linarith
  have hcomp : IsCompact (closedCube a r) := by
    let e := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
    have he : closedCube a r = e ⁻¹' (univ.pi fun i => Icc (a i) (a i + r)) := by
      ext x
      change (∀ i : Fin n, x i ∈ Icc (a i) (a i+r)) ↔ ∀ i ∈ univ, x i ∈ Icc (a i) (a i+r)
      simp
    rw [he]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun i : Fin n => isCompact_Icc)
  exact ⟨hcomp, ⟨a, ha⟩, (dist_pos.mpr hab).trans_le (Metric.dist_le_diam_of_mem hcomp.isBounded ha hb)⟩

lemma scaled_properties {n : ℕ} {d θ : ℝ} (hd : 0 < d) {φ : Rn n → ℝ}
    (hφ : Continuous φ) (hp : ∀ z, 0 ≤ φ z) (hi : (∫ z, φ z) = 1)
    (hs : ∀ z, z ∉ Metric.closedBall 0 1 → φ z = 0) :
    Continuous (scaledBump θ d φ) ∧ HasCompactSupport (scaledBump θ d φ) ∧
      (∀ z, 0 ≤ scaledBump θ d φ z) ∧ (∫ z, scaledBump θ d φ z) = 1 ∧
      (∀ z, d ^ (1 / (1 - θ)) < ‖z‖ → scaledBump θ d φ z = 0) := by
  have hcont : Continuous (scaledBump θ d φ) := by unfold scaledBump; fun_prop
  have hzero : ∀ z, d ^ (1 / (1 - θ)) < ‖z‖ → scaledBump θ d φ z = 0 := by
    intro z hz
    unfold scaledBump
    rw [hs, mul_zero]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    simp only [Real.rpow_eq_pow]
    rw [abs_of_pos (Real.rpow_pos_of_pos hd _), show -1 / (1 - θ) = -(1 / (1 - θ)) by ring,
      Real.rpow_neg hd.le, inv_mul_eq_div, not_le]
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hd _)).2 (by simpa using hz)
  have hc : HasCompactSupport (scaledBump θ d φ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rn n) (d ^ (1/(1-θ))))
    intro z hz
    by_contra hn
    apply hz
    apply hzero
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  refine ⟨hcont, hc, fun z => mul_nonneg (Real.rpow_nonneg hd.le _) (hp _), ?_, hzero⟩
  simp only [scaledBump, Real.rpow_eq_pow]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume φ _ (hR := Real.rpow_nonneg hd.le _), hi]
  simp only [smul_eq_mul, mul_one, finrank_euclideanSpace_fin, ← Real.rpow_mul_natCast hd.le]
  rw [show -1 / (1 - θ) * (n : ℝ) = -(n : ℝ) / (1 - θ) by ring]
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hd _).ne'

lemma small_bump {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d < δ → d ^ p ≤ c*d/2 := by
  have hpos : 0 < p-1 := by linarith
  have h := Real.continuousAt_rpow_const 0 (p-1) (Or.inr hpos.le)
  have h₀ : (0 : ℝ) ^ (p-1) < c/2 := by rw [Real.zero_rpow hpos.ne']; positivity
  have hh := h.eventually_lt (continuousAt_const (y := c/2)) h₀
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hh
  refine ⟨δ,hδ,?_⟩
  intro d hd hdd
  have hh' : d ^ (p-1) < c/2 := hδ' (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd] using hdd)
  rw [show p = (p-1)+1 by ring, Real.rpow_add hd, Real.rpow_one]
  nlinarith

lemma finish_sup {n : ℕ} {S : Set (Rn n)} (hS : IsCompact S) (hNe : S.Nonempty)
    {F : Rn n → ℝ} (hF : Continuous F) (hpos : ∀ z, 0 ≤ F z)
    {C : ℝ} (hC : ∀ y ∈ S, ∀ z ∈ S, F y ≤ C * F z) :
    sSup ((fun y => |F y|) '' S) * (volume S).toReal ≤ C * (∫ y in S, F y) := by
  have he : (fun y => |F y|) = F := funext fun y => abs_of_nonneg (hpos y)
  rw [he, ← integral_const_mul, mul_comm (sSup (F '' S))]
  change (volume : Measure (Rn n)).real S • sSup (F '' S) ≤ _
  rw [← setIntegral_const]
  refine setIntegral_mono_on (integrableOn_const hS.measure_lt_top.ne) ?_ hS.measurableSet ?_
  · exact (hF.const_mul C).continuousOn.integrableOn_compact hS
  · intro z hz
    apply csSup_le (hNe.image F)
    rintro _ ⟨y,hy,rfl⟩
    exact hC y hy z hz

lemma scaled_bound {n : ℕ} {θ d δ P : ℝ} (hθ : θ < 1) (hδ : 0 < δ) (h : δ ≤ d)
    {φ : Rn n → ℝ} (hP : 0 ≤ P) (hb : ∀ z, φ z ≤ P) :
    ∀ z, scaledBump θ d φ z ≤ δ ^ (-(n : ℝ)/(1-θ)) * P := by
  intro z
  simp only [scaledBump, Real.rpow_eq_pow]
  exact (mul_le_mul_of_nonneg_left (hb _) (Real.rpow_nonneg (hδ.trans_le h).le _)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hδ h (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (sub_nonneg.mpr hθ.le))) hP)

lemma bump_bound {n : ℕ} {φ : Rn n → ℝ} (hφ : Continuous φ)
    (hs : ∀ z, z ∉ Metric.closedBall 0 1 → φ z = 0) : ∃ P : ℝ, 0 ≤ P ∧ ∀ z, φ z ≤ P := by
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0 : Rn n) 1).bddAbove_image hφ.continuousOn
  refine ⟨max 0 P, le_max_left .., fun z => ?_⟩
  by_cases hz : z ∈ Metric.closedBall (0 : Rn n) 1
  · exact (hP (mem_image_of_mem _ hz)).trans (le_max_right ..)
  · rw [hs z hz]; exact le_max_left ..

noncomputable def conv {n : ℕ} (b g : Rn n → ℝ) :=
  convolution b g (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma conv_def' {n : ℕ} (b g : Rn n → ℝ) (u : Rn n) : conv b g u = ∫ t, b t * g (u-t) := by
  rfl

lemma conv_swap {n : ℕ} (b g : Rn n → ℝ) (u : Rn n) : conv b g u = ∫ t, b (u-t) * g t := by
  simpa only [conv, smul_eq_mul] using (convolution_lsmul_swap (f := b) (g := g) (x := u) (μ := volume))

lemma conv_int {n : ℕ} {b g : Rn n → ℝ} (hb : LocallyIntegrable b volume)
    (hg : Continuous g) (hc : HasCompactSupport g) (u : Rn n) :
    Integrable (fun t => b (u-t) * g t) := by
  exact (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hb hg u).integrable_swap

lemma conv_cmp {n : ℕ} {b g : Rn n → ℝ} (hb : LocallyIntegrable b volume)
    (hg : Continuous g) (hc : HasCompactSupport g) (hp : ∀ z, 0 ≤ g z)
    {u v : Rn n} {C : ℝ} (h : ∀ t, g t ≠ 0 → b (u-t) ≤ C*b (v-t)) :
      conv b g u ≤ C * conv b g v := by
  rw [conv_swap,conv_swap, ← integral_const_mul]
  apply integral_mono (conv_int hb hg hc u) ((conv_int hb hg hc v).const_mul C)
  intro t
  by_cases ht : g t = 0
  · simp [ht]
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h t ht) (hp t)

lemma norm_bridge {n : ℕ} (u v : Rn n) : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
  calc
    ‖u‖ = ‖v + (u-v)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

lemma conv_upper {n : ℕ} {b g : Rn n → ℝ} (hb : LocallyIntegrable b volume)
    (hbp : ∀ z, 0 ≤ b z) (hg : Continuous g) (hc : HasCompactSupport g)
    {u : Rn n} (hu : ‖u‖ ≤ 4) {P : ℝ} (hP : ∀ z, g z ≤ P)
    (hz : ∀ z, 1 < ‖z‖ → g z = 0) :
    conv b g u ≤ P * ∫ t in Metric.closedBall (0 : Rn n) 5, b t := by
  let S := Metric.closedBall (0 : Rn n) 5
  have hS : IsCompact S := isCompact_closedBall ..
  have hzero : ∀ t ∉ S, b t * g (u-t) = 0 := by
    intro t ht
    have ht' : 5 < ‖t‖ := by simpa [S, Metric.mem_closedBall, dist_zero_right, not_le] using ht
    have ht'' : 1 < ‖u-t‖ := by
      have hh := norm_bridge t u
      rw [norm_sub_rev t u] at hh
      linarith
    rw [hz _ ht'', mul_zero]
  rw [conv_def', ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← integral_const_mul]
  have hi : Integrable (fun t => b t * g (u-t)) :=
    (hc.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hb hg u).integrable
  apply setIntegral_mono_on hi.integrableOn ((hb.integrableOn_isCompact hS).const_mul P) hS.measurableSet
  intro t ht
  simpa only [mul_comm P] using mul_le_mul_of_nonneg_left (hP (u-t)) (hbp t)

lemma conv_lower {n : ℕ} [Nontrivial (Rn n)] {b g : Rn n → ℝ} (hb : LocallyIntegrable b volume)
    (hg : Continuous g) (hc : HasCompactSupport g) (hp : ∀ z, 0 ≤ g z) (hi : (∫ z, g z) = 1)
    {u : Rn n} (hu : ‖u‖ ≤ 4) {m : ℝ} (hm : ∀ z, z ≠ 0 → ‖z‖ ≤ 5 → m ≤ b z)
    (hz : ∀ z, 1 < ‖z‖ → g z = 0) : m ≤ conv b g u := by
  rw [conv_swap, ← mul_one m, ← hi, ← integral_const_mul]
  apply integral_mono_ae ((hg.integrable_of_hasCompactSupport hc).const_mul m) (conv_int hb hg hc u)
  have ha : ∀ᵐ t ∂(volume : Measure (Rn n)), t ≠ u := by
    rw [ae_iff]
    simp only [not_not]
    rw [show {a : Rn n | a = u} = {u} by ext a; simp]
    exact measure_singleton u
  filter_upwards [ha] with t ht
  by_cases ht' : 1 < ‖t‖
  · simp [hz t ht']
  · have hh := norm_sub_le u t
    exact mul_le_mul_of_nonneg_right (hm _ (sub_ne_zero.mpr (Ne.symm ht)) (by linarith [le_of_not_gt ht'])) (hp t)

end OMA.S_mo_252328

open OMA.S_mo_252328

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_252328.main := by
  classical
  intro n hn θ hθ f hf α hα ι hι I hI hdis hcover hwhit hsep φ hφ hp hi hs
  dsimp only
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdim : 0 < Module.finrank ℝ (Rn n) := by simpa only [finrank_euclideanSpace_fin] using hn
  letI : Nontrivial (Rn n) := Module.finrank_pos_iff.mp hdim
  obtain ⟨c,hc,hsep⟩ := hsep
  let p := 1 / (1 - θ)
  have hp1 : 1 < p := by
    dsimp [p]
    exact (lt_div_iff₀ (by linarith : 0 < 1-θ)).mpr (by linarith)
  obtain ⟨δ,hδ,hsmall⟩ := small_bump hp1 hc
  obtain ⟨P,hP,hφP⟩ := bump_bound hφ.continuous hs
  let s := (n : ℝ) * θ / 2
  let A := 2+2/c
  have hA : 2 ≤ A := by dsimp [A]; linarith [div_pos (by norm_num : (0:ℝ)<2) hc]
  obtain ⟨hB,hBp,⟨m,hm,hm'⟩,C₀,hC₀,hcmp⟩ := kernel_properties hn (s := s) (A := A)
      (by dsimp [s]; positivity) (by dsimp [s]; linarith [mul_lt_mul_of_pos_left hθ1 hn']) (by linarith)
  let b := besselKernel (n := n) s
  let H := δ ^ (-(n:ℝ)/(1-θ)) * P * (∫ t in Metric.closedBall (0 : Rn n) 5, b t)
  let C := max C₀ (H/m)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (hC₀.trans (le_max_left ..))
  refine ⟨C,hC,?_⟩
  intro j x hj hx
  obtain ⟨a,r,hr,he⟩ := hI j
  obtain ⟨hcomp,hne,hd⟩ : IsCompact (I j) ∧ (I j).Nonempty ∧ 0 < Metric.diam (I j) := by
    rw [he]; exact cube_properties hn a hr
  let d := Metric.diam (I j)
  let g := scaledBump θ d φ
  have hd' : d < 1 := hj
  obtain ⟨hg,hgc,hgp,hgi,hgz⟩ := scaled_properties (θ := θ) hd hφ.continuous hp hi hs
  have hB' : LocallyIntegrable b volume := hB
  have hρ : d ^ p ≤ 1 := Real.rpow_le_one hd.le hd'.le (by linarith)
  have hgz' : ∀ t : Rn n, 1 < ‖t‖ → g t = 0 := fun t ht => hgz t (hρ.trans_lt ht)
  have hpos : ∀ u, 0 ≤ conv b g u := by
    intro u
    rw [conv_swap]
    exact integral_nonneg fun t => mul_nonneg (hBp _) (hgp _)
  have hcont : Continuous (conv b g) := hgc.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hB' hg
  have hpair : ∀ y ∈ I j, ∀ z ∈ I j, conv b g (x-y) ≤ C * conv b g (x-z) := by
    intro y hy z hz
    let u := x-y
    let v := x-z
    have huv : ‖v-u‖ ≤ d := by
      rw [show v-u = y-z by dsimp [v,u]; abel, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hcomp.isBounded hy hz
    have hsep' : ∀ w ∈ I j, c*d ≤ ‖x-w‖ := by
      intro w hw
      rw [← dist_eq_norm]
      exact (hsep j x hx).trans (Metric.infDist_le_dist_of_mem hw)
    change conv b g u ≤ C * conv b g v
    by_cases hfar : d < δ ∨ 3 < ‖u‖
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C₀ (H/m)) (hpos v))
      apply conv_cmp hB' hg hgc hgp
      intro t ht
      have htn : ‖t‖ ≤ d ^ p := le_of_not_gt fun ht' => ht (hgz t ht')
      have ht1 : ‖t‖ ≤ 1 := htn.trans hρ
      have hh : ‖(v-t)-(u-t)‖ ≤ d := by rwa [show (v-t)-(u-t)=v-u by abel]
      have hstep : ‖v-t‖ ≤ ‖u-t‖ + d := (norm_bridge (v-t) (u-t)).trans (add_le_add_right hh _)
      have hback : ‖u-t‖ ≤ ‖v-t‖ + d := by
        apply (norm_bridge (u-t) (v-t)).trans
        rw [norm_sub_rev (u-t) (v-t)]
        exact add_le_add_right hh _
      have hut := norm_bridge u t
      have hvt := norm_bridge v t
      refine hcmp _ _ ?_ ?_ ?_ (hstep.trans (by linarith))
      · rcases hfar with hsmall' | hfar'
        · have htd := htn.trans (hsmall d hd hsmall')
          have hy' : c*d ≤ ‖u‖ := hsep' y hy
          nlinarith [mul_pos hc hd]
        · linarith
      · rcases hfar with hsmall' | hfar'
        · have htd := htn.trans (hsmall d hd hsmall')
          have hz' : c*d ≤ ‖v‖ := hsep' z hz
          nlinarith [mul_pos hc hd]
        · linarith
      · rcases hfar with hsmall' | hfar'
        · have htd := htn.trans (hsmall d hd hsmall')
          have hy' : c*d ≤ ‖u‖ := hsep' y hy
          have haux : d ≤ (2/c)*‖u-t‖ := by
            rw [div_mul_eq_mul_div]
            apply (le_div_iff₀ hc).mpr
            nlinarith
          dsimp [A]
          nlinarith [norm_nonneg (u-t)]
        · have haux : d ≤ ‖u-t‖ := by linarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ A-2) (norm_nonneg (u-t))]
    · have hδd : δ ≤ d := le_of_not_gt fun h => hfar (Or.inl h)
      have h3 : ‖u‖ ≤ 3 := le_of_not_gt fun h => hfar (Or.inr h)
      have hu : ‖u‖ ≤ 4 := by linarith
      have hv : ‖v‖ ≤ 4 := by linarith [norm_bridge v u]
      have hupper : conv b g u ≤ H := conv_upper hB' hBp hg hgc hu
        (scaled_bound hθ1 hδ hδd hP hφP) hgz'
      have hlower : m ≤ conv b g v := conv_lower hB' hg hgc hgp hgi hv hm' hgz'
      have hHM : H ≤ C*m := (div_le_iff₀ hm).mp (le_max_right C₀ (H/m))
      exact hupper.trans (hHM.trans (mul_le_mul_of_nonneg_left hlower hC.le))
  exact ⟨hpair, finish_sup hcomp hne (hcont.comp (continuous_const.sub continuous_id)) (fun _ => hpos _) hpair⟩