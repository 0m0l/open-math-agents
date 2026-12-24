import OMAStatements.S_mo_387490

-- Problem: Log-concave probability measure with slowest decay
-- Credit: @Halldon
/-!
# The Laplace bound without a symmetry hypothesis

For the two halves of a distribution split at its median, parametrize distance
by a rate-one exponential variable v. Log-concavity of each tail gives two
increasing concave profiles. Each profile P crosses its mean-matched line
m v once. Above the line, compare the moment generating functions by convex
order. Below it, rescale the trial tilt using a supporting slope at v.

The two trials give a sharp bound after adding the values for the two opposite
quantiles at the same v. The proof of paired_value is pointwise. Integrating
this result proves the requested statement, including laws of bounded support.

The source question is https://mathoverflow.net/questions/387490.
The symmetric result appears in Brazitikos and Chasapis, arXiv:2405.07253.
Earlier desk notes by @seionwon include an upper bound from tail ranks and
a separate asymmetric Laplace calculation. This direct proof does not use
the reduction to compactly supported approximants.
-/

open MeasureTheory Set
open scoped ENNReal
namespace PairedQuantiles
noncomputable section

/-- Distance from the median as a function of negative log conditional tail mass. -/
structure Q where
  f : ℝ → ℝ
  f0 : f 0 = 0
  pos : ∀ x : ℝ, 0 < x → 0 < f x
  mono : MonotoneOn f (Ici 0)
  strict : StrictMonoOn f (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) f

def tilt (f : ℝ → ℝ) (s a : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * Real.exp (s * (f x - a)))

def score (f g : ℝ → ℝ) (a : ℝ) : ℝ≥0∞ :=
  ⨅ s : ℝ, tilt f s a + tilt g (-s) (-a)


open OMA.S_mo_387490 Filter
open scoped Topology

def U (f : ℝ → ℝ) (x : ℝ) := ∫ t in Ioi x, f t

variable {f : ℝ → ℝ}

theorem good (hf : IsLogConcaveDensity f) : Integrable f ∧ (∫ x, f x) = 1 := by
  have h : (∫ x, f x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf.2.1)
      hf.1.aestronglyMeasurable, hf.2.2.2, ENNReal.toReal_one]
  exact ⟨Integrable.of_integral_ne_zero (by rw [h]; norm_num), h⟩

theorem U_anti (hf : IsLogConcaveDensity f) : Antitone (U f) := by
  intro x y h
  exact setIntegral_mono_set (good hf).1.integrableOn (Eventually.of_forall hf.2.1)
    (Eventually.of_forall fun _ hv => Ioi_subset_Ioi h hv)

theorem U_diff (hf : IsLogConcaveDensity f) (x y : ℝ) :
    U f x - U f y = ∫ t in x..y, f t := by
  simpa only [integral_Ici_eq_integral_Ioi, U] using
    intervalIntegral.integral_Ici_sub_Ici' ((good hf).1.integrableOn (s := Ici x))
      ((good hf).1.integrableOn (s := Ici y))

theorem U_cont (hf : IsLogConcaveDensity f) : Continuous (U f) := by
  have h := (continuous_const (y := U f 0)).sub ((good hf).1.continuous_primitive 0)
  exact h.congr (fun x => by dsimp; rw [← U_diff hf]; ring)

theorem U_lim (f : ℝ → ℝ) : Tendsto (U f) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (b := id) tendsto_id

theorem U_start (hf : IsLogConcaveDensity f) : Tendsto (U f) atBot (𝓝 1) := by
  have h := (tendsto_integral_Iic_zero (μ := volume) (f := f) (a := id) tendsto_id)
  have g : Tendsto (fun x : ℝ => 1 - (∫ t in Iic x, f t)) atBot (𝓝 1) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply g.congr
  intro x
  rw [sub_eq_iff_eq_add', ← (good hf).2]
  exact (intervalIntegral.integral_Iic_add_Ioi (good hf).1.integrableOn
    (good hf).1.integrableOn).symm

/- The four-point density inequality integrates to the midpoint tail inequality. -/
namespace UpperTail

variable {f : ℝ → ℝ}

lemma cross (hf : OMA.S_mo_387490.IsLogConcaveDensity f)
    {x y h : ℝ} (hxy : x < y) (hh : 0 ≤ h) :
    f x * f (y+h) ≤ f (x+h) * f y := by
  let t := h/(y+h-x)
  have den : 0 < y+h-x := by linarith
  have ht : 0 ≤ t := div_nonneg hh den.le
  have ht' : t ≤ 1 := (div_le_one den).mpr (by linarith)
  have he : t*(y+h-x) = h := div_mul_cancel₀ h den.ne'
  have h₁ := hf.2.2.1 x (y+h) t ht ht'
  have h₂ := hf.2.2.1 x (y+h) (1-t) (sub_nonneg.mpr ht') (sub_le_self _ ht)
  rw [show (1-t)*x + t*(y+h) = x+h by linarith] at h₁
  rw [sub_sub_cancel, show t*x+(1-t)*(y+h) = y by linarith] at h₂
  have hx := hf.2.1 x
  have hy := hf.2.1 (y+h)
  refine le_trans (le_of_eq ?_) (mul_le_mul h₁ h₂ (by positivity) (hf.2.1 _))
  rw [mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hx (sub_nonneg.mpr ht') ht,
    ← Real.rpow_add_of_nonneg hy ht (sub_nonneg.mpr ht'), sub_add_cancel, add_sub_cancel,
    Real.rpow_one, Real.rpow_one]

lemma shift (f : ℝ → ℝ) (x h : ℝ) :
    (∫ y in Ioi x, f (y+h)) = U f (x+h) := by
  unfold U
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi (x+h)).indicator f) h]
  apply integral_congr_ae
  filter_upwards with y
  simp only [indicator, mem_Ioi, add_lt_add_iff_right]

lemma sub_integral {x y : ℝ} (hi : Integrable f) (hxy : x ≤ y) :
    (∫ z in Ioc x y, f z) = U f x - U f y := by
  rw [← intervalIntegral.integral_of_le hxy,
    ← intervalIntegral.integral_Ioi_sub_Ioi hi.integrableOn hxy]
  rfl

lemma double_cross (hf : OMA.S_mo_387490.IsLogConcaveDensity f)
    {x y h : ℝ} (hxy : x ≤ y) (hh : 0 ≤ h) :
    U f x * U f (y+h) ≤ U f (x+h) * U f y := by
  have hi := (good hf).1
  have gi : Integrable (fun z => f (z+h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hi
  have inner (z : ℝ) (hz : z ∈ Ioc x y) : f z * U f (y+h) ≤ f (z+h) * U f y := by
    rw [← shift]
    change f z * (∫ w in Ioi y, f (w+h)) ≤ f (z+h) * (∫ w in Ioi y, f w)
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (gi.const_mul _).integrableOn (hi.const_mul _).integrableOn
      measurableSet_Ioi fun w hw => cross hf (hz.2.trans_lt hw) hh
  have outer : (∫ z in Ioc x y, f z * U f (y+h)) ≤ ∫ z in Ioc x y, f (z+h) * U f y :=
    setIntegral_mono_on (hi.mul_const _).integrableOn (gi.mul_const _).integrableOn
      measurableSet_Ioc inner
  rw [integral_mul_const, integral_mul_const, sub_integral hi hxy, sub_integral gi hxy] at outer
  have eq (z : ℝ) : U (fun w => f (w+h)) z = U f (z+h) := shift f z h
  rw [eq,eq] at outer
  linarith

lemma midpoint (hf : OMA.S_mo_387490.IsLogConcaveDensity f)
    {x y : ℝ} (hx : 0 < U f x) (hy : 0 < U f y) (hxy : x ≤ y) :
    Real.log (U f x) + Real.log (U f y) ≤ 2 * Real.log (U f ((x+y)/2)) := by
  let z := (x+y)/2
  have h₁ : x ≤ z := by dsimp [z]; linarith
  have h₂ : z ≤ y := by dsimp [z]; linarith
  have hz := hy.trans_le (U_anti hf h₂)
  have hm := double_cross hf h₁ (sub_nonneg.mpr h₁)
  rw [add_sub_cancel, show z+(z-x)=y by dsimp [z]; ring] at hm
  have h := Real.log_le_log (mul_pos hx hy) hm
  rw [Real.log_mul hx.ne' hy.ne', Real.log_mul hz.ne' hz.ne', ← two_mul] at h
  exact h

lemma concavity {S : Set ℝ} {g : ℝ → ℝ} (hc : ContinuousOn g S)
    (hv : Convex ℝ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, g x + g y ≤ 2 * g ((x+y)/2)) :
    ConcaveOn ℝ S g := by
  refine ⟨hv,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  let z (u : ℝ) := u*x + (1-u)*y
  let d (u : ℝ) := u*g x + (1-u)*g y - g (z u)
  have zS : MapsTo z (Icc (0:ℝ) 1) S :=
    fun _ hu => hv hx hy hu.1 (sub_nonneg.mpr hu.2) (by ring)
  have hd : ContinuousOn d (Icc 0 1) := by
    exact ContinuousOn.sub (by fun_prop) (hc.comp (by unfold z; fun_prop) zS)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hd
  have bound : d t ≤ 0 := by
    have aux (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
        (ht' : u+v=2*t) (hu' : d u = 0) : d t ≤ 0 := by
      have e : t=(u+v)/2 := by linarith
      have h := hm _ (zS hu) _ (zS hv)
      rw [show (z u+z v)/2=z t by rw [e]; unfold z; ring] at h
      have hh : 2*d t ≤ d u+d v := by
        dsimp only [d]
        rw [e] at h ⊢
        linarith
      linarith [show d v ≤ d t from hmax hv]
    rcases le_total (2*t) 1 with h|h
    · exact aux 0 (2*t) (by simp) ⟨by linarith [ht.1],h⟩ (by ring) (by simp [d,z])
    · exact aux 1 (2*t-1) (by simp) ⟨by linarith, by linarith [ht.2]⟩
        (by ring) (by simp [d,z])
  have h := (show d a ≤ d t from hmax ⟨ha,by linarith⟩).trans bound
  dsimp only [d,z] at h
  rw [show 1-a=b by linarith] at h
  exact sub_nonpos.mp h

end UpperTail

theorem tail_log {f : ℝ → ℝ} (hf : OMA.S_mo_387490.IsLogConcaveDensity f)
    (hc : Continuous (U f)) :
    ConcaveOn ℝ {x : ℝ | 0 < U f x} (fun x => Real.log (U f x)) := by
  refine UpperTail.concavity (hc.continuousOn.log fun x hx => (show 0 < U f x from hx).ne') ?_ ?_
  · apply convex_iff_ordConnected.mpr
    exact ⟨fun _ _ _ hy _ hz => lt_of_lt_of_le hy (U_anti hf hz.2)⟩
  · intro x hx y hy
    rcases le_total x y with h|h
    · exact UpperTail.midpoint hf hx hy h
    · rw [add_comm, add_comm x y]
      exact UpperTail.midpoint hf hy hx h

namespace Half

open Real Filter

variable (P : Q)

lemma ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    P.f y / y ≤ P.f x / x := by
  have h := P.concave.antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
    (a := x) (b := y) ⟨hx.le,hx⟩ ⟨hx.le.trans hxy,hx.trans_le hxy⟩ hxy
  simpa only [slope_def_field, P.f0, sub_zero] using h

lemma tangent {v : ℝ} (hv : 0 < v) :
    ∃ d : ℝ, 0 < d ∧ d * v ≤ P.f v ∧ ∀ x : ℝ, 0 < x → P.f x - P.f v ≤ d * (x-v) := by
  let S := (fun z => (P.f z - P.f v)/(z-v)) '' Ioi v
  have ub {y : ℝ} (hy : 0 ≤ y) (hyv : y < v) :
      ∀ z ∈ S, z ≤ (P.f v - P.f y)/(v-y) := by
    rintro _ ⟨z,hz,rfl⟩
    exact P.concave.slope_anti_adjacent (mem_Ici.mpr hy)
      (mem_Ici.mpr (hv.trans hz).le) hyv hz
  have bound : BddAbove S := ⟨_,ub le_rfl hv⟩
  have mem : (P.f (v+1) - P.f v)/(v+1-v) ∈ S :=
    ⟨v+1, mem_Ioi.mpr (by linarith),rfl⟩
  have lo {y : ℝ} (hy : 0 ≤ y) (hyv : y < v) :
      sSup S * (v-y) ≤ P.f v - P.f y := by
    exact (le_div_iff₀ (sub_pos.mpr hyv)).mp (csSup_le ⟨_,mem⟩ (ub hy hyv))
  refine ⟨sSup S, lt_of_lt_of_le ?_ (le_csSup bound mem), ?_, ?_⟩
  · apply div_pos
    · apply sub_pos.mpr (P.strict (mem_Ici.mpr hv.le) (mem_Ici.mpr (by linarith)) (by linarith))
    · linarith
  · simpa only [P.f0, sub_zero] using lo le_rfl hv
  · intro x hx
    rcases lt_trichotomy x v with h|h|h
    · linarith [lo hx.le h]
    · simp [h]
    · exact (div_le_iff₀ (sub_pos.mpr h)).mp (le_csSup bound ⟨x, mem_Ioi.mpr h,rfl⟩)


def mean : ℝ := ∫ x in Ioi (0:ℝ), P.f x * exp (-x)

lemma idInt : IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1) (by norm_num) (by norm_num)

lemma idMean : (∫ x in Ioi (0:ℝ), x * exp (-x)) = 1 := by
  simpa [show (2:ℝ) - 1 = 1 by norm_num] using Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=1)
    (by norm_num) (by norm_num)

lemma cont : ContinuousOn P.f (Ioi 0) := by
  simpa using P.concave.continuousOn_interior

lemma int : IntegrableOn (fun x : ℝ => P.f x * exp (-x)) (Ioi 0) := by
  have hm := P.pos 1 zero_lt_one
  have hk : IntegrableOn (fun x : ℝ => P.f 1 * (x * exp (-x) + exp (-x))) (Ioi 0) :=
    (idInt.add (integrableOn_exp_neg_Ioi 0)).const_mul _
  apply hk.mono' ((cont P).mul (by fun_prop : ContinuousOn (fun x : ℝ => exp (-x)) (Ioi 0))
    |>.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  change 0 < x at hx
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (P.pos x hx).le (exp_pos _).le)]
  have hx' : P.f x ≤ P.f 1 * (x + 1) := by
    rcases le_total x 1 with h|h
    · nlinarith [P.mono hx.le (show (1:ℝ) ∈ Ici 0 by simp) h]
    · have h' := ratio P zero_lt_one h
      rw [div_one] at h'
      linarith [(div_le_iff₀ hx).mp h']
  nlinarith [mul_le_mul_of_nonneg_right hx' (exp_pos (-x)).le]

lemma positive {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hp : ∀ x > (0:ℝ), 0 < f x) :
    0 < ∫ x in Ioi (0:ℝ), f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hf]
  · refine lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi)) (measure_mono ?_)
    exact fun x hx => ⟨(hp x hx).ne',hx⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (hp x hx).le

lemma mean_pos : 0 < mean P := positive (int P) fun x hx =>
  mul_pos (P.pos x hx) (exp_pos _)

def delta (x : ℝ) := (P.f x - mean P * x) * exp (-x)

lemma delta_int : IntegrableOn (delta P) (Ioi 0) ∧ (∫ x in Ioi 0, delta P x) = 0 := by
  have de : delta P = (fun x => P.f x * exp (-x)) -
      fun x => mean P * (x * exp (-x)) := by
    ext x
    simp only [delta,Pi.sub_apply]
    ring
  have di : IntegrableOn (delta P) (Ioi 0) := by
    rw [de]
    exact (int P).sub (idInt.const_mul _)
  have dz : (∫ x in Ioi 0, delta P x) = 0 := by
    simp only [de, Pi.sub_apply]
    rw [integral_sub (int P) (idInt.const_mul _), integral_const_mul, idMean,
      mul_one]
    exact sub_self _
  exact ⟨di,dz⟩


lemma crossing : ∃ b : ℝ, 0 < b ∧ P.f b = mean P * b := by
  let d (x : ℝ) := (P.f x - mean P * x) * exp (-x)
  have dc : ContinuousOn d (Ioi 0) :=
    ((cont P).sub (by fun_prop : ContinuousOn (fun x => mean P * x) (Ioi 0))).mul
      (by fun_prop)
  have di : IntegrableOn d (Ioi 0) := (delta_int P).1
  have dz : (∫ x in Ioi 0, d x) = 0 := (delta_int P).2
  have le : ∃ x > 0, d x ≤ 0 := by
    by_contra! h
    exact (positive di h).ne' dz
  have ge : ∃ y > 0, 0 ≤ d y := by
    by_contra! h
    have hi := positive di.neg (fun x hx => neg_pos.mpr (h x hx))
    simp [integral_neg,dz] at hi
  obtain ⟨x,hx,hx'⟩ := le
  obtain ⟨y,hy,hy'⟩ := ge
  have sub : Icc (min x y) (max x y) ⊆ Ioi 0 :=
    fun _ ha => lt_of_lt_of_le (lt_min hx hy) ha.1
  obtain ⟨b,hb,he⟩ : (0:ℝ) ∈ d '' Icc (min x y) (max x y) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h] at sub ⊢
      exact intermediate_value_Icc h (dc.mono sub) ⟨hx',hy'⟩
    · rw [min_eq_right h,max_eq_left h] at sub ⊢
      exact intermediate_value_Icc' h (dc.mono sub) ⟨hx',hy'⟩
  exact ⟨b,sub hb,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (exp_pos _).ne')⟩

lemma grad_mono (a : ℝ) {x y : ℝ} (h : x ≤ y) :
    a * exp (a*x) ≤ a * exp (a*y) := by
  rcases le_total 0 a with ha|ha
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)) ha
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h ha)) ha

/-- The graph of the quantile crosses its mean-matched line just once, allowing equality. -/
lemma convex_order (a : ℝ) :
    ∃ b : ℝ, ∀ x > (0:ℝ),
      exp (a*P.f x) ≤ exp (a*(mean P*x)) + b * (P.f x - mean P*x) := by
  obtain ⟨v,hv,he⟩ := crossing P
  refine ⟨a * exp (a * P.f v),fun x hx => ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (a*(mean P*x)-a*P.f x))
    (exp_pos (a*P.f x)).le
  rw [← exp_add,add_sub_cancel] at h
  have h' : a * exp (a*P.f x) * (P.f x-mean P*x) ≤
      a * exp (a * P.f v) * (P.f x-mean P*x) := by
    rcases le_total x v with h|h
    · apply mul_le_mul_of_nonneg_right (grad_mono a (P.mono hx.le hv.le h))
      rw [sub_nonneg]
      have hr := ratio P hx h
      rwa [he,mul_div_cancel_right₀ _ hv.ne',le_div_iff₀ hx] at hr
    · apply mul_le_mul_of_nonpos_right (grad_mono a (P.mono hv.le hx.le h))
      rw [sub_nonpos]
      have hr := ratio P hv h
      rwa [he,mul_div_cancel_right₀ _ hv.ne',div_le_iff₀ hx] at hr
  linarith

lemma linear_integral {s : ℝ} (hs : s < 1) (k : ℝ) :
    (∫ x in Ioi (0:ℝ), k * exp ((s-1)*x)) = k/(1-s) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hs)]
  simp only [mul_zero,exp_zero]
  rw [show s-1 = -(1-s) by ring, neg_div_neg_eq]
  ring

lemma identity {s : ℝ} (hs : s < 1) (v : ℝ) :
    tilt id s v = ENNReal.ofReal (exp (-(s*v))/(1-s)) := by
  unfold tilt
  rw [← linear_integral hs, ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).const_mul _) (by
      filter_upwards with x
      exact mul_nonneg (exp_pos _).le (exp_pos _).le)]
  apply lintegral_congr
  intro x
  simp only [id_eq,← exp_add]
  ring_nf

lemma estimate (a z : ℝ) (ha : a * mean P < 1) :
    tilt P.f a z ≤ ENNReal.ofReal (exp (-(a*z))/(1-a*mean P)) := by
  obtain ⟨b,hb⟩ := convex_order P a
  let k := exp (-(a*z))
  let l (x : ℝ) := k * exp ((a*mean P - 1)*x)
  let g (x : ℝ) := l x + (k*b)*delta P x
  have li : IntegrableOn l (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).const_mul _
  have di := (delta_int P).1.const_mul (k*b)
  have gi : IntegrableOn g (Ioi 0) := li.add di
  have gz : (∫ x in Ioi 0, g x) = exp (-(a*z))/(1-a*mean P) := by
    dsimp only [g]
    rw [integral_add li di, integral_const_mul (k*b), (delta_int P).2, mul_zero, add_zero]
    exact linear_integral ha k
  have bound (x : ℝ) (hx : 0 < x) : exp (-x)*exp (a*(P.f x-z)) ≤ g x := by
    have e : exp (-x)*exp (a*(P.f x-z)) = k * exp (-x) * exp (a*P.f x) := by
      simp only [k,← exp_add]
      ring_nf
    have e' : l x = k * exp (-x) * exp (a*(mean P*x)) := by
      simp only [l,k,← exp_add]
      ring_nf
    rw [e]
    refine (mul_le_mul_of_nonneg_left (hb x hx) (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq ?_
    dsimp only [g]
    rw [e']
    unfold delta
    ring
  have gn : 0 ≤ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (mul_nonneg (exp_pos _).le (exp_pos _).le).trans (bound x hx)
  rw [← gz,ofReal_integral_eq_lintegral_ofReal gi gn]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact ENNReal.ofReal_le_ofReal (bound x hx)

lemma diverges {s : ℝ} (hs : 1 ≤ s) (v : ℝ) : tilt id s v = ∞ := by
  have h : (∫⁻ _ in Ioi (0:ℝ), ENNReal.ofReal (exp (-(s*v)))) = ∞ := by
    rw [setLIntegral_const,volume_Ioi,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']
  apply top_unique
  rw [← h]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [id_eq,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 < x from hx).le]

/- On the lower side of that line, use the slope of a supporting tangent. -/
lemma positive_side {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (h1 : c < 1) :
    ∃ s : ℝ, c / mean P ≤ s ∧ c*v ≤ s*P.f v ∧
      tilt P.f s (P.f v) ≤ ENNReal.ofReal (exp (-(c*v))/(1-c)) := by
  have hm := mean_pos P
  rcases le_total (mean P*v) (P.f v) with hp|hp
  · have e := div_mul_cancel₀ c hm.ne'
    have h : c*v ≤ c/mean P * P.f v := by
      have H := mul_le_mul_of_nonneg_left hp (div_nonneg hc hm.le)
      rwa [← mul_assoc,e] at H
    refine ⟨_,le_rfl,h,(estimate P (c/mean P) (P.f v) (e.trans_lt h1)).trans ?_⟩
    rw [e]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (exp_le_exp.mpr (neg_le_neg h)) (sub_nonneg.mpr h1.le))
  · obtain ⟨d,hd,hdv,ht⟩ := tangent P hv
    have hd' : d ≤ mean P := (mul_le_mul_iff_left₀ hv).mp (hdv.trans hp)
    have e := div_mul_cancel₀ c hd.ne'
    have h : c*v ≤ c/d * P.f v := by
      have H := mul_le_mul_of_nonneg_left hdv (div_nonneg hc hd.le)
      rwa [← mul_assoc,e] at H
    refine ⟨c/d,div_le_div_of_nonneg_left hc hd hd',h,?_⟩
    rw [← identity h1 v]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left (ht x hx) (div_nonneg hc hd.le)).trans_eq ?_
    rw [← mul_assoc,e,id_eq]

lemma one_score (R : Q) {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (h1 : c < 1) :
    score P.f R.f (P.f v) ≤ ENNReal.ofReal (exp (-(c*v))/(1-c)) +
      ENNReal.ofReal (exp (-(c*v))*mean P / (mean P + c*mean R)) := by
  obtain ⟨s,hs,hs',hb⟩ := positive_side P hv hc h1
  have hp := mean_pos P
  have hr := mean_pos R
  have sn := (div_nonneg hc hp.le).trans hs
  have h : -s*mean R < 1 := by nlinarith
  refine (iInf_le _ s).trans (add_le_add hb ((estimate R (-s) (-P.f v) h).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [neg_mul_neg]
  have h' : 0 < 1+c/mean P*mean R := by positivity
  calc
    _ ≤ exp (-(c*v))/(1+c/mean P*mean R) := by
      refine div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg hs')) h' ?_
      linarith [mul_le_mul_of_nonneg_right hs hr.le]
    _ = _ := by field_simp

lemma balance {x y c u : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) (h1 : c < 1)
    (hu : 0 ≤ u) :
    ENNReal.ofReal (u*x/(x+c*y)) + ENNReal.ofReal (u*y/(y+c*x)) ≤
    ENNReal.ofReal (u/(1+c)) + ENNReal.ofReal (u/(1+c)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← sub_nonneg, show u/(1+c) + u/(1+c) - (u*x/(x+c*y)+u*y/(y+c*x)) =
      u*c*(1-c)*(x-y)^2 / ((x+c*y)*(y+c*x)*(1+c)) by field_simp; ring]
  have : 0 < 1 - c := sub_pos.mpr h1
  positivity

lemma both (R : Q) {v c : ℝ} (hv : 0 < v) (hc : 0 ≤ c) (h1 : c < 1) :
    score P.f R.f (P.f v) + score R.f P.f (R.f v) ≤
    2 * (tilt id c v + tilt id (-c) (-v)) := by
  rw [identity h1 v,identity (show -c < 1 by linarith) (-v),neg_mul_neg,sub_neg_eq_add,
    two_mul,add_add_add_comm]
  refine (add_le_add (one_score P R hv hc h1) (one_score R P hv hc h1)).trans ?_
  rw [add_add_add_comm]
  exact add_le_add le_rfl (balance (mean_pos P) (mean_pos R) hc h1 (exp_pos _).le)

lemma flip {s v : ℝ} (hs : 0 ≤ s) (hv : 0 < v) :
    tilt id s v + tilt id (-s) (-v) ≤ tilt id (-s) v + tilt id s (-v) := by
  rw [add_comm]
  apply add_le_add
  · apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hs)
  · apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hs

lemma compare (R : Q) {v : ℝ} (hv : 0 < v) {c : ℝ} (hc : 0 ≤ c) :
    score P.f R.f (P.f v) + score R.f P.f (R.f v) ≤
    2 * (tilt id c v + tilt id (-c) (-v)) := by
  rcases lt_or_ge c 1 with h|h
  · exact both P R hv hc h
  · simp [diverges h v]

end Half

theorem pair (P Q' : Q) (v : ℝ) (hv : 0 < v) :
    score P.f Q'.f (P.f v) + score Q'.f P.f (Q'.f v) ≤
    score id id v + score id id v := by
  rw [← two_mul]
  unfold score
  rw [ENNReal.mul_iInf (by simp)]
  refine le_iInf fun s => ?_
  rcases le_total 0 s with hs | hs
  · exact Half.compare P Q' hv hs
  · have h := Half.flip (neg_nonneg.mpr hs) hv
    rw [neg_neg] at h
    have h' := Half.compare P Q' hv (neg_nonneg.mpr hs)
    rw [neg_neg] at h'
    exact h'.trans (mul_le_mul_right h _)


lemma reach (hf : IsLogConcaveDensity f) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ x, U f x = t := by
  obtain ⟨x,hx⟩ := ((U_lim f).eventually_lt_const ht).exists
  obtain ⟨y,hy⟩ := ((U_start hf).eventually_const_lt ht').exists
  exact intermediate_value_univ x y (U_cont hf) (show t ∈ Icc _ _ from ⟨hx.le,hy.le⟩)

lemma steep (hf : IsLogConcaveDensity f) {x y : ℝ} (hxy : x < y)
    (hx : 0 < U f x) (hx' : U f x < 1) : U f y < U f x := by
  by_contra! h
  have heq := le_antisymm (U_anti hf hxy.le) h
  obtain ⟨z,hz⟩ := ((U_start hf).eventually_const_lt hx').exists
  have hzx : z < x := lt_of_not_ge fun hu => (U_anti hf hu).not_gt hz
  have sl := (tail_log hf (U_cont hf)).slope_anti (show x ∈ {x | 0 < U f x} from hx)
    (a := z) (b := y) ⟨hx.trans hz, hzx.ne⟩ ⟨hx.trans_le h, hxy.ne'⟩ (hzx.trans hxy).le
  simp only [slope_def_field, heq, sub_self, zero_div] at sl
  exact (div_neg_of_pos_of_neg (sub_pos.mpr (Real.log_lt_log hx hz))
    (sub_neg.mpr hzx)).not_ge sl

lemma back (hf : IsLogConcaveDensity f) {x y : ℝ} (hx : 0 < U f x)
    (hx' : U f x < 1) (h : U f x ≤ U f y) : y ≤ x :=
  le_of_not_gt fun hxy => (steep hf hxy hx hx').not_ge h


/-- Invert each positive upper tail, starting at a median. -/
theorem profile (hf : IsLogConcaveDensity f) (m : ℝ) (hm : U f m = 1/2) :
    ∃ P : Q, Measurable P.f ∧ ∀ v : ℝ, 0 ≤ v →
      U f (m + P.f v) = Real.exp (-v) / 2 := by
  have h (v : ℝ) : ∃ z, U f z = Real.exp (-(max v 0)) / 2 :=
    reach hf (by positivity) (by linarith [Real.exp_le_one_iff.mpr (show -(max v 0) ≤ 0 by simp)])
  choose w hw using h
  have pos (v) : 0 < U f (w v) := by rw [hw]; positivity
  have small (v) : U f (w v) < 1 := by
    rw [hw]
    linarith [Real.exp_le_one_iff.mpr (show -(max v 0) ≤ 0 by simp)]
  have zer : w 0 = m := by
    have heq : U f (w 0) = U f m := by simp [hw,hm]
    exact le_antisymm (back hf (by rw [hm]; norm_num) (by rw [hm]; norm_num) heq.ge)
      (back hf (pos 0) (small 0) heq.le)
  have mon : Monotone w := by
    intro a b hab
    apply back hf (pos b) (small b)
    rw [hw,hw]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg
      (max_le_max_right 0 hab))) (by norm_num)
  have str : StrictMonoOn (fun v => w v - m) (Ici (0:ℝ)) := by
    intro x hx y hy hxy
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    apply sub_lt_sub_right
    by_contra! h
    have ha := U_anti hf h
    rw [hw,hw,max_eq_left hx,max_eq_left hy] at ha
    linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
  have hc : ConcaveOn ℝ (Ici (0:ℝ)) (fun v => w v - m) := by
    refine ⟨convex_Ici _, ?_⟩
    intro x hx y hy a b ha hb hab
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    have hv := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    have lg (u : ℝ) (hu : 0 ≤ u) :
        Real.log (U f (w u)) = -u - Real.log 2 := by
      rw [hw, max_eq_left hu, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
    have ht := tail_log hf (U_cont hf)
    have HP : 0 < U f (a * w x + b * w y) :=
      ht.1 (show w x ∈ {x | 0 < U f x} from pos x)
        (show w y ∈ {x | 0 < U f x} from pos y) ha hb hab
    have H := ht.2 (show w x ∈ {x | 0 < U f x} from pos x)
      (show w y ∈ {x | 0 < U f x} from pos y) ha hb hab
    simp only [smul_eq_mul, lg x hx, lg y hy] at H
    have HB := back hf (pos (a*x+b*y)) (small _) ((Real.log_le_log_iff (pos _) HP).mp
      (by rw [lg _ hv]; linarith [congrArg (fun t => t * Real.log 2) hab]))
    simp only [smul_eq_mul]
    linarith [congrArg (fun t => t * m) hab]
  refine ⟨⟨fun v => w v - m, sub_eq_zero.mpr zer, ?_, str.monotoneOn, str, hc⟩,
    mon.measurable.sub_const m, ?_⟩
  · intro x hx
    simpa only [zer, sub_self] using str (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  · intro x hx
    change U f (m+(w x-m)) = _
    rw [add_sub_cancel,hw,max_eq_left hx]

theorem meas_phi (f : ℝ → ℝ) : Measurable (OMA.S_mo_387490.phi f) := by
  let K (s : ℝ) := ∫⁻ y, ENNReal.ofReal (Real.exp (s*y) * f y)
  have e : OMA.S_mo_387490.phi f =
      fun x => ⨅ s : ℝ, ENNReal.ofReal (Real.exp (-(s*x))) * K s := by
    ext x
    unfold OMA.S_mo_387490.phi
    refine iInf_congr fun s => ?_
    unfold K
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      show -(s*x)+s*y=s*(y-x) by ring]
  rw [e]
  apply UpperSemicontinuous.measurable
  refine upperSemicontinuous_iInf (f := fun s x => ENNReal.ofReal (Real.exp (-(s*x))) * K s)
    (fun s => Continuous.upperSemicontinuous ?_)
  have h : Continuous (fun x => ENNReal.ofReal (Real.exp (-(s*x)))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun x => Real.exp (-(s*x))))
  exact h.ennreal_mul continuous_const (fun _ => .inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
    (fun _ => .inr ENNReal.ofReal_ne_top)

namespace Mirror

lemma split (g : ℝ → ℝ≥0∞) : (∫⁻ y, g y) =
    (∫⁻ y in Ioi (0:ℝ), g y) + ∫⁻ y in Ioi (0:ℝ), g (-y) := by
  rw [← lintegral_add_compl g (measurableSet_Ioi (a := (0:ℝ))), compl_Ioi,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
    ← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self ((Iio 0).indicator g)]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  simp [indicator]

lemma right (s x : ℝ) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (s*(y-x)) * OMA.S_mo_387490.laplace y)) =
      (2 : ℝ≥0∞)⁻¹ * tilt id s x := by
  unfold tilt
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by norm_num))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  unfold OMA.S_mo_387490.laplace
  rw [abs_of_pos hy, ← mul_div_assoc, ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm, id_eq, mul_comm (Real.exp _)]

lemma left (s x : ℝ) :
    (∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (s*(-y-x)) * OMA.S_mo_387490.laplace (-y))) =
      (2 : ℝ≥0∞)⁻¹ * tilt id (-s) (-x) := by
  rw [← right]
  apply lintegral_congr
  intro y
  simp only [OMA.S_mo_387490.laplace, abs_neg, show s*(-y-x) = -s*(y- -x) by ring]

end Mirror

theorem laplace_score (x : ℝ) :
    OMA.S_mo_387490.phi OMA.S_mo_387490.laplace x = (2 : ℝ≥0∞)⁻¹ * score id id x := by
  unfold OMA.S_mo_387490.phi score
  rw [ENNReal.mul_iInf (by simp)]
  refine iInf_congr fun s => ?_
  rw [Mirror.split,mul_add,Mirror.right,Mirror.left]


def halfLaw (f : ℝ → ℝ) (m : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi m)).withDensity (fun x => ENNReal.ofReal (f x))

def halfExponential : Measure ℝ := halfLaw (fun x => Real.exp (-x)/2) 0

lemma halfLaw_set (f : ℝ → ℝ) (m : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    halfLaw f m s = ∫⁻ t in s ∩ Ioi m, ENNReal.ofReal (f t) := by
  rw [halfLaw, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma halfLaw_Ioi (hf : IsLogConcaveDensity f) (m x : ℝ) :
    halfLaw f m (Ioi x) = ENNReal.ofReal (U f (max x m)) := by
  rw [halfLaw_set _ _ measurableSet_Ioi, Ioi_inter_Ioi, U,
    ofReal_integral_eq_lintegral_ofReal ((good hf).1.integrableOn) (Eventually.of_forall hf.2.1)]

lemma halfExponential_set {s : Set ℝ} (hs : MeasurableSet s) {r : ℝ} (e : s ∩ Ioi 0 = Ioi r) :
    halfExponential s = ENNReal.ofReal (Real.exp (-r)/2) := by
  rw [halfExponential, halfLaw_set _ _ hs, e,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi r).div_const 2)
      (Eventually.of_forall (fun x => by simp only [Pi.zero_apply]; positivity)),
    integral_div, integral_exp_neg_Ioi]

lemma front (hf : IsLogConcaveDensity f) {m : ℝ} (hm : U f m = 1/2)
    (P : Q) (hw : ∀ v : ℝ, 0 ≤ v → U f (m + P.f v) = Real.exp (-v) / 2)
    {t v : ℝ} (hv : 0 < v) :
    t < m + P.f v ↔ Real.exp (-v) / 2 < U f t := by
  have q : 0 < U f (m+P.f v) := by rw [hw v hv.le]; positivity
  have l : U f (m+P.f v) < 1 := by
    linarith [U_anti hf (show m ≤ m+P.f v by linarith [P.pos v hv])]
  rw [← hw v hv.le]
  exact ⟨fun h => lt_of_not_ge fun hg => h.not_ge (back hf (q.trans_le (U_anti hf h.le)) (lt_of_le_of_lt hg l) hg),
    fun h => lt_of_not_ge fun hg => h.not_ge (U_anti hf hg)⟩


lemma transport (hf : IsLogConcaveDensity f) {m : ℝ} (hm : U f m = 1/2)
    (P : Q) (hP : Measurable P.f)
    (hw : ∀ v : ℝ, 0 ≤ v → U f (m + P.f v) = Real.exp (-v) / 2) :
    halfLaw f m = halfExponential.map (fun v => m + P.f v) := by
  let g := fun v => m + P.f v
  have mp : Measurable g := measurable_const.add hP
  have mu (x : ℝ) : halfLaw f m (Ioi x) = halfExponential.map g (Ioi x) := by
    rw [halfLaw_Ioi hf, Measure.map_apply mp measurableSet_Ioi]
    have hb : MeasurableSet (g ⁻¹' Ioi x) := mp measurableSet_Ioi
    rcases le_total x m with h|h
    · rw [max_eq_right h, hm, halfExponential_set hb (r := 0), neg_zero, Real.exp_zero]
      ext v
      refine and_iff_right_of_imp (fun (hv : 0 < v) => ?_)
      change x < m + P.f v
      linarith [P.pos v hv]
    rw [max_eq_left h]
    by_cases hx : 0 < U f x
    · let r := - Real.log (2 * U f x)
      have hr : 0 ≤ r := neg_nonneg.mpr (Real.log_nonpos (by positivity)
        (by linarith [U_anti hf h]))
      have hr' : Real.exp (-r)/2 = U f x := by
        rw [show -r = Real.log (2*U f x) by simp [r], Real.exp_log (by positivity)]
        ring
      rw [halfExponential_set hb (r := r),hr']
      ext v
      change (x < m + P.f v ∧ 0 < v) ↔ r < v
      constructor
      · rintro ⟨hv,hv'⟩
        have t := (front hf hm P hw hv').mp hv
        have hlt : Real.exp (-v) < Real.exp (-r) := by linarith
        exact neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hlt)
      · intro hv
        have hv' := hr.trans_lt hv
        refine ⟨(front hf hm P hw hv').mpr ?_,hv'⟩
        linarith [Real.exp_lt_exp.mpr (neg_lt_neg hv)]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hx), halfExponential, halfLaw_set _ _ hb]
      have ht : g ⁻¹' Ioi x ∩ Ioi 0 = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro v ⟨hv,hv'⟩
        exact hx (lt_of_le_of_lt (by positivity) ((front hf hm P hw hv').mp hv))
      rw [ht, setLIntegral_empty]
  have : IsFiniteMeasure (halfLaw f m) := by
    constructor
    rw [halfLaw_set _ _ MeasurableSet.univ,univ_inter, ← ofReal_integral_eq_lintegral_ofReal
      ((good hf).1.integrableOn) (Eventually.of_forall hf.2.1)]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_Ioc
  intro a b hab
  have hv := Ioi_subset_Ioi hab.le
  rw [← Ioi_sdiff_Ioi,measure_sdiff hv measurableSet_Ioi.nullMeasurableSet
      (measure_ne_top _ _),measure_sdiff hv measurableSet_Ioi.nullMeasurableSet
        (by rw [←mu]; exact measure_ne_top _ _),mu,mu]


lemma reflects (hf : IsLogConcaveDensity f) : IsLogConcaveDensity (fun x => f (-x)) := by
  refine ⟨hf.1.comp measurable_neg, fun x => hf.2.1 _, ?_, ?_⟩
  · intro x y t ha hb
    dsimp only
    rw [show -((1-t)*x+t*y) = (1-t)*(-x)+t*(-y) by ring]
    exact hf.2.2.1 _ _ _ ha hb
  · exact (lintegral_neg_eq_self (μ := volume) (fun x => ENNReal.ofReal (f x))).trans hf.2.2.2

lemma reflected_mid (hf : IsLogConcaveDensity f) {m : ℝ} (hm : U f m = 1/2) :
    U (fun x => f (-x)) (-m) = 1/2 := by
  have ht := intervalIntegral.integral_Iic_add_Ioi (b := m)
    (good hf).1.integrableOn (good hf).1.integrableOn
  rw [(good hf).2, show (∫ t in Ioi m, f t) = 1/2 from hm,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm] at ht
  have he : U (fun x => f (-x)) (-m) = ∫ t in Iio m, f t := by
    rw [U, ← integral_indicator measurableSet_Iio,
      ← integral_neg_eq_self ((Iio m).indicator f), ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [indicator, neg_lt]
  linarith

theorem split_at (m : ℝ) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y, g y) = (∫⁻ y in Ioi m, g y) + ∫⁻ y in Ioi (-m), g (-y) := by
  rw [← lintegral_add_compl g (measurableSet_Ioi (a := m)), compl_Ioi,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm,
    ← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self ((Iio m).indicator g)]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro y
  simp [indicator, neg_lt]


def Coupled (f : ℝ → ℝ) (m : ℝ) (P R : ℝ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ≥0∞, Measurable g →
    (∫⁻ y, g y * ENNReal.ofReal (f y)) =
    (∫⁻ v, g (m + P v) ∂halfExponential) + ∫⁻ v, g (m - R v) ∂halfExponential

lemma toHalf {f : ℝ → ℝ} (mf : Measurable f) (m : ℝ)
    {g : ℝ → ℝ≥0∞} (mg : Measurable g) :
    (∫⁻ y in Ioi m, g y * ENNReal.ofReal (f y)) = ∫⁻ y, g y ∂halfLaw f m := by
  rw [halfLaw, lintegral_withDensity_eq_lintegral_mul _ mf.ennreal_ofReal mg]
  exact lintegral_congr fun y => mul_comm _ _

theorem coupling (hf : IsLogConcaveDensity f) :
    ∃ (m : ℝ) (P R : Q), Measurable P.f ∧ Measurable R.f ∧ Coupled f m P.f R.f := by
  obtain ⟨m,hm⟩ := reach hf (t := 1/2) (by norm_num) (by norm_num)
  obtain ⟨P,hP,hw⟩ := profile hf m hm
  obtain ⟨R,hR,hr⟩ := profile (reflects hf) (-m) (reflected_mid hf hm)
  refine ⟨m,P,R,hP,hR,?_⟩
  intro g mg
  rw [split_at m, toHalf hf.1 m mg, toHalf (reflects hf).1 (-m) (show Measurable (fun y : ℝ => g (-y)) from mg.comp measurable_neg),
    transport hf hm P hP hw, transport (reflects hf) (reflected_mid hf hm) R hR hr,
    lintegral_map (g := fun v => m + P.f v) mg (measurable_const.add hP),
    lintegral_map (g := fun v => -m + R.f v) (show Measurable (fun y : ℝ => g (-y)) from mg.comp measurable_neg) (measurable_const.add hR)]
  simp only [neg_add, neg_neg, sub_eq_add_neg]


theorem laplace_coupling : Coupled laplace 0 id id := by
  intro g mg
  have mm : Measurable (fun v : ℝ => Real.exp (-v)/2) := by fun_prop
  simp only [id_eq,zero_add,zero_sub]
  rw [Mirror.split, halfExponential, ← toHalf mm _ mg, ← toHalf mm _
    (show Measurable (fun y : ℝ => g (-y)) from mg.comp measurable_neg)]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [laplace, abs_of_pos hv]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [laplace, abs_neg, abs_of_pos hv]

lemma expo_halfExponential (g : ℝ → ℝ) (hg : Measurable g) (s a : ℝ) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (s * (g v - a))) ∂halfExponential) =
      (2 : ℝ≥0∞)⁻¹ * tilt g s a := by
  have mm : Measurable (fun v : ℝ => Real.exp (-v)/2) := by fun_prop
  rw [halfExponential, ← toHalf mm _ (by fun_prop), tilt,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by norm_num))]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl


lemma phi_score {m : ℝ} {P R : ℝ → ℝ} (hP : Measurable P) (hR : Measurable R)
    (hp : Coupled f m P R) (x : ℝ) :
    phi f (m + x) = (2 : ℝ≥0∞)⁻¹ * score P R x := by
  rw [phi, score, ENNReal.mul_iInf (by simp)]
  apply iInf_congr
  intro s
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hp (fun y => ENNReal.ofReal (Real.exp (s*(y-(m+x))))) (by fun_prop), mul_add,
    ← expo_halfExponential P hP, ← expo_halfExponential R hR]
  simp only [show ∀ y : ℝ, m + y - (m+x) = y-x from fun y => by ring,
    show ∀ y : ℝ, s * (m - y - (m+x)) = -s * (y - -x) from fun y => by ring]

lemma phi_reverse {m : ℝ} {P R : ℝ → ℝ} (hP : Measurable P) (hR : Measurable R)
    (hp : Coupled f m P R) (x : ℝ) :
    phi f (m - x) = (2 : ℝ≥0∞)⁻¹ * score R P x := by
  rw [sub_eq_add_neg, phi_score hP hR hp,score,score]
  congr 1
  apply le_antisymm
  · refine le_iInf fun s => iInf_le_of_le (-s) ?_
    simp [add_comm]
  · refine le_iInf fun s => iInf_le_of_le (-s) ?_
    simp [add_comm]


/-- A pointwise comparison for each pair of equally extreme quantiles. -/
theorem paired_value {m : ℝ} {P R : Q} (hP : Measurable P.f) (hR : Measurable R.f)
    (hp : Coupled f m P.f R.f) (v : ℝ) (hv : 0 < v) :
    phi f (m + P.f v) + phi f (m - R.f v) ≤
    phi laplace v + phi laplace (-v) := by
  have he := phi_reverse measurable_id measurable_id laplace_coupling v
  rw [zero_sub] at he
  rw [phi_score hP hR hp, phi_reverse hP hR hp, he, laplace_score,
    ← mul_add, ← mul_add]
  exact mul_le_mul_right (pair P R v hv) _

lemma paired_integral {m : ℝ} {P R : ℝ → ℝ} (hP : Measurable P)
    (hp : Coupled f m P R) :
    bConst f = ∫⁻ v, phi f (m + P v) + phi f (m - R v) ∂halfExponential := by
  rw [bConst, hp _ (meas_phi _), lintegral_add_left (by
    exact (meas_phi f).comp (show Measurable (fun v => m+P v) from measurable_const.add hP))]

theorem extremal (f : ℝ → ℝ) (hf : IsLogConcaveDensity f) :
    bConst f ≤ bConst laplace := by
  obtain ⟨m,P,R,hP,hR,hp⟩ := coupling hf
  rw [paired_integral hP hp, paired_integral measurable_id laplace_coupling]
  apply lintegral_mono_ae
  have hv : ∀ᵐ v : ℝ ∂halfExponential, 0 < v :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hv] with v hv
  simpa only [id_eq, zero_add, zero_sub] using paired_value hP hR hp v hv

end
end PairedQuantiles

theorem OMA.solution : type_of% @OMA.S_mo_387490.main := by
  exact PairedQuantiles.extremal

