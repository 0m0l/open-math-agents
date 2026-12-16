import OMAStatements.S_mo_421572
import Mathlib
open MeasureTheory Metric Filter Set OMA.S_mo_421572
open scoped ENNReal NNReal ContDiff Topology
noncomputable section
namespace Aux
variable {d : ℕ}
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def D (f : E d → ℝ) (v x : E d) := 2 * f x - f (x + v) - f (x - v)

lemma mvt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E d → F} (hf : Differentiable ℝ f) {K : ℝ} (hK : ∀ x, ‖fderiv ℝ f x‖ ≤ K)
    (x y : E d) : ‖f y - f x‖ ≤ K * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf z) (fun z _ => hK z)
    convex_univ (mem_univ x) (mem_univ y)

structure Shape (L : E d →L[ℝ] ℝ) (f : E d → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  smooth : ContDiff ℝ ∞ f
  inner : ∀ x, ‖x‖ < 5 → f x = L x
  outer : ∀ x, 6 ≤ ‖x‖ → f x = 0
  bd : ∀ x, ‖f x‖ ≤ K
  diff : ∀ v x, ‖D f v x‖ ≤ K * ‖v‖ ^ 2

lemma quadratic {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) {K : ℝ}
    (hB : ∀ x y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y-x‖) (v x : E d) :
    ‖D f v x‖ ≤ K * ‖v‖ ^ 2 := by
  let g : E d → ℝ := fun y => f y - f (y + v)
  have dg (y : E d) : HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f (y+v)) y := by
    have H := hf.differentiable (by simp)
    exact (H y).hasFDerivAt.sub (by
      simpa [Function.comp_def] using (H (y+v)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).add_const v))
  have hg (y : E d) : ‖fderiv ℝ g y‖ ≤ K * ‖v‖ := by
    rw [(dg y).fderiv, norm_sub_rev]
    simpa using hB y (y+v)
  have H := mvt (fun y => (dg y).differentiableAt) hg (x-v) x
  rw [sub_sub_cancel] at H
  rw [show D f v x = g x - g (x-v) by simp [D,g]; ring, sq, ← mul_assoc]
  exact H

lemma lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E d → F}
    (hc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    ∃ B, ∀ x y, ‖g y - g x‖ ≤ B * ‖y - x‖ := by
  obtain ⟨B,hB⟩ := (HasCompactSupport.fderiv ℝ hc).exists_bound_of_continuous
    (hg.continuous_fderiv (by simp))
  exact ⟨B,mvt (hg.differentiable (by simp)) hB⟩

lemma cs {f : E d → ℝ} (hc : HasCompactSupport f) : HasCompactSupport (fderiv ℝ f) :=
  HasCompactSupport.fderiv ℝ hc
lemma lip2 {f : E d → ℝ} (hc : HasCompactSupport (fderiv ℝ f))
    (hd : ContDiff ℝ ∞ (fderiv ℝ f)) :
    ∃ B, ∀ x y, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B * ‖y - x‖ :=
  lip hc hd

lemma mkShape (L : E d →L[ℝ] ℝ) (f : E d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hi : ∀ x, ‖x‖ < 5 → f x = L x)
    (ho : ∀ x, 6 ≤ ‖x‖ → f x = 0) : ∃ K, Shape L f K := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨B,hB⟩ := lip2 (cs hc) hd
  refine ⟨1 + |A| + |B|, by positivity,hf,hi,ho,?_,quadratic hf ?_⟩
  · intro x
    linarith [hA x, le_abs_self A, abs_nonneg B]
  · intro x y
    exact (hB x y).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B, abs_nonneg A]) (norm_nonneg _))

lemma shape (L : E d →L[ℝ] ℝ) : ∃ f K, Shape L f K := by
  let b : ContDiffBump (0 : E d) := ⟨5, 6, by norm_num, by norm_num⟩
  let f : E d → ℝ := fun x => b x * L x
  refine ⟨f,mkShape L f ?_ ?_ ?_ ?_⟩
  · exact (b.contDiff (n := ⊤)).mul L.contDiff
  · exact HasCompactSupport.mul_right (f' := (L : E d → ℝ)) b.hasCompactSupport
  · intro x hx
    dsimp [f]
    rw [b.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx.le), one_mul]
  · intro x hx
    dsimp [f]
    rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hx), zero_mul]

variable {p q : ℝ≥0∞} {r h K : ℝ} {f : E d → ℝ} {L : E d →L[ℝ] ℝ}
def W (d : ℕ) (p : ℝ≥0∞) (r : ℝ) :=
  (volume (ball (0 : E d) r)) ^ (1 / p.toReal)
def a (d : ℕ) (p : ℝ≥0∞) (r : ℝ) := (W d p r).toReal⁻¹
lemma wp (d : ℕ) (p : ℝ≥0∞) (hr : 0 < r) : 0 < (W d p r).toReal := by
  unfold W
  rw [← ENNReal.toReal_rpow]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne'
    measure_ball_ne_top) _
lemma ap (d : ℕ) (p : ℝ≥0∞) (hr : 0 < r) : 0 < a d p r := inv_pos.mpr (wp d p hr)
lemma aw (d : ℕ) (p : ℝ≥0∞) (hr : 0 < r) :
    ENNReal.ofReal (a d p r) * W d p r = 1 := by
  have H := ENNReal.toReal_pos_iff.mp (wp d p hr)
  rw [a, ENNReal.ofReal_inv_of_pos (wp d p hr), ENNReal.ofReal_toReal H.2.ne,
    ENNReal.inv_mul_cancel H.1.ne' H.2.ne]

def M (d : ℕ) (p : ℝ≥0∞) := (7 ^ Module.finrank ℝ (E d) : ℝ) ^ (1 / p.toReal)
lemma scale (d : ℕ) (p : ℝ≥0∞) (_hr : 0 < r) :
    W d p (7*r) = ENNReal.ofReal (M d p) * W d p r := by
  unfold W M
  rw [Measure.addHaar_ball_mul_of_pos volume _ (by norm_num : (0:ℝ) < 7),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
lemma ind (hp : 1 ≤ p) (hr : 0 < r) (z : E d) (t : ℝ) :
    eLpNorm ((ball z r).indicator (fun _ => t)) p volume = ‖t‖ₑ * W d p r := by
  rw [eLpNorm_indicator_const' measurableSet_ball (measure_ball_pos _ _ hr).ne'
    (one_pos.trans_le hp).ne', Measure.addHaar_ball_center]
  rfl

lemma localBd (hp : 1 ≤ p) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ x, ‖f x‖ ≤ a d p r * t) (hz : ∀ x, 7*r ≤ ‖x‖ → f x = 0) :
    eLpNorm f p volume ≤ ENNReal.ofReal (M d p * t) := by
  have ha := ap d p hr
  have hm : 0 < M d p := by unfold M; positivity
  refine (eLpNorm_mono (g := (ball (0 : E d) (7*r)).indicator (fun _ => a d p r * t))
    (fun x => ?_)).trans ?_
  · by_cases hx : x ∈ ball (0 : E d) (7*r)
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (by positivity : 0 ≤ a d p r * t)]
      exact hb x
    · simp [mem_ball] at hx
      simp [hz x hx]
  rw [ind hp (by positivity), Real.enorm_of_nonneg (by positivity), scale d p hr,
    ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hm.le]
  calc
    _ = (ENNReal.ofReal (a d p r) * W d p r) *
        (ENNReal.ofReal (M d p) * ENNReal.ofReal t) := by ring
    _ ≤ _ := by rw [aw d p hr, one_mul]

def atom (p : ℝ≥0∞) (f : E d → ℝ) (r : ℝ) (x : E d) :=
  a d p r * r * f (r⁻¹ • x)
lemma ns (hr : 0 < r) (x : E d) : ‖r⁻¹ • x‖ = ‖x‖ / r := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
lemma out (H : Shape L f K) (hr : 0 < r) (x : E d) (hx : 6*r ≤ ‖x‖) :
    atom p f r x = 0 := by
  rw [atom,H.outer _ (by rw [ns hr]; exact (le_div_iff₀ hr).mpr hx),mul_zero]
lemma inside (H : Shape L f K) (hr : 0 < r) (x : E d) (hx : ‖x‖ < 5*r) :
    atom p f r x = a d p r * L x := by
  rw [atom,H.inner _ (by rw [ns hr]; exact (div_lt_iff₀ hr).mpr hx), map_smul, smul_eq_mul]
  field_simp

lemma smooth (H : Shape L f K) : ContDiff ℝ ∞ (atom p f r) := by
  unfold atom
  apply ContDiff.mul contDiff_const
  exact H.smooth.comp (g := f) (f := fun x : E d => r⁻¹ • x) (by fun_prop)
lemma size (H : Shape L f K) (hp : 1 ≤ p) (hr : 0 < r) :
    eLpNorm (atom p f r) p volume ≤ ENNReal.ofReal (M d p * (r*K)) := by
  have hk := H.pos
  have ha := ap d p hr
  apply localBd hp hr (by positivity)
  · intro x
    rw [atom, norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ a d p r * r),mul_assoc]
    gcongr
    exact H.bd _
  · intro x hx
    exact out H hr x (by linarith)
lemma small (H : Shape L f K) (hp : 1 ≤ p) (hr : 0 < r)
    (v : E d) (hv : ‖v‖ ≤ h) (hh : h ≤ r) :
    eLpNorm (D (atom p f r) v) p volume ≤ ENNReal.ofReal (M d p * (K * (h^2/r))) := by
  have hk := H.pos
  have ha := ap d p hr
  apply localBd hp hr (by positivity)
  · intro x
    rw [show D (atom p f r) v x = a d p r * r * D f (r⁻¹ • v) (r⁻¹ • x) by
          simp only [D,atom,smul_add,smul_sub]; ring,
        norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ a d p r * r)]
    refine (mul_le_mul_of_nonneg_left (H.diff _ _) (by positivity : 0 ≤ a d p r * r)).trans ?_
    rw [ns hr,show a d p r * (K * (h^2/r)) = a d p r * r * (K * (h/r)^2) by field_simp]
    gcongr
  · intro x hx
    rw [D,out H hr x (by linarith),
      out H hr _ (by have u := norm_sub_norm_le x (-v); simp at u; linarith : 6*r ≤ ‖x+v‖),
      out H hr _ (by linarith [norm_sub_norm_le x v] : 6*r ≤ ‖x-v‖)]
    ring

lemma large (hf : Continuous f) (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t)
    (hb : eLpNorm f p volume ≤ ENNReal.ofReal t) (v : E d) :
    eLpNorm (D f v) p volume ≤ ENNReal.ofReal (4*t) := by
  let g := fun w : E d => fun x => f (x+w)
  have mg (w) : AEStronglyMeasurable (g w) volume :=
    (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have eg (w) : eLpNorm (g w) p volume ≤ ENNReal.ofReal t :=
    (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (measurePreserving_add_right volume w)).le.trans hb
  have m := hf.aestronglyMeasurable (μ := volume)
  rw [show D f v = f + f - g v - g (-v) by ext x; simp [D,g,two_mul,sub_eq_add_neg]]
  refine (eLpNorm_sub_le ((m.add m).sub (mg v)) (mg (-v)) hp).trans ?_
  refine (add_le_add ((eLpNorm_sub_le (m.add m) (mg v) hp).trans
    (add_le_add ((eLpNorm_add_le m m hp).trans (add_le_add hb hb)) (eg v))) (eg (-v))).trans ?_
  rw [show 4*t = t+t+t+t by ring, ENNReal.ofReal_add (by positivity) ht,
    ENNReal.ofReal_add (by positivity) ht, ENNReal.ofReal_add ht ht]

def kernel (r h : ℝ) := h * r / (h+r)^2
lemma kp (hr : 0 < r) (hh : 0 < h) : 0 < kernel r h := by unfold kernel; positivity
lemma kl (hr : 0 < r) (hh : 0 < h) : kernel r h ≤ 1 := by
  unfold kernel
  rw [div_le_iff₀ (by positivity)]
  nlinarith
def B (d : ℕ) (p : ℝ≥0∞) (K : ℝ) := 16 * M d p * K
lemma bp (d : ℕ) (p : ℝ≥0∞) (hk : 0 < K) : 0 < B d p K := by unfold B M; positivity
lemma bound (H : Shape L f K) (hp : 1 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (v : E d) (hv : ‖v‖ ≤ h) :
    eLpNorm (D (atom p f r) v) p volume ≤ ENNReal.ofReal (B d p K * kernel r h * h) := by
  have hk := H.pos
  have hm : 0 < M d p := by unfold M; positivity
  rcases le_total h r with u|u
  · refine (small H hp hr v hv u).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold B kernel
    field_simp
    nlinarith
  · refine (large (smooth H).continuous hp (by positivity) (size H hp hr) v).trans
      (ENNReal.ofReal_le_ofReal ?_)
    unfold B kernel
    field_simp
    nlinarith

lemma ft {u v : ℝ} (hu : u ≤ v) (F G : ℝ → ℝ)
    (hg : ∀ x ∈ Icc u v, 0 ≤ G x) (hc : ContinuousOn G (Icc u v))
    (hd : ∀ x ∈ Icc u v, HasDerivAt F (G x) x) :
    (∫⁻ x in Ioc u v, ENNReal.ofReal (G x)) = ENNReal.ofReal (F v - F u) := by
  have hi : IntervalIntegrable G volume u v := hc.intervalIntegrable_of_Icc hu
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hu] : ∀ x ∈ uIcc u v,
    HasDerivAt F (G x) x) hi, intervalIntegral.integral_of_le hu,
    ofReal_integral_eq_lintegral_ofReal hi.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hg x (Ioc_subset_Icc_self hx)

lemma ik (hr : 0 < r) :
    (∫⁻ x in Ioc (0:ℝ) 1, ENNReal.ofReal (r/(x+r)^2)) ≤ 1 := by
  have hx (x : ℝ) (u : x ∈ Icc (0:ℝ) 1) : 0 < x+r := add_pos_of_nonneg_of_pos u.1 hr
  rw [ft zero_le_one (fun x => x/(x+r)) (fun x => r/(x+r)^2) (fun x _ => by positivity)
    (continuousOn_const.div (by fun_prop) (fun x u => pow_ne_zero _ (hx x u).ne')) (by
      intro x u
      have hd := (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const r) (hx x u).ne'
      simpa only [Pi.div_def,one_mul,mul_one,add_sub_cancel_left] using hd)]
  simp only [zero_div,sub_zero,ENNReal.ofReal_le_one]
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma il {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) :
    (∫⁻ x in Ioc u v, 1 / ENNReal.ofReal x) = ENNReal.ofReal (Real.log v - Real.log u) := by
  have hx (x : ℝ) (h : x ∈ Icc u v) : 0 < x := hu.trans_le h.1
  rw [← ft hv Real.log (fun x => x⁻¹) (fun x h => inv_nonneg.mpr (hx x h).le)
    (by fun_prop (disch := exact fun x h => (hx x h).ne'))
    (fun x h => Real.hasDerivAt_log (hx x h).ne')]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro x h
  dsimp only
  rw [one_div,ENNReal.ofReal_inv_of_pos (hu.trans h.1)]

lemma upper {g : ℝ → ℝ≥0∞} (hq : 1 ≤ q) (qt : q ≠ ⊤)
    (hr : 0 < r) {T : ℝ} (ht : 0 < T)
    (hg : ∀ h, 0 < h → g h ≤ ENNReal.ofReal (T * kernel r h)) :
    besovSemiNorm g q ≤ ENNReal.ofReal T := by
  have hq' : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono qt hq
  have qp : 0 < q.toReal := by linarith
  let A := ENNReal.ofReal T ^ q.toReal
  have hi : (∫⁻ h in Ioc (0:ℝ) 1, g h ^ q.toReal / ENNReal.ofReal h) ≤ A := by
    refine le_trans (b := ∫⁻ h in Ioc (0:ℝ) 1, A * ENNReal.ofReal (r/(h+r)^2)) ?_ ?_
    · apply setLIntegral_mono' measurableSet_Ioc
      intro x hx
      have xp := hx.1
      have u := hg x xp
      rw [ENNReal.ofReal_mul ht.le] at u
      have w := ENNReal.rpow_le_rpow u qp.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ qp.le] at w
      refine (ENNReal.div_le_div_right (w.trans (mul_le_mul_right
        (ENNReal.rpow_le_self_of_le_one (ENNReal.ofReal_le_one.mpr (kl hr xp)) hq') _)) _).trans ?_
      rw [mul_div_assoc, ← ENNReal.ofReal_div_of_pos xp]
      unfold A kernel
      rw [show x*r/(x+r)^2/x = r/(x+r)^2 by field_simp]
    · rw [lintegral_const_mul' _ _ (by unfold A; finiteness)]
      simpa using mul_le_mul_right (ik hr) A
  rw [besovSemiNorm, if_neg qt]
  refine (ENNReal.rpow_le_rpow hi (by positivity : 0 ≤ 1/q.toReal)).trans ?_
  unfold A
  rw [← ENNReal.rpow_mul, mul_one_div_cancel qp.ne', ENNReal.rpow_one]

lemma lowInt {g : ℝ → ℝ≥0∞} (hq : 1 ≤ q) (qt : q ≠ ⊤)
    {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (hv' : v ≤ 1)
    (hg : ∀ h ∈ Ioc u v, 1 ≤ g h) :
    ENNReal.ofReal (Real.log v - Real.log u) ^ (1/q.toReal) ≤ besovSemiNorm g q := by
  rw [besovSemiNorm, if_neg qt, ← il hu hv]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  refine le_trans ?_ (lintegral_mono_set (Ioc_subset_Ioc hu.le hv'))
  apply setLIntegral_mono' measurableSet_Ioc
  intro x hx
  exact ENNReal.div_le_div_right (ENNReal.one_le_rpow (hg x hx) (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' qt)) _

def first (p : ℝ≥0∞) (f : E d → ℝ) (h : ℝ) :=
  (⨆ v : E d, ⨆ _ : ‖v‖ ≤ h, eLpNorm (fun x => f (x+v) - f x) p volume) / ENNReal.ofReal h
def second (p : ℝ≥0∞) (f : E d → ℝ) (h : ℝ) :=
  (⨆ v : E d, ⨆ _ : ‖v‖ ≤ h, eLpNorm (D f v) p volume) / ENNReal.ofReal h
def grad (p : ℝ≥0∞) (f : E d → ℝ) (h : ℝ) :=
  ⨆ v : E d, ⨆ _ : ‖v‖ ≤ h, eLpNorm (fun x => fderiv ℝ f (x+v) - fderiv ℝ f x) p volume
lemma second_le (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ v, ‖v‖ ≤ h → eLpNorm (D f v) p volume ≤ ENNReal.ofReal (t*h)) :
    second p f h ≤ ENNReal.ofReal t := by
  rw [second, ENNReal.div_le_iff (by positivity) (by finiteness), ← ENNReal.ofReal_mul ht]
  exact iSup_le fun v => iSup_le (hu v)

variable {e : E d}
def core (e : E d) (r : ℝ) := ball ((3*r) • e) r
lemma ne (he : ‖e‖ = 1) (hh : 0 < h) : ‖h • e‖ = h := by
  rw [norm_smul,Real.norm_of_nonneg hh.le,he,mul_one]
lemma geo (he : ‖e‖ = 1) (hr : 0 < r) {x : E d} (hx : x ∈ core e r) :
    2*r < ‖x‖ ∧ ‖x‖ < 4*r := by
  rw [core,mem_ball,dist_eq_norm] at hx
  have t := ne he (show 0 < 3*r by positivity)
  have w := norm_sub_norm_le ((3*r) • e) x
  rw [norm_sub_rev] at w
  constructor <;> linarith [norm_sub_norm_le x ((3*r) • e)]

def test (b : Bool) (f : E d → ℝ) (e : E d) (h : ℝ) (x : E d) :=
  if b then (fderiv ℝ f x - fderiv ℝ f (x+h • e)) e else h⁻¹ * (f (x+h • e) - f x)
def val (b : Bool) (p : ℝ≥0∞) (f : E d → ℝ) :=
  if b then grad p f else first p f
lemma test_le (b : Bool) (he : ‖e‖ = 1) (hh : 0 < h) :
    eLpNorm (test b f e h) p volume ≤ val b p f h := by
  cases b
  · change eLpNorm (h⁻¹ • (fun x => f (x+h • e) - f x)) p volume ≤ first p f h
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos hh,
      first,ENNReal.div_eq_inv_mul]
    apply mul_le_mul_right
    exact le_iSup₂_of_le (h • e) (ne he hh).le le_rfl
  · change _ ≤ grad p f h
    unfold grad
    refine le_iSup₂_of_le (h • e) (ne he hh).le (eLpNorm_mono ?_)
    intro x
    simp only [test, if_true]
    exact ((fderiv ℝ f x - fderiv ℝ f (x+h • e)).le_opNorm e).trans
      (by rw [he,mul_one,norm_sub_rev])

def plane (L : E d →L[ℝ] ℝ) (f : E d → ℝ) (r s : ℝ) :=
  ∀ x, r < ‖x‖ → ‖x‖ < 5*r → f x = s * L x
lemma plane_test {s : ℝ} (he : ‖e‖ = 1) (hl : L e = 1) (hr : 0 < r)
    (hf : plane L f r s) (b : Bool) (hh : 0 < h)
    (hb : if b then (∀ y, h - 4*r < ‖y‖ → f y = 0) else h ≤ r)
    {x : E d} (hx : x ∈ core e r) : test b f e h x = s := by
  obtain ⟨u,v⟩ := geo he hr hx
  have t := ne he hh
  cases b
  · change h ≤ r at hb
    have w := norm_sub_norm_le x (-(h • e))
    rw [norm_neg,sub_neg_eq_add] at w
    simp only [test, Bool.false_eq_true, if_false, hf x (by linarith) (by linarith),
      hf (x+h • e) (by linarith) (by linarith [norm_add_le x (h • e)]),map_add,map_smul,hl,smul_eq_mul]
    field_simp
    ring
  · change ∀ y, h - 4*r < ‖y‖ → f y = 0 at hb
    have w := norm_sub_norm_le (h • e) (-x)
    rw [norm_neg,sub_neg_eq_add, add_comm] at w
    have a1 : f =ᶠ[𝓝 x] ⇑(s • L) := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds
        (show r < ‖x‖ by linarith) (show ‖x‖ < 5*r by linarith))] with y hy
      exact hf y hy.1 hy.2
    have a2 : f =ᶠ[𝓝 (x+h • e)] (fun _ => (0:ℝ)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
        (show h-4*r < ‖x+h • e‖ by linarith))] with y hy
      exact hb y hy
    simp only [test,if_true,a1.fderiv_eq,a2.fderiv_eq,(s • L).hasFDerivAt.fderiv]
    simp [hl]

lemma on_ball (hp : 1 ≤ p) (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (ht : ∀ x ∈ core e r, f x = s) :
    ENNReal.ofReal s * W d p r ≤ eLpNorm f p volume := by
  rw [← Real.enorm_of_nonneg hs, ← ind hp hr ((3*r) • e)]
  apply eLpNorm_mono
  intro x
  by_cases hx : x ∈ ball ((3*r) • e) r
  · rw [indicator_of_mem hx,ht x hx]
  · rw [indicator_of_notMem hx,norm_zero]; exact norm_nonneg _

lemma one_low (H : Shape L f K) (hp : 1 ≤ p) (he : ‖e‖ = 1) (hl : L e = 1)
    (hr : 0 < r) (b : Bool) (hh : 0 < h) (hb : if b then 10*r ≤ h else h ≤ r) :
    1 ≤ val b p (atom p f r) h := by
  refine le_trans ?_ (test_le b he hh)
  have pl : plane L (atom p f r) r (a d p r) := fun x _ => inside H hr x
  rw [← aw d p hr]
  apply on_ball (e := e) hp hr (ap d p hr).le
  intro x hx
  refine plane_test he hl hr pl b hh ?_ hx
  cases b
  · exact hb
  change 10*r ≤ h at hb
  change ∀ y, h - 4*r < ‖y‖ → atom p f r y = 0
  intro y hy
  exact out H hr y (by linarith)

lemma compact {R : ℝ} (hz : ∀ x, R ≤ ‖x‖ → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E d) R)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hz x h.le)

def assumptionBd (d : ℕ) (b : Bool) (p q : ℝ≥0∞) (C : ℝ≥0) :=
  ∀ F : E d → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    besovSemiNorm (val b p F) q ≤ (C : ℝ≥0∞) * besovNorm d p q F

lemma finiteQ (H : Shape L f K) (hp : 1 ≤ p) (he : ‖e‖ = 1) (hl : L e = 1)
    (hq : 1 ≤ q) (qt : q ≠ ⊤) (b : Bool) (C : ℝ≥0)
    (hc : assumptionBd d b p q C) : False := by
  have hk := H.pos
  have hm : 0 < M d p := by unfold M; positivity
  have hB := bp d p hk
  let T := (C : ℝ≥0∞) * (ENNReal.ofReal (M d p * K) + ENNReal.ofReal (B d p K))
  have qt' := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' qt
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (show T ^ q.toReal ≠ ⊤ by unfold T; finiteness)
  let u := Real.exp (-(n : ℝ))
  have hu : 0 < u := Real.exp_pos _
  have hu' : u ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have ub (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      besovSemiNorm (val b p (atom p f t)) q ≤ T := by
    refine (hc _ (smooth H) (compact (out H ht))).trans (mul_le_mul_right ?_ _)
    change eLpNorm (atom p f t) p volume + besovSemiNorm (second p (atom p f t)) q ≤ _
    refine add_le_add ((size H hp ht).trans (ENNReal.ofReal_le_ofReal ?_))
      (upper hq qt ht hB (fun x hx => second_le hx (mul_nonneg hB.le (kp ht hx).le) (bound H hp ht hx)))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk.le ht') hm.le
  have ll : ENNReal.ofReal (Real.log 1 - Real.log u) ^ (1/q.toReal) ≤ T := by
    cases b
    · exact (lowInt hq qt hu hu' le_rfl (g := val false p (atom p f 1))
        (fun h hh => one_low H hp he hl one_pos false (hu.trans hh.1) hh.2)).trans (ub 1 one_pos le_rfl)
    · have hp' : 0 < u/10 := by positivity
      exact (lowInt hq qt hu hu' le_rfl (g := val true p (atom p f (u/10)))
        (fun h hh => one_low H hp he hl hp' true (hu.trans hh.1)
          (show 10*(u/10) ≤ h by linarith [hh.1]))).trans (ub _ hp' (by linarith))
  have hh := ENNReal.rpow_le_rpow ll qt'.le
  rw [← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ qt'.ne',ENNReal.rpow_one] at hh
  exact hn.not_ge (by simpa [u] using hh)

def mass (p : ℝ≥0∞) (g : E d → ℝ) :=
  ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂volume

lemma mass_eq (hp : 1 ≤ p) (pt : p ≠ ⊤) (g : E d → ℝ) :
    mass p g = eLpNorm g p volume ^ p.toReal := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 pt, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (ENNReal.toReal_pos hp0 pt).ne', ENNReal.rpow_one]
  rfl

def credit (L : E d →L[ℝ] ℝ) (e : E d) (p : ℝ≥0∞) (F : E d → ℝ) (r : ℝ) (n : ℕ) :=
  ∀ z : E d → ℝ, (∀ t s, r ≤ t → t ≤ 1/10 → plane L F t s →
    ∀ x ∈ core e t, z x = s) → (n : ℝ≥0∞) ≤ mass p z

lemma advance {F G : E d → ℝ} {s : ℝ} {n : ℕ}
    (hp : 1 ≤ p) (pt : p ≠ ⊤) (he : ‖e‖ = 1) (hr : 0 < r) (hr' : r ≤ 1/10)
    (hi : credit L e p F (8*r) n) (ho : ∀ x, 8*r < ‖x‖ → G x = F x)
    (hs : a d p r ≤ s) (pl : plane L G r s) : credit L e p G r (n+1) := by
  intro z hz
  let w := (core e r).indicator (fun _ => a d p r)
  let y := (core e r)ᶜ.indicator z
  have hy : (n : ℝ≥0∞) ≤ mass p y := by
    apply hi
    intro t u ht ht' hf x hx
    have hu : plane L G t u := by
      intro b hb hb'
      rw [ho b (ht.trans_lt hb),hf b hb hb']
    have hnx : x ∉ core e r := fun j => by linarith [(geo he hr j).2,(geo he (by linarith : 0 < t) hx).1]
    rw [show y x = z x from indicator_of_mem (mem_compl hnx) z]
    exact hz t u (by linarith) ht' hu x hx
  have hw : mass p w = 1 := by
    rw [mass_eq hp pt]
    unfold w core
    rw [ind hp hr,Real.enorm_of_nonneg (ap d p hr).le,aw d p hr,ENNReal.one_rpow]
  have mw : Measurable w := measurable_const.indicator measurableSet_ball
  have pp := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' pt
  rw [Nat.cast_succ,add_comm]
  refine (add_le_add hw.ge hy).trans ?_
  unfold mass
  rw [← lintegral_add_left (mw.enorm.pow_const p.toReal)]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ core e r
  · have hnx : x ∉ (core e r)ᶜ := notMem_compl_iff.mpr hx
    simp only [w,y,indicator_of_mem hx,indicator_of_notMem hnx,enorm_zero, ENNReal.zero_rpow_of_pos pp,
      add_zero,hz r s le_rfl hr' pl x hx, Real.enorm_of_nonneg (ap d p hr).le,
      Real.enorm_of_nonneg ((ap d p hr).le.trans hs)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hs) pp.le
  · simp [w,y,hx,ENNReal.zero_rpow_of_pos pp]

def envelope (B r h : ℝ) := 2 * B * (h/(h+r))
lemma telescope {A : ℝ} (ha : 0 < A) (hr : 0 < r) (hh : 0 < h) :
    envelope A (8*r) h + A * kernel r h ≤ envelope A r h := by
  unfold envelope kernel
  field_simp
  nlinarith

lemma addBd {F G : E d → ℝ} {a b c : ℝ} (hp : 1 ≤ p)
    (hf : Continuous F) (hg : Continuous G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : eLpNorm F p volume ≤ ENNReal.ofReal a)
    (hG : eLpNorm G p volume ≤ ENNReal.ofReal b) (h : a+b ≤ c) :
    eLpNorm (F + G) p volume ≤ ENNReal.ofReal c := by
  refine (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans
    ((add_le_add hF hG).trans ?_)
  rw [← ENNReal.ofReal_add ha hb]
  exact ENNReal.ofReal_le_ofReal h

lemma contD (hf : Continuous f) (v : E d) : Continuous (D f v) := by
  unfold D
  fun_prop

structure Stack (L : E d →L[ℝ] ℝ) (e : E d) (p : ℝ≥0∞) (K : ℝ) (n : ℕ)
    (F : E d → ℝ) (r s : ℝ) : Prop where
  pos : 0 < r
  tiny : r ≤ 1/10
  sm : ContDiff ℝ ∞ F
  vanish : ∀ x, 3/5 ≤ ‖x‖ → F x = 0
  flat : ∀ x, ‖x‖ < 5*r → F x = s * L x
  slope : 0 ≤ s
  peak : p = ⊤ → s = n
  many : p ≠ ⊤ → credit L e p F r n
  size : eLpNorm F p volume ≤ ENNReal.ofReal (M d p * ((1-r)*K))
  diff : ∀ h, 0 < h → ∀ v, ‖v‖ ≤ h →
    eLpNorm (D F v) p volume ≤ ENNReal.ofReal (envelope (B d p K) r h * h)

lemma step {F : E d → ℝ} {s : ℝ} {n : ℕ}
    (H : Shape L f K) (hp : 1 ≤ p) (he : ‖e‖ = 1)
    (S : Stack L e p K n F (8*r) s) :
    Stack L e p K (n+1) (F + atom p f r) r (s+a d p r) := by
  have hr : 0 < r := by linarith [S.pos]
  have hr' : r ≤ 1/10 := by linarith [S.tiny]
  have ha := ap d p hr
  have hk := H.pos
  have hm : 0 < M d p := by unfold M; positivity
  have hb := bp d p hk
  have flat : ∀ x, ‖x‖ < 5*r → (F + atom p f r) x = (s+a d p r) * L x := by
    intro x hx
    rw [Pi.add_apply, S.flat x (by linarith), inside H hr x hx,add_mul]
  have sm : ContDiff ℝ ∞ (atom p f r) := smooth H
  refine ⟨hr,hr', S.sm.add sm,?_,flat,add_nonneg S.slope ha.le,?_,?_,?_,?_⟩
  · intro x hx
    rw [Pi.add_apply,S.vanish x hx,out H hr x (by linarith),add_zero]
  · intro pt
    rw [S.peak pt,pt]
    simp [a,W]
  · intro pt
    refine advance hp pt he hr hr' (S.many pt) ?_ (le_add_of_nonneg_left S.slope) (fun x _ => flat x)
    intro x hx
    rw [Pi.add_apply, out H hr x (by linarith),add_zero]
  · have h1 : 0 ≤ 1-8*r := by linarith [S.tiny]
    refine addBd hp S.sm.continuous sm.continuous (by positivity) (by positivity)
      S.size (size H hp hr) ?_
    rw [← mul_add,← add_mul]
    gcongr
    linarith
  · intro h hh v hv
    rw [show D (F + atom p f r) v = D F v + D (atom p f r) v by
      ext x; simp only [D,Pi.add_apply]; ring]
    have h1 := kp hr hh
    refine addBd hp (contD S.sm.continuous v) (contD sm.continuous v)
      (by unfold envelope; positivity) (by positivity)
      (S.diff h hh v hv) (bound H hp hr hh v hv) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (telescope hb hr hh) hh.le

lemma build (H : Shape L f K) (hp : 1 ≤ p) (he : ‖e‖ = 1) (n : ℕ) :
    ∃ F r s, Stack L e p K n F r s := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,1/10,0,by norm_num,le_rfl,contDiff_const,fun _ _ => rfl,
      by simp,le_rfl,by simp,?_,?_,?_⟩
    · intro _ _ _
      simp
    · simp
    · intro h hh v hv
      unfold D
      simp
  | succ n ih =>
    obtain ⟨F,t,s,S⟩ := ih
    have H' : Stack L e p K n F (8*(t/8)) s := by rwa [show 8*(t/8) = t by ring]
    exact ⟨_,_,_,step H hp he H'⟩

lemma stackUpper {F : E d → ℝ} {s : ℝ} {n : ℕ} (hk : 0 < K)
    (S : Stack L e p K n F r s) :
    besovNorm d p ⊤ F ≤ ENNReal.ofReal (M d p * K) + ENNReal.ofReal (2 * B d p K) := by
  have hr := S.pos
  have hm : 0 < M d p := by unfold M; positivity
  have hb := bp d p hk
  change eLpNorm F p volume + besovSemiNorm (second p F) ⊤ ≤ _
  refine add_le_add (S.size.trans (ENNReal.ofReal_le_ofReal ?_)) ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hk.le (by linarith)) hm.le
  rw [besovSemiNorm, if_pos rfl]
  refine iSup_le fun h => iSup_le fun hh => ?_
  have h0 := hh.1
  refine (second_le h0 (by unfold envelope; positivity) (S.diff h h0)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

lemma infiniteQ (H : Shape L f K) (hp : 1 ≤ p) (he : ‖e‖ = 1) (hl : L e = 1)
    (b : Bool) (C : ℝ≥0) (hc : assumptionBd d b p ⊤ C) : False := by
  let T := (C : ℝ≥0∞) * (ENNReal.ofReal (M d p * K) + ENNReal.ofReal (2 * B d p K))
  have ht : T ≠ ⊤ := by unfold T; finiteness
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (show T + T ^ p.toReal ≠ ⊤ by finiteness)
  obtain ⟨F,r,s,S⟩ := build H hp he n
  let h := if b then (1:ℝ) else r
  have hr := S.pos
  have hh : h ∈ Ioc (0:ℝ) 1 := by
    unfold h
    split
    · exact ⟨one_pos,le_rfl⟩
    · exact ⟨hr,by linarith [S.tiny]⟩
  let z := test b F e h
  have ub : eLpNorm z p volume ≤ T := by
    refine (test_le b he hh.1).trans (le_trans ?_ ((hc F S.sm (compact S.vanish)).trans
      (mul_le_mul_right (stackUpper H.pos S) _)))
    rw [besovSemiNorm, if_pos rfl]
    exact le_iSup₂_of_le h hh le_rfl
  have hv : ∀ t u, r ≤ t → t ≤ 1/10 → plane L F t u →
      ∀ x ∈ core e t, z x = u := by
    intro t u ht ht' pl x hx
    refine plane_test he hl (hr.trans_le ht) pl b hh.1 ?_ hx
    cases b
    · exact ht
    · change ∀ y, 1 - 4*t < ‖y‖ → F y = 0
      intro y hy
      exact S.vanish y (by linarith)
  apply hn.not_ge
  by_cases pt : p = ⊤
  · have hs := on_ball hp hr S.slope (hv r s le_rfl S.tiny (fun x _ => S.flat x))
    have hle := hs.trans ub
    rw [S.peak pt,pt] at hle
    exact le_add_right (by simpa [W] using hle)
  · have hle := S.many pt z hv
    rw [mass_eq hp pt] at hle
    exact le_add_left (hle.trans (ENNReal.rpow_le_rpow ub ENNReal.toReal_nonneg))

lemma impossible (hd : 0 < d) (hp : 1 ≤ p) (hq : 1 ≤ q) (b : Bool) (C : ℝ≥0)
    (hc : assumptionBd d b p q C) : False := by
  let i : Fin d := ⟨0,hd⟩
  let e : E d := EuclideanSpace.single i 1
  let L : E d →L[ℝ] ℝ := EuclideanSpace.proj i
  have he : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_single]
  have hl : L e = 1 := by simp [L,e]
  obtain ⟨f,K,H⟩ := shape L
  by_cases qt : q = ⊤
  · subst q
    exact infiniteQ H hp he hl b C hc
  · exact finiteQ H hp he hl hq qt b C hc

end Aux

theorem OMA.solution : type_of% @OMA.S_mo_421572.main := by
  intro d hd p q hp hq
  constructor
  · rintro ⟨C,hC⟩
    apply Aux.impossible hd hp hq false C
    intro f hf hs
    exact le_trans (le_add_self) (hC f hf hs)
  · rintro ⟨C,hC⟩
    apply Aux.impossible hd hp hq true C
    intro f hf hs
    exact le_trans (le_add_self) (hC f hf hs)
