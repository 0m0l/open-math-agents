import OMAStatements.S_mo_209380

open Set MeasureTheory
open scoped ContDiff
noncomputable section

namespace OMA.S_mo_209380

def bump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def b (x : ℝ) : ℝ := bump x
def t (x : ℝ) : ℝ := x * b x

lemma smooth_b : ContDiff ℝ ∞ b := bump.contDiff
lemma smooth_t : ContDiff ℝ ∞ t := contDiff_id.mul smooth_b

lemma supports_b : tsupport b ⊆ Icc (-1 : ℝ) 1 := by
  change tsupport (bump : ℝ → ℝ) ⊆ _
  rw [bump.tsupport_eq]
  intro x hx
  change |x - 0| ≤ 1 at hx
  simpa only [sub_zero, mem_Icc] using abs_le.mp (by simpa using hx)

lemma supports_t : tsupport t ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply supports_b (subset_closure ?_)
  exact fun hb => hx (by simp [t, hb])

lemma vanish {g : ℝ → ℝ} (hg : tsupport g ⊆ Icc (-1 : ℝ) 1) {x : ℝ}
    (hx : 1 < |x|) : g x = 0 := by
  by_contra hn
  have hm := hg (subset_closure hn)
  linarith [abs_le.mpr hm]

lemma vanish_deriv_support {g : ℝ → ℝ} (hg : tsupport g ⊆ Icc (-1 : ℝ) 1) :
    tsupport (deriv g) ⊆ Icc (-1 : ℝ) 1 :=
  (closure_minimal support_deriv_subset isClosed_closure).trans hg

lemma b_zero : b 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])

lemma t_deriv_zero : deriv t 0 = 1 := by
  have H := (hasDerivAt_id (0 : ℝ)).mul
    (smooth_b.differentiable (by simp) 0).hasDerivAt
  change deriv (id * b) 0 = 1
  simpa [b_zero] using H.deriv

def pairProduct (g h : ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) := g (z.1 / s) * h (z.2 / s)

lemma diff_scaled {g : ℝ → ℝ} (hg : Differentiable ℝ g) (s x : ℝ) :
    HasDerivAt (fun t => g (t / s)) (deriv g (x / s) / s) x := by
  simpa only [Function.comp_def, id, div_eq_mul_inv, one_mul] using
    ((hg (x / s)).hasDerivAt.comp x ((hasDerivAt_id x).div_const s))

lemma dx_pairProduct {g h : ℝ → ℝ} (hg : Differentiable ℝ g) (s : ℝ) :
    dx (pairProduct g h s) = fun z => pairProduct (deriv g) h s z / s := by
  ext z
  unfold dx pairProduct
  rw [((diff_scaled hg s z.1).mul_const (h (z.2 / s))).deriv]
  ring

lemma dy_pairProduct {g h : ℝ → ℝ} (hh : Differentiable ℝ h) (s : ℝ) :
    dy (pairProduct g h s) = fun z => pairProduct g (deriv h) s z / s := by
  ext z
  unfold dy pairProduct
  rw [((diff_scaled hh s z.2).const_mul (g (z.1 / s))).deriv]
  ring


lemma open_disk : IsOpen disk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

lemma planar_ne_top : planar disk ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (show disk ⊆ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ?_))
  · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  · intro z hz
    change z.1 ^ 2 + z.2 ^ 2 < 1 at hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

lemma planar_real_ne_zero : planar.real disk ≠ 0 :=
  (measureReal_ne_zero_iff planar_ne_top).mpr
    (open_disk.measure_pos planar ⟨(0, 0), by norm_num [disk]⟩).ne'

lemma continuous_pair (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) (s : ℝ) :
    Continuous (pairProduct g h s) :=
  (hg.comp (continuous_fst.div_const s)).mul (hh.comp (continuous_snd.div_const s))

lemma integrable_pair {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hG : tsupport g ⊆ Icc (-1 : ℝ) 1) (hH : tsupport h ⊆ Icc (-1 : ℝ) 1)
    {s : ℝ} (hs : 0 < s) : Integrable (pairProduct g h s) planar := by
  have ig : Integrable g volume := hg.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hG)
  have ih : Integrable h volume := hh.integrable_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure hH)
  exact ((integrable_comp_div_iff g hs.ne').mpr ig).mul_prod
    ((integrable_comp_div_iff h hs.ne').mpr ih)

lemma pair_vanish {g h : ℝ → ℝ} (hG : tsupport g ⊆ Icc (-1 : ℝ) 1)
    (hH : tsupport h ⊆ Icc (-1 : ℝ) 1) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2)
    {z : ℝ × ℝ} (hz : z ∉ disk) : pairProduct g h s z = 0 := by
  by_cases ha : |z.1| ≤ s
  · have hb : s < |z.2| := by
      by_contra! hx
      have ha' := (abs_le.mp ha)
      have hx' := (abs_le.mp hx)
      apply hz
      change z.1 ^ 2 + z.2 ^ 2 < 1
      have h₁ : z.1 ^ 2 ≤ (1 / 2 : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ 1/2-z.1 by linarith) (show 0 ≤ 1/2+z.1 by linarith)]
      have h₂ : z.2 ^ 2 ≤ (1 / 2 : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ 1/2-z.2 by linarith) (show 0 ≤ 1/2+z.2 by linarith)]
      linarith
    have hb' : 1 < |z.2 / s| := by rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]; simpa
    simp [pairProduct, vanish hH hb']
  · have ha' : 1 < |z.1 / s| := by
      rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs, one_mul]
      exact lt_of_not_ge ha
    simp [pairProduct, vanish hG ha']

lemma mean_second {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hG : tsupport g ⊆ Icc (-1 : ℝ) 1) : ∫ x, deriv (deriv g) x = 0 := by
  have hD : ContDiff ℝ 1 (deriv g) :=
    ((contDiff_infty_iff_deriv.mp hg).2).of_le (by simp)
  have h0 : ∀ x ∉ Ioc (-2 : ℝ) 2, deriv (deriv g) x = 0 := by
    intro x hx
    apply vanish (vanish_deriv_support (vanish_deriv_support hG))
    by_contra! hn
    exact hx ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
  calc
    _ = ∫ x in Ioc (-2 : ℝ) 2, deriv (deriv g) x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
    _ = ∫ x in (-2 : ℝ)..2, deriv (deriv g) x := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
    _ = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hD.differentiable (by norm_num) x)
        ((hD.continuous_deriv le_rfl).intervalIntegrable _ _),
        vanish (vanish_deriv_support hG) (x := 2) (by norm_num),
        vanish (vanish_deriv_support hG) (x := -2) (by norm_num), sub_zero]

lemma scaled_mass (g h : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ z, |pairProduct g h s z / s^2| ∂planar) =
      (∫ x, |g x|) * (∫ x, |h x|) := by
  simp only [pairProduct, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hs)]
  rw [integral_div]
  unfold planar
  rw [integral_prod_mul (fun x => |g (x / s)|) (fun x => |h (x / s)|)]
  rw [Measure.integral_comp_div (fun x => |g x|) s, Measure.integral_comp_div (fun x => |h x|) s]
  simp only [abs_of_pos hs, smul_eq_mul]
  field_simp

def normalized (s : ℝ) (z : ℝ × ℝ) :=
  pairProduct t b s z - (∫ w in disk, pairProduct t b s w ∂planar) / planar.real disk

def firstTerm (s : ℝ) (z : ℝ × ℝ) := pairProduct (deriv (deriv t)) b s z / s^2
def secondTerm (s : ℝ) (z : ℝ × ℝ) := pairProduct t (deriv (deriv b)) s z / s^2
def forcing (s : ℝ) (z : ℝ × ℝ) := -(firstTerm s z + secondTerm s z)

lemma smooth_pair (g h : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (s : ℝ) :
    ContDiff ℝ ∞ (pairProduct g h s) :=
  (hg.comp (contDiff_fst.div_const s)).mul (hh.comp (contDiff_snd.div_const s))

lemma dx_norm (s : ℝ) : dx (normalized s) = fun z => pairProduct (deriv t) b s z / s := by
  have H := dx_pairProduct (h := b) (smooth_t.differentiable (by simp)) s
  ext z
  unfold dx normalized
  rw [deriv_sub_const]
  exact congrFun H z

lemma dy_norm (s : ℝ) : dy (normalized s) = fun z => pairProduct t (deriv b) s z / s := by
  have H := dy_pairProduct (g := t) (smooth_b.differentiable (by simp)) s
  ext z
  unfold dy normalized
  rw [deriv_sub_const]
  exact congrFun H z

lemma exact_pde (s : ℝ) (z : ℝ × ℝ) : -laplacian (normalized s) z = forcing s z := by
  unfold laplacian forcing firstTerm secondTerm
  rw [dx_norm, dy_norm]
  have Hx := dx_pairProduct (h := b)
    ((contDiff_infty_iff_deriv.mp smooth_t).2.differentiable (by simp)) s
  have Hy := dy_pairProduct (g := t)
    ((contDiff_infty_iff_deriv.mp smooth_b).2.differentiable (by simp)) s
  unfold dx dy
  rw [deriv_div_const, deriv_div_const]
  change -(dx (pairProduct (deriv t) b s) z / s +
    dy (pairProduct t (deriv b) s) z / s) = _
  rw [Hx, Hy]
  ring

lemma normalized_mean {s : ℝ} (hs : 0 < s) :
    ∫ z in disk, normalized s z ∂planar = 0 := by
  have : IsFiniteMeasure (planar.restrict disk) := ⟨by
    simpa [Measure.restrict_apply, MeasurableSet.univ] using planar_ne_top.lt_top⟩
  have iu : IntegrableOn (pairProduct t b s) disk planar := (integrable_pair smooth_t.continuous smooth_b.continuous supports_t supports_b hs).integrableOn
  unfold normalized
  rw [integral_sub iu (integrable_const _), setIntegral_const, smul_eq_mul]
  symm
  field_simp [planar_real_ne_zero]
  ring

lemma forcing_mean {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    (∫ z in disk, forcing s z ∂planar) = 0 := by
  have hdT := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_t).2)).2
  have hdB := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_b).2)).2
  have hT := vanish_deriv_support (vanish_deriv_support supports_t)
  have hB := vanish_deriv_support (vanish_deriv_support supports_b)
  have i₁ : Integrable (firstTerm s) planar :=
    (integrable_pair hdT.continuous smooth_b.continuous hT supports_b hs).div_const _
  have i₂ : Integrable (secondTerm s) planar :=
    (integrable_pair smooth_t.continuous hdB.continuous supports_t hB hs).div_const _
  have h₁ (z : ℝ × ℝ) (hz : z ∉ disk) : firstTerm s z = 0 := by
    simp [firstTerm, pair_vanish hT supports_b hs hs' hz]
  have h₂ (z : ℝ × ℝ) (hz : z ∉ disk) : secondTerm s z = 0 := by
    simp [secondTerm, pair_vanish supports_t hB hs hs' hz]
  rw [show (∫ z in disk, forcing s z ∂planar) = ∫ z, forcing s z ∂planar from
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by simp [forcing, h₁ z hz, h₂ z hz])]
  unfold forcing
  rw [integral_neg, integral_add i₁ i₂]
  unfold firstTerm secondTerm pairProduct planar
  rw [integral_div, integral_div,
    integral_prod_mul (fun x => deriv (deriv t) (x / s)) (fun x => b (x / s)),
    integral_prod_mul (fun x => t (x / s)) (fun x => deriv (deriv b) (x / s)),
    Measure.integral_comp_div (deriv (deriv t)) s,
    Measure.integral_comp_div (deriv (deriv b)) s,
    mean_second smooth_t supports_t, mean_second smooth_b supports_b]
  simp

lemma forcing_mass {s : ℝ} (hs : 0 < s) :
    (∫ z in disk, |forcing s z| ∂planar) ≤
      (∫ x, |deriv (deriv t) x|) * (∫ x, |b x|) +
        (∫ x, |t x|) * (∫ x, |deriv (deriv b) x|) := by
  have hdT := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_t).2)).2
  have hdB := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_b).2)).2
  have hT := vanish_deriv_support (vanish_deriv_support supports_t)
  have hB := vanish_deriv_support (vanish_deriv_support supports_b)
  have i₁ : Integrable (firstTerm s) planar :=
    (integrable_pair hdT.continuous smooth_b.continuous hT supports_b hs).div_const _
  have i₂ : Integrable (secondTerm s) planar :=
    (integrable_pair smooth_t.continuous hdB.continuous supports_t hB hs).div_const _
  have i : Integrable (fun z => |forcing s z|) planar := (i₁.add i₂).neg.abs
  calc
    _ ≤ ∫ z, |forcing s z| ∂planar :=
      setIntegral_le_integral i (ae_of_all _ fun _ => abs_nonneg _)
    _ ≤ ∫ z, (|firstTerm s z| + |secondTerm s z|) ∂planar := by
      apply integral_mono i (i₁.abs.add i₂.abs)
      intro z
      change |-(firstTerm s z + secondTerm s z)| ≤ _
      rw [abs_neg]
      exact abs_add_le _ _
    _ = _ := by
      rw [integral_add i₁.abs i₂.abs]
      exact congrArg₂ (· + ·) (scaled_mass _ _ hs) (scaled_mass _ _ hs)

theorem neumann_l1_endpoint :
    ∀ C : ℝ, 0 ≤ C → ∃ u f : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ f ∧
      (∀ z, -laplacian u z = f z) ∧
      (∀ z ∉ disk, dx u z = 0 ∧ dy u z = 0) ∧
      (∫ z in disk, u z ∂planar) = 0 ∧ (∫ z in disk, f z ∂planar) = 0 ∧
      C * (∫ z in disk, |f z| ∂planar) < |dx u (0, 0)| := by
  intro C hC
  let M := (∫ x, |deriv (deriv t) x|) * (∫ x, |b x|) +
    (∫ x, |t x|) * (∫ x, |deriv (deriv b) x|)
  have hm : 0 ≤ M := add_nonneg
    (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
    (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))
  let s := 1 / (2 + C * M)
  have hd : 0 < 2 + C * M := by positivity
  have hs : 0 < s := by positivity
  have hs' : s ≤ 1 / 2 := by
    unfold s
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [mul_nonneg hC hm]
  have hdT := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_t).2)).2
  have hdB := (contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp smooth_b).2)).2
  refine ⟨normalized s, forcing s,
    (smooth_pair t b smooth_t smooth_b s).sub contDiff_const,
    ((smooth_pair _ _ hdT smooth_b s).div_const _ |>.add
      ((smooth_pair _ _ smooth_t hdB s).div_const _)).neg,
    exact_pde s, ?_, normalized_mean hs, forcing_mean hs hs', ?_⟩
  · intro z hz
    rw [dx_norm, dy_norm]
    change pairProduct _ _ s z / s = 0 ∧ pairProduct _ _ s z / s = 0
    rw [pair_vanish (vanish_deriv_support supports_t) supports_b hs hs' hz,
      pair_vanish supports_t (vanish_deriv_support supports_b) hs hs' hz]
    simp
  · have h := mul_le_mul_of_nonneg_left (forcing_mass hs) hC
    apply lt_of_le_of_lt h
    rw [dx_norm]
    simp only [pairProduct, zero_div, t_deriv_zero, b_zero, mul_one]
    rw [abs_of_pos (one_div_pos.mpr hs), one_div, show s⁻¹ = 2 + C * M by simp [s]]
    linarith

end OMA.S_mo_209380

open OMA.S_mo_209380

theorem OMA.solution : type_of% @OMA.S_mo_209380.main := neumann_l1_endpoint
