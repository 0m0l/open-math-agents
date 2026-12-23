import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R2
-- Credit: @longvvy

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ComplexConjugate

noncomputable section
namespace Melnikov

/- We use the smooth Cauchy kernel with denominator t² + |x-y|². Its cyclic sum
is nonnegative. Subtracting three products of radial kernels leaves a positive
part dominated by the squared Menger curvature, even on the diagonals. -/
variable {K : Set ℂ}

def den (t : ℝ) (a b : ℂ) : ℝ := t^2 + dist a b ^ 2

lemma dp {t : ℝ} (ht : 0 < t) (a b : ℂ) : 0 < den t a b := by
  unfold den
  positivity

def ker (t : ℝ) (a b : ℂ) : ℂ := conj (a - b) / ↑(den t a b)

lemma kc {t : ℝ} (ht : 0 < t) : Continuous (fun p : ℂ × ℂ => ker t p.1 p.2) := by
  refine Continuous.div (by fun_prop) (by unfold den; fun_prop) ?_
  exact fun p => Complex.ofReal_ne_zero.mpr (dp ht _ _).ne'

lemma skew (t : ℝ) (a b : ℂ) : ker t a b = -ker t b a := by
  unfold ker den
  rw [dist_comm, ← neg_sub b a, map_neg, neg_div]

def dotK (t : ℝ) (a b c : ℂ) : ℝ := (ker t a b * conj (ker t a c)).re

def cyc (t : ℝ) (a b c : ℂ) : ℝ :=
  dotK t a b c + dotK t b c a + dotK t c a b

lemma rotate (t : ℝ) (a b c : ℂ) : cyc t a b c = cyc t b c a := by
  unfold cyc
  ring

def area (a b c : ℂ) := ((b - a) * conj (c - a)).im

set_option maxHeartbeats 1600000 in
lemma poly (a b c : ℂ) (t : ℝ) :
    (conj (a - b) * (a - c)).re * den t b c +
    (conj (b - c) * (b - a)).re * den t c a +
    (conj (c - a) * (c - b)).re * den t a b =
    2 * area a b c ^ 2 + t^2 * (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 2 := by
  simp only [den, area, dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
    Complex.sub_im]
  ring

lemma dk (t : ℝ) (a b c : ℂ) :
    dotK t a b c = (conj (a - b) * (a - c)).re / den t a b / den t c a := by
  unfold dotK ker
  rw [map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, div_mul_div_comm,
    ← Complex.ofReal_mul, Complex.div_ofReal_re]
  simp [den, dist_comm a c, div_div]

set_option maxHeartbeats 1000000 in
lemma formula {t : ℝ} (ht : 0 < t) (a b c : ℂ) :
    cyc t a b c =
    (2 * area a b c ^ 2 + t^2 * (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 2) /
    (den t a b * den t b c * den t c a) := by
  rw [← poly, cyc, dk, dk, dk]
  have ha := dp ht a b
  have hb := dp ht b c
  have hc := dp ht c a
  field_simp

lemma cp {t : ℝ} (ht : 0 < t) (a b c : ℂ) : 0 ≤ cyc t a b c := by
  rw [formula ht]
  unfold den
  positivity

def bump (t : ℝ) (a b : ℂ) := t / den t a b

def err (t : ℝ) (a b c : ℂ) := bump t a b * bump t a c

def remK (t : ℝ) (a b c : ℂ) :=
  max 0 (cyc t a b c - (err t a b c + err t b c a + err t c a b))

set_option maxHeartbeats 1500000 in
lemma rem_le {t : ℝ} (ht : 0 < t) (a b c : ℂ) :
    remK t a b c ≤ (2 * area a b c / (dist a b * dist b c * dist c a)) ^ 2 := by
  have ha := dp ht a b
  have hb := dp ht b c
  have hc := dp ht c a
  apply max_le (sq_nonneg _)
  rw [formula ht, add_div]
  have he : t^2 * (dist a b ^ 2 + dist b c ^ 2 + dist c a ^ 2) / 2 /
      (den t a b * den t b c * den t c a) ≤ err t a b c + err t b c a + err t c a b := by
    have ds (x y : ℂ) : den t x y = den t y x := by simp [den, dist_comm]
    unfold err bump
    rw [ds a c, ds b a, ds c b]
    field_simp
    unfold den
    nlinarith [sq_nonneg (dist a b), sq_nonneg (dist b c), sq_nonneg (dist c a)]
  refine le_trans (show _ ≤ 2 * area a b c ^ 2 / (den t a b * den t b c * den t c a)
    from by linarith) ?_
  by_cases h : dist a b * dist b c * dist c a = 0
  · have hz : area a b c = 0 := by
      simp only [mul_eq_zero, dist_eq_zero] at h
      rcases h with (h|h)|h <;> subst_vars <;> simp [area]
      ring
    simp [hz]
  rw [div_pow, mul_pow, mul_pow (dist a b * dist b c), mul_pow (dist a b)]
  have hu (x y : ℂ) : dist x y ^ 2 ≤ den t x y := le_add_of_nonneg_left (sq_nonneg _)
  have hpos := sq_pos_of_ne_zero h
  rw [mul_pow, mul_pow] at hpos
  gcongr
  · norm_num
  all_goals apply hu

section Basic
variable {X Y E : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma ci {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma pc [SecondCountableTopology X] [TopologicalSpace Y] [FirstCountableTopology Y]
    [LocallyCompactSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {f : Y → X → E}
    (hf : Continuous (fun p : Y × X => f p.1 p.2)) :
    Continuous (fun y => ∫ x, f y x ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := f) hf isCompact_univ

end Basic

/- Growth bounds the integral of the radial kernel uniformly in t. Outside
the ball of radius 4t we compare with three quarters of the kernel at 2t. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

def growth (μ : Measure K) (C : ℝ) : Prop :=
  ∀ (a : ℂ) (r : ℝ), 0 < r → μ.real {x | dist a (x : ℂ) < r} ≤ C * r

lemma enlarge {C : ℝ} (h : ∀ (x : K) (r : ℝ), 0 < r →
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r)) (hc : 0 < C) : growth μ (2*C) := by
  intro a r hr
  by_cases he : {x : K | dist a (x : ℂ) < r}.Nonempty
  · obtain ⟨x, hx⟩ := he
    have hs : {y : K | dist a (y : ℂ) < r} ⊆ Metric.ball x (2*r) := by
      intro y hy
      change dist a (x : ℂ) < r at hx
      change dist a (y : ℂ) < r at hy
      change dist (y : ℂ) x < 2*r
      linarith [dist_triangle_left (y : ℂ) (x : ℂ) a, dist_comm a (x : ℂ), dist_comm a (y : ℂ)]
    refine (measureReal_mono hs).trans ?_
    rw [measureReal_def, mul_assoc, mul_left_comm 2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x _ (by positivity))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [not_nonempty_iff_eq_empty.mp he, measureReal_empty]
  positivity

lemma bc {t : ℝ} (ht : 0 < t) {X : Type} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => bump t (f x) (g x)) :=
  continuous_const.div (by unfold den; fun_prop) fun _ => (dp ht _ _).ne'

lemma bump_bound {C : ℝ} (hg : growth μ C) (hc : 0 < C) (a : ℂ) {t : ℝ} (ht : 0 < t) :
    (∫ x : K, bump t a x ∂μ) ≤ 16*C + 1 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (μ.real univ / t) (show (1:ℝ) < 2 by norm_num)
  induction n generalizing t with
  | zero =>
    rw [pow_zero, div_lt_iff₀ ht, one_mul] at hn
    have hi : (∫ x : K, bump t a x ∂μ) ≤ ∫ _ : K, 1/t ∂μ := by
      apply integral_mono (ci (bc ht continuous_const continuous_subtype_val)) (integrable_const _)
      intro x
      change t / den t a x ≤ 1/t
      rw [div_le_div_iff₀ (dp ht _ _) ht, one_mul, den, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [integral_const, smul_eq_mul, ← mul_div_assoc, mul_one] at hi
    linarith [(div_lt_one ht).mpr hn]
  | succ n ih =>
    have hu := ih (t := 2*t) (by positivity) (by
      rw [pow_succ, div_lt_iff₀ ht] at hn
      rw [div_lt_iff₀ (by positivity : 0 < 2*t)]
      linarith)
    let S := {x : K | dist a (x : ℂ) < 4*t}
    have hs : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
    have h1 := (integrable_const (μ := μ) (1/t)).indicator hs
    have h2 : Integrable (fun x : K => (3/4:ℝ) * bump (2*t) a x) μ :=
      ((ci (bc (by positivity : 0 < 2*t) continuous_const continuous_subtype_val))).const_mul _
    have hi : (∫ x : K, bump t a x ∂μ) ≤
        ∫ x, S.indicator (fun _ => 1/t) x + 3/4 * bump (2*t) a x ∂μ := by
      apply integral_mono (ci (bc ht continuous_const continuous_subtype_val)) (h1.add h2)
      intro x
      change bump t a x ≤ S.indicator (fun _ => 1/t) x + 3/4 * bump (2*t) a x
      unfold bump
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        apply le_add_of_le_of_nonneg
        · rw [div_le_div_iff₀ (dp ht _ _) ht, one_mul, den, ← sq]
          exact le_add_of_nonneg_right (sq_nonneg _)
        unfold den
        positivity
      rw [indicator_of_notMem hx, zero_add]
      have hh : 4*t ≤ dist a (x : ℂ) := le_of_not_gt hx
      have hd := dp ht a x
      have hd' := dp (show 0 < 2*t by positivity) a x
      rw [← mul_div_assoc, div_le_div_iff₀ hd hd']
      unfold den
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 4*t) dist_nonneg).mpr hh
      nlinarith [mul_le_mul_of_nonneg_left hsq ht.le, pow_pos ht 3]
    rw [integral_add h1 h2, integral_indicator hs, setIntegral_const, smul_eq_mul,
      ← mul_div_assoc, mul_one, integral_const_mul] at hi
    have hs' : μ.real S / t ≤ 4*C := (div_le_iff₀ ht).mpr (by
      exact (hg a _ (by positivity : 0 < 4*t)).trans_eq (by ring))
    linarith

/- Package the triple integrals so that cyclic changes of variables are explicit. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

def tri (μ : Measure K) (f : K → K → K → ℝ) :=
  ∫ p : (K × K) × K, f p.1.1 p.1.2 p.2 ∂(μ.prod μ).prod μ

def nice (f : K → K → K → ℝ) := Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2)

lemma tri_eq {f : K → K → K → ℝ} (h : nice f) :
    tri μ f = ∫ x, ∫ y, ∫ z, f x y z ∂μ ∂μ ∂μ := by
  unfold tri
  rw [integral_prod _ (ci h), integral_prod _ (ci (pc (μ := μ) (f := fun p : K × K => fun z => f p.1 p.2 z) h))]

lemma tri_rot {f : K → K → K → ℝ} (h : nice f) :
    tri μ f = tri μ (fun x y z => f z x y) := by
  unfold tri
  rw [integral_prod _ (ci h), integral_prod _ (ci (pc (μ := μ) (f := fun p : K × K => fun z => f p.1 p.2 z) h))]
  have hc : Continuous (fun p : (K × K) × K => f p.2 p.1.1 p.1.2) :=
    (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp (show Continuous
      (fun p : (K × K) × K => ((p.2,p.1.1),p.1.2)) by fun_prop)
  rw [integral_prod _ (ci hc), integral_integral_swap (f := fun p : K × K => fun z => f z p.1 p.2)
    (ci hc)]
  apply integral_congr_ae
  filter_upwards with x
  symm
  rw [integral_prod _ (ci (show Continuous (fun p : K × K => f x p.1 p.2) from
    (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp (show Continuous (fun p : K × K => ((x,p.1),p.2)) by fun_prop)))]

lemma tri_add {f g : K → K → K → ℝ} (hf : nice f) (hg : nice g) :
    tri μ (fun x y z => f x y z + g x y z) = tri μ f + tri μ g :=
  integral_add (ci hf) (ci hg)

lemma tri_mono {f g : K → K → K → ℝ} (hf : nice f) (hg : nice g)
    (hle : ∀ x y z, f x y z ≤ g x y z) : tri μ f ≤ tri μ g :=
  integral_mono (ci hf) (ci hg) fun p => hle p.1.1 p.1.2 p.2

/- Integrate the pointwise curvature inequality. The error terms separate
into products of two uniformly bounded integrals. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

lemma tri_cycle {f : K → K → K → ℝ} (h : nice f) :
    tri μ (fun x y z => f x y z + f y z x + f z x y) = 3 * tri μ f := by
  have h' : nice (fun x y z => f y z x) :=
    (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp
      (show Continuous (fun p : (K × K) × K => ((p.1.2,p.2),p.1.1)) by fun_prop)
  have h'' : nice (fun x y z => f z x y) :=
    (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp
      (show Continuous (fun p : (K × K) × K => ((p.2,p.1.1),p.1.2)) by fun_prop)
  rw [tri_add (show nice (fun x y z => f x y z + f y z x) from Continuous.add h h') h'',
    tri_add h h', tri_rot h', ← tri_rot h]
  ring

omit [CompactSpace K] in
lemma dcont {t : ℝ} (ht : 0 < t) :
    nice (fun a b c : K => dotK t a b c) := by
  unfold nice dotK ker den
  fun_prop (disch := intros; apply Complex.ofReal_ne_zero.mpr; positivity)

omit [CompactSpace K] in
lemma cycont {t : ℝ} (ht : 0 < t) :
    nice (fun a b c : K => cyc t a b c) := by
  unfold nice cyc dotK ker den
  fun_prop (disch := intros; apply Complex.ofReal_ne_zero.mpr; positivity)

omit [CompactSpace K] in
lemma econt {t : ℝ} (ht : 0 < t) :
    nice (fun a b c : K => err t a b c) := by
  unfold nice err
  unfold bump den
  fun_prop (disch := intros; positivity)

def energy (μ : Measure K) :=
  ∫⁻ a : K, ∫⁻ b : K, ∫⁻ c : K, ENNReal.ofReal
    ((2 * area a b c / (dist a b * dist b c * dist c a)) ^ 2) ∂μ ∂μ ∂μ

lemma rem_integral {t : ℝ} (ht : 0 < t) (hfin : energy μ < ⊤)
    (hr : nice (fun a b c : K => remK t a b c)) :
    tri μ (fun a b c => remK t a b c) ≤ (energy μ).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
  unfold tri
  rw [ofReal_integral_eq_lintegral_ofReal (ci hr)
    (ae_of_all _ fun _ => le_max_left _ _)]
  have hm := (show Continuous (fun p : (K × K) × K => remK t p.1.1 p.1.2 p.2)
    from hr).measurable.ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
  exact lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c =>
    ENNReal.ofReal_le_ofReal (rem_le ht a b c)

lemma cy_bound {t C : ℝ} (ht : 0 < t) (hg : growth μ C) (hc : 0 < C)
    (hfin : energy μ < ⊤) :
    tri μ (fun a b c => cyc t a b c) ≤ (energy μ).toReal + 3 * (μ.real univ * (16*C+1)^2) := by
  have he : tri μ (fun a b c => err t a b c) ≤ μ.real univ * (16*C+1)^2 := by
    rw [tri_eq (econt ht), ← smul_eq_mul, ← integral_const]
    apply integral_mono (ci ?_) (integrable_const _)
    · intro a
      unfold err
      simp only [integral_const_mul, integral_mul_const, ← sq]
      apply pow_le_pow_left₀ _ (bump_bound hg hc a ht)
      exact integral_nonneg (fun _ => div_nonneg ht.le (dp ht _ _).le)
    apply pc
    apply pc
    exact econt ht
  let E := fun a b c : K => err t a b c + err t b c a + err t c a b
  have hE : nice E := by
    unfold nice E err bump den
    fun_prop (disch := intros; positivity)
  have hr : nice (fun a b c : K => remK t a b c) := by
    unfold nice remK
    exact continuous_const.max (Continuous.sub (cycont ht) hE)
  have hi := tri_mono (μ := μ) (cycont ht)
    (show nice (fun a b c => remK t a b c + E a b c) from Continuous.add hr hE)
    (fun a b c => sub_le_iff_le_add.mp (le_max_right _ _))
  rw [tri_add hr hE, show tri μ E = _ from tri_cycle (μ := μ) (econt ht)] at hi
  linarith [rem_integral ht hfin hr]

/- T is the smoothed transform. Q is the potential of the cyclic sum. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

def T (μ : Measure K) (t : ℝ) (f : K → ℝ) (x : K) : ℂ :=
  ∫ y, ker t x y * (f y : ℂ) ∂μ

def Q (μ : Measure K) (t : ℝ) (x : K) :=
  ∫ y, ∫ z, cyc t x y z ∂μ ∂μ

omit [CompactSpace K] in
lemma kcont {t : ℝ} (ht : 0 < t) (x : K) : Continuous (fun y : K => ker t x y) :=
  (kc ht).comp (show Continuous (fun y : K => ((x:ℂ),(y:ℂ))) by fun_prop)

lemma tc {t : ℝ} (ht : 0 < t) {f : K → ℝ} (hf : Continuous f) :
    Continuous (T μ t f) := by
  unfold T
  apply pc
  exact ((kc ht).comp (show Continuous (fun p : K × K => ((p.1 : ℂ),(p.2 : ℂ))) by fun_prop)).mul
    (by fun_prop)

lemma qc {t : ℝ} (ht : 0 < t) : Continuous (Q μ t) := by
  unfold Q
  apply pc
  apply pc
  exact cycont ht

lemma iRe {f : K → ℂ} (hf : Continuous f) :
    (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re := integral_re (ci hf)

lemma dot_tri {t : ℝ} (ht : 0 < t) {f g h : K → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    tri μ (fun x y z => dotK t x y z * (f x * g y * h z)) =
      ∫ x, (T μ t g x * conj (T μ t h x)).re * f x ∂μ := by
  rw [tri_eq]
  · apply integral_congr_ae
    filter_upwards with x
    have hk := kcont ht x
    have he (y z : K) : dotK t x y z * (f x * g y * h z) =
        ((ker t x y * (g y : ℂ)) * conj (ker t x z * (h z : ℂ))).re * f x := by
      simp only [dotK, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_im]
      ring
    simp_rw [he, integral_mul_const]
    have hi (y : K) : (∫ z, ((ker t x y * (g y : ℂ)) * conj (ker t x z * (h z : ℂ))).re ∂μ) =
        ((ker t x y * (g y : ℂ)) * conj (T μ t h x)).re := by
      rw [iRe (by fun_prop), integral_const_mul, integral_conj]
      rfl
    simp_rw [hi]
    rw [iRe (by fun_prop), integral_mul_const]
    rfl
  unfold nice
  exact Continuous.mul (dcont ht) (by fun_prop)

/- Test the cyclic sum against f(y)f(z). The term based at x gives the square
of Tf, and the other two terms pair Tf with T1. Positivity and the inequality
2 f(y) f(z) ≤ f(y)² + f(z)² bound the whole expression by the integral of Q f². -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

lemma massQ {t : ℝ} (ht : 0 < t) :
    (∫ x, Q μ t x ∂μ) = 3 * ∫ x, ‖T μ t 1 x‖ ^ 2 ∂μ := by
  change (∫ x, ∫ y, ∫ z, cyc t x y z ∂μ ∂μ ∂μ) = _
  rw [← tri_eq (cycont ht)]
  have hd := dot_tri (μ := μ) ht (continuous_const (y := (1:ℝ)))
    (continuous_const (y := (1:ℝ))) (continuous_const (y := (1:ℝ)))
  simp only [mul_one, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at hd
  exact (tri_cycle (μ := μ) (dcont ht)).trans (congrArg (3 * ·) hd)

set_option maxHeartbeats 800000 in
lemma mixed {t : ℝ} (ht : 0 < t) {f : K → ℝ} (hf : Continuous f) :
    tri μ (fun x y z => cyc t x y z * (f y * f z)) =
      (∫ x, ‖T μ t f x‖ ^ 2 ∂μ) +
      (∫ x, (T μ t f x * conj (T μ t 1 x)).re * f x ∂μ) +
      (∫ x, (T μ t 1 x * conj (T μ t f x)).re * f x ∂μ) := by
  let A := fun x y z : K => dotK t x y z * (f y * f z)
  let B := fun x y z : K => dotK t y z x * (f y * f z)
  let D := fun x y z : K => dotK t z x y * (f y * f z)
  have hA : nice A := by unfold nice A; exact Continuous.mul (dcont ht) (by fun_prop)
  have hB : nice B := by
    unfold nice B dotK ker den
    fun_prop (disch := intros; apply Complex.ofReal_ne_zero.mpr; positivity)
  have hD : nice D := by
    unfold nice D dotK ker den
    fun_prop (disch := intros; apply Complex.ofReal_ne_zero.mpr; positivity)
  have hAB : nice (fun x y z => A x y z + B x y z) := Continuous.add hA hB
  have h1 : Continuous (fun _ : K => (1:ℝ)) := continuous_const
  have a := dot_tri (μ := μ) ht h1 hf hf
  have b := dot_tri (μ := μ) ht hf hf h1
  have d := dot_tri (μ := μ) ht hf h1 hf
  simp only [one_mul, mul_one, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at a
  simp only [mul_one] at b d
  rw [show (fun x y z : K => cyc t x y z * (f y * f z)) =
    (fun x y z => A x y z + B x y z + D x y z) by
      funext x y z; simp only [cyc, A, B, D, add_mul]]
  rw [tri_add hAB hD, tri_add hA hB, tri_rot hB]
  have hd' : nice (fun x y z : K => dotK t x y z * (f x * f z)) := by
    unfold nice
    exact Continuous.mul (dcont ht) (by fun_prop)
  rw [tri_rot hd'] at d
  unfold A B D
  rw [show (fun x y z : K => dotK t z x y * (f y * f z)) =
    (fun x y z : K => dotK t z x y * (f z * f y)) by funext x y z; rw [mul_comm (f y)]]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) d

omit [CompactSpace K] in
lemma rot1 {f : K → K → K → ℝ} (h : nice f) : nice (fun x y z => f y z x) :=
  (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp
    (show Continuous (fun p : (K × K) × K => ((p.1.2,p.2),p.1.1)) by fun_prop)

omit [CompactSpace K] in
lemma rot2 {f : K → K → K → ℝ} (h : nice f) : nice (fun x y z => f z x y) :=
  (show Continuous (fun p : (K × K) × K => f p.1.1 p.1.2 p.2) from h).comp
    (show Continuous (fun p : (K × K) × K => ((p.2,p.1.1),p.1.2)) by fun_prop)

set_option maxHeartbeats 600000 in
lemma mixed_bound {t : ℝ} (ht : 0 < t) {f : K → ℝ} (hf : Continuous f) :
    tri μ (fun x y z => cyc t x y z * (f y * f z)) ≤ ∫ x, Q μ t x * f x ^ 2 ∂μ := by
  let A := fun x y z : K => cyc t x y z * (f y * f z)
  let B := fun x y z : K => cyc t x y z * f x ^ 2
  have hA : nice A := by unfold nice A; exact Continuous.mul (cycont ht) (by fun_prop)
  have hB : nice B := by unfold nice B; exact Continuous.mul (cycont ht) (by fun_prop)
  have hb : tri μ B = ∫ x, Q μ t x * f x ^ 2 ∂μ := by
    rw [tri_eq hB]
    simp only [B, Q, integral_mul_const]
  have h' := rot1 hB
  have h'' := rot2 hB
  have hi := tri_mono (μ := μ)
    (show nice (fun x y z => A x y z + A x y z) from Continuous.add hA hA)
    (show nice (fun x y z => B y z x + B z x y) from Continuous.add h' h'')
    (by
      intro x y z
      unfold A B
      rw [← rotate t x y z, rotate t z x y, ← mul_add, ← mul_add (cyc t x y z)]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f y - f z)]) (cp ht x y z))
  rw [tri_add hA hA, tri_add h' h'', tri_rot h', ← tri_rot hB, hb] at hi
  exact le_of_add_le_add_left (by linarith : (0:ℝ) + tri μ A ≤ 0 + ∫ x, Q μ t x * f x ^ 2 ∂μ)

/- Absorb the mixed terms by completing the square. This gives an operator
estimate with a weight whose integral stays bounded as t tends to zero. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

def W (μ : Measure K) (t : ℝ) (x : K) := 1 + 2 * Q μ t x + 4 * ‖T μ t 1 x‖ ^ 2

lemma wc {t : ℝ} (ht : 0 < t) : Continuous (W μ t) :=
  (continuous_const.add (continuous_const.mul (qc ht))).add
    (continuous_const.mul ((tc ht continuous_const).norm.pow 2))

omit [CompactSpace K] [IsFiniteMeasure μ] in
lemma wp {t : ℝ} (ht : 0 < t) (x : K) : 1 ≤ W μ t x := by
  have hq : 0 ≤ Q μ t x :=
    integral_nonneg fun _ => integral_nonneg fun _ => cp ht _ _ _
  unfold W
  linarith [sq_nonneg ‖T μ t 1 x‖]

lemma cross_le (a b : ℂ) (u : ℝ) :
    - (‖a‖ * ‖b‖ * |u|) ≤ (a * conj b).re * u := by
  apply le_trans _ (neg_abs_le _)
  rw [neg_le_neg_iff, abs_mul]
  have h := Complex.abs_re_le_norm (a * conj b)
  rw [norm_mul, RCLike.norm_conj] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

set_option maxHeartbeats 1200000 in
lemma weighted {t : ℝ} (ht : 0 < t) {f : K → ℝ} (hf : Continuous f) :
    (∫ x, ‖T μ t f x‖ ^ 2 ∂μ) ≤ ∫ x, W μ t x * (f x)^2 ∂μ := by
  have h := mixed_bound (μ := μ) ht hf
  rw [mixed ht hf] at h
  have ha := tc (μ := μ) ht hf
  have hb : Continuous (T μ t 1) := tc ht continuous_const
  have hq := qc (μ := μ) ht
  have hw := wc (μ := μ) ht
  have hi : (∫ x, 2 * (Q μ t x * f x ^ 2) + ‖T μ t f x‖ ^ 2 ∂μ) ≤
      ∫ x, W μ t x * f x ^ 2 + 2 * (‖T μ t f x‖ ^ 2 +
      (T μ t f x * conj (T μ t 1 x)).re * f x +
      (T μ t 1 x * conj (T μ t f x)).re * f x) ∂μ := by
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro x
    unfold W
    have hi := sq_nonneg (‖T μ t f x‖ - 2 * ‖T μ t 1 x‖ * |f x|)
    rw [sub_sq, mul_pow, sq_abs] at hi
    nlinarith [cross_le (T μ t f x) (T μ t 1 x) (f x), cross_le (T μ t 1 x) (T μ t f x) (f x)]
  rw [integral_add, integral_const_mul, integral_add, integral_const_mul, integral_add,
    integral_add] at hi
  · linarith
  all_goals exact ci (by fun_prop)

/- A contraction in an auxiliary squared distance D has a contracting iterate
in the original metric if the first application controls that metric by D. -/
lemma fixed {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (F : X → X) (D : X → X → ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (h₀ : ∀ x y, D x y ≤ A * dist x y ^ 2)
    (h₁ : ∀ x y, D (F x) (F y) ≤ (1/2:ℝ) * D x y)
    (h₃ : ∀ x y, dist (F x) (F y) ^ 2 ≤ B * D x y) : ∃ x, F x = x := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < 1 / (4*B*A) by positivity) (show (1/2:ℝ) < 1 by norm_num)
  have hi (x y : X) (m : ℕ) : D (F^[m] x) (F^[m] y) ≤ (1/2:ℝ)^m * (A * dist x y ^ 2) := by
    induction m with
    | zero => simpa using h₀ x y
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h₁ _ _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hc : ContractingWith (1/2) F^[n+1] := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    push_cast
    apply le_of_sq_le_sq _ (by positivity)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply (h₃ _ _).trans
    apply (mul_le_mul_of_nonneg_left (hi x y n) hb.le).trans
    rw [lt_div_iff₀ (by positivity : 0 < 4*B*A)] at hn
    nlinarith [mul_le_mul_of_nonneg_right hn.le (sq_nonneg (dist x y))]
  exact ⟨_, hc.isFixedPt_fixedPoint_iterate⟩

variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

lemma csq {f : K → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂μ)^2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have hi : (∫ x, ∫ y, 2 * (f x * f y) ∂μ ∂μ) ≤ ∫ x, ∫ y, f x ^ 2 + f y ^ 2 ∂μ ∂μ := by
    refine integral_mono (ci (pc (by fun_prop))) (ci (pc (by fun_prop))) ?_
    intro x
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro y
    nlinarith [sq_nonneg (f x - f y)]
  have he (x : K) : (∫ y, f x ^ 2 + f y ^ 2 ∂μ) = μ.real univ * f x ^ 2 + ∫ y, f y ^ 2 ∂μ := by
    rw [integral_add (integrable_const _) (ci (by fun_prop)), integral_const, smul_eq_mul]
  simp only [integral_const_mul, integral_mul_const, he] at hi
  rw [integral_add (ci (by fun_prop)) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hi
  nlinarith

lemma tsum_diff {t : ℝ} (ht : 0 < t) (f g : C(K, ℝ)) (x : K) :
    T μ t f x - T μ t g x = T μ t (fun y => f y - g y) x := by
  have h := kcont ht x
  simp only [T, Complex.ofReal_sub, mul_sub]
  rw [integral_sub (ci (by fun_prop)) (ci (by fun_prop))]

lemma smooth_bound {t : ℝ} (ht : 0 < t) {f : K → ℝ} (hf : Continuous f) (x : K) :
    ‖T μ t f x‖^2 ≤ (1/t)^2 * μ.real univ * ∫ y, f y ^ 2 ∂μ := by
  have h := kcont ht x
  have hi : ‖T μ t f x‖ ≤ ∫ y, 1/t * |f y| ∂μ := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (ci (by fun_prop)) (ci (by fun_prop)) ?_)
    intro y
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [ker, norm_div, RCLike.norm_conj, ← dist_eq_norm, Complex.norm_real,
      Real.norm_of_nonneg (dp ht _ _).le, div_le_div_iff₀ (dp ht _ _) ht, den]
    nlinarith [sq_nonneg (dist (x : ℂ) (y : ℂ) - t)]
  rw [integral_const_mul] at hi
  apply (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
  rw [mul_pow, mul_assoc]
  have hs := csq (μ := μ) hf.abs
  simp only [sq_abs] at hs
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/- At the fixed point, g is the positive part of 1 - (W + |Tg|) / L.
The cutoff forces W ≤ L wherever the output is positive. The weighted
estimate thus contracts the iteration and also prevents loss of all the mass. -/
lemma clip {L : ℝ} (hl : 2 ≤ L) (w : ℝ) (a b : ℂ) :
    let p := fun z : ℂ => max (1 - (w + ‖z‖)/L) 0
    (p a - p b)^2 ≤ ‖a-b‖^2 ∧ w * (p a - p b)^2 ≤ 1/2 * ‖a-b‖^2 := by
  intro p
  have hl' : 0 < L := by linarith
  have hi : |p a - p b| ≤ ‖a-b‖ / L := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos hl',
      abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) hl'.le
  have h := (sq_le_sq.mpr (hi.trans (le_abs_self _)))
  rw [div_pow, le_div_iff₀ (by positivity : 0 < L^2)] at h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ L^2 by nlinarith) (sq_nonneg (p a - p b))]
  by_cases hw : w ≤ L
  · nlinarith [mul_le_mul_of_nonneg_left (show 2*w ≤ L^2 by nlinarith) (sq_nonneg (p a - p b))]
  have he (z : ℂ) : p z = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hl').mpr (by linarith [norm_nonneg z])))
  rw [he, he, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
  positivity

variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

set_option maxHeartbeats 1000000 in
lemma density {t L : ℝ} (ht : 0 < t) (hl : 2 ≤ L) (hm : 0 < μ.real univ)
    (hb : 6 * (∫ x, W μ t x ∂μ) ≤ L * μ.real univ) :
    ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      μ.real univ / 2 ≤ (∫ x, g x ∂μ) ∧ ∀ x, g x ≠ 0 → ‖T μ t g x‖ ≤ L := by
  have hw := wc (μ := μ) ht
  have hp (x : K) := wp (μ := μ) ht x
  have hp' (x : K) : 0 ≤ W μ t x := le_trans zero_le_one (hp x)
  have hl' : 0 < L := by linarith
  let F : C(K, ℝ) → C(K, ℝ) := fun f =>
    ⟨fun x => max (1 - (W μ t x + ‖T μ t f x‖)/L) 0, by
      have ha := tc (μ := μ) ht f.continuous
      fun_prop⟩
  let D (f g : C(K, ℝ)) := ∫ x, W μ t x * (f x - g x)^2 ∂μ
  have ha : μ.real univ ≤ ∫ x, W μ t x ∂μ := by
    simpa using (integral_mono (μ := μ) (integrable_const (1:ℝ)) (ci hw) hp)
  have h0 (f g : C(K, ℝ)) : D f g ≤ (∫ x, W μ t x ∂μ) * dist f g ^ 2 := by
    unfold D
    rw [← integral_mul_const]
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro x
    apply mul_le_mul_of_nonneg_left _ (hp' x)
    simpa only [Real.dist_eq, sq_abs] using pow_le_pow_left₀ dist_nonneg
      (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x) 2
  have h1 (f g : C(K, ℝ)) : D (F f) (F g) ≤ 1/2 * D f g := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (weighted (μ := μ) ht (f.continuous.sub g.continuous)) (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← integral_const_mul]
    have hc := tc (μ := μ) ht (f.continuous.sub g.continuous)
    unfold D
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro x
    dsimp only
    rw [← tsum_diff ht f g]
    exact (clip hl _ _ _).2
  let B := (1/t)^2 * μ.real univ
  have hB : 0 < B := by unfold B; positivity
  have h2 (f g : C(K, ℝ)) : dist (F f) (F g) ^ 2 ≤ B * D f g := by
    have hd : 0 ≤ D f g := integral_nonneg fun x => mul_nonneg (hp' x) (sq_nonneg _)
    apply (Real.le_sqrt dist_nonneg (mul_nonneg hB.le hd)).mp
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro x
    apply (Real.le_sqrt dist_nonneg (mul_nonneg hB.le hd)).mpr
    rw [Real.dist_eq, sq_abs]
    apply (clip hl (W μ t x) (T μ t f x) (T μ t g x)).1.trans
    rw [tsum_diff ht]
    apply (smooth_bound ht (f.continuous.sub g.continuous) x).trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    unfold D
    refine integral_mono (ci (by fun_prop)) (ci (by fun_prop)) ?_
    intro y
    exact le_mul_of_one_le_left (sq_nonneg _) (hp y)
  obtain ⟨g, hg⟩ := fixed F D (hm.trans_le ha) hB h0 h1 h2
  have he (x : K) : g x = max (1 - (W μ t x + ‖T μ t g x‖)/L) 0 :=
    congrArg (fun f : C(K, ℝ) => f x) hg.symm
  have h01 (x : K) : 0 ≤ g x ∧ g x ≤ 1 := by
    rw [he]
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg
      (add_nonneg (hp' x) (norm_nonneg _)) hl'.le)) zero_le_one⟩
  refine ⟨g, h01, ?_, ?_⟩
  · have ht' := tc (μ := μ) ht g.continuous
    have h3 : (∫ x, ‖T μ t g x‖^2 ∂μ) ≤ ∫ x, W μ t x ∂μ := by
      apply (weighted ht g.continuous).trans
      refine integral_mono (ci (by fun_prop)) (ci hw) ?_
      intro x
      exact mul_le_of_le_one_right (hp' x) (pow_le_one₀ (h01 x).1 (h01 x).2)
    have h4 : (∫ _ : K, L ∂μ) ≤
        ∫ x, L * g x + W μ t x + 1 + ‖T μ t g x‖^2 ∂μ := by
      refine integral_mono (integrable_const _) (ci (by fun_prop)) ?_
      intro x
      have hi : 1 - (W μ t x + ‖T μ t g x‖)/L ≤ g x := by
        conv => rhs; rw [he]
        exact le_max_left _ _
      have hv := (le_div_iff₀ hl').mp (show 1 - g x ≤ (W μ t x + ‖T μ t g x‖)/L by linarith)
      nlinarith [sq_nonneg (‖T μ t g x‖ - 1)]
    rw [integral_const, smul_eq_mul, integral_add, integral_add, integral_add, integral_const_mul,
      integral_const, smul_eq_mul] at h4
    · apply le_of_mul_le_mul_left _ hl'
      linarith
    all_goals exact ci (by fun_prop)
  · intro x hx
    by_contra! hh
    exact hx ((he x).trans (max_eq_right (sub_nonpos.mpr ((one_le_div hl').mpr
      (by linarith [hp x])))))

/- Compare the exterior transform with an average of the smoothed transform
using the weight |z-x|⁻². After exchanging x and y, the difference admits
a bound by radial kernels at the two distances from z. -/
def phi (z x : ℂ) : ℝ := 1 / dist z x ^ 2
def obs (z x : ℂ) : ℂ := (z - x)⁻¹
def disc (t : ℝ) (z x y : ℂ) :=
  (phi z x : ℂ) * obs z y + (phi z y : ℂ) * obs z x -
    ((phi z x : ℂ) - (phi z y : ℂ)) * ker t x y

lemma obs_eq (z x : ℂ) : obs z x = (phi z x : ℂ) * conj (z-x) := by
  unfold obs phi
  rw [dist_eq_norm, Complex.sq_norm, Complex.inv_def]
  push_cast
  ring

lemma dsq (z x y : ℂ) :
    dist z y ^ 2 - dist z x ^ 2 = dist x y ^ 2 + 2 * (conj (z - x) * (x - y)).re := by
  simp only [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
    Complex.conj_im, Complex.conj_re, Complex.sub_re, Complex.sub_im]
  ring

set_option maxHeartbeats 600000 in
lemma disc_eq {t : ℝ} (ht : 0 < t) {z x y : ℂ} (hx : 0 < dist z x) (hy : 0 < dist z y) :
    disc t z x y = (phi z x : ℂ) * (phi z y : ℂ) *
      (2 * conj (z - x) + ((t^2 : ℝ) : ℂ) * ker t x y -
       2 * ((conj (z - x) * (x - y)).re : ℂ) * ker t x y) := by
  have hk : ((den t x y : ℂ)) * ker t x y = conj (x - y) :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (dp ht _ _).ne')
  have hh : (phi z x : ℂ) - (phi z y : ℂ) =
      (phi z x : ℂ) * (phi z y : ℂ) * ((dist z y ^ 2 - dist z x ^ 2 : ℝ) : ℂ) := by
    norm_cast
    unfold phi
    field_simp
  have he : conj (z - y) = conj (z - x) + conj (x - y) := by rw [← map_add, sub_add_sub_cancel]
  rw [disc, obs_eq, obs_eq, he, hh, dsq]
  rw [← hk]
  unfold den
  push_cast
  ring

lemma disc_small {t : ℝ} (ht : 0 < t) {z x y : ℂ} (hx : t ≤ dist z x) (hy : t ≤ dist z y)
    (hle : dist z x ≤ dist z y) :
    ‖disc t z x y‖ ≤ 10 * (phi z x * bump (dist z x) z y) := by
  have hr := ht.trans_le hx
  have hs := ht.trans_le hy
  have hd := dp ht x y
  have hk : ‖ker t x y‖ = dist x y / den t x y := by
    rw [ker, norm_div, RCLike.norm_conj, ← dist_eq_norm, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
  have h1 : ‖((t^2:ℝ):ℂ) * ker t x y‖ ≤ dist z x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hk,
      ← mul_div_assoc, div_le_iff₀ hd]
    apply le_trans _ (mul_le_mul_of_nonneg_right hx hd.le)
    unfold den
    nlinarith [mul_nonneg ht.le (sq_nonneg (t - dist x y)), pow_pos ht 3,
      mul_nonneg ht.le (sq_nonneg (dist x y))]
  have h2 : ‖2 * ((conj (z - x) * (x - y)).re : ℂ) * ker t x y‖ ≤ 2 * dist z x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2:ℂ)‖ = 2 by norm_num]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
    rw [norm_mul, RCLike.norm_conj, ← dist_eq_norm, ← dist_eq_norm, hk, ← mul_div_assoc,
      div_le_iff₀ hd, den]
    nlinarith [mul_nonneg hr.le (sq_nonneg t)]
  have h3 := (norm_sub_le (2 * conj (z-x) + ((t^2:ℝ):ℂ) * ker t x y)
    (2 * ((conj (z - x) * (x - y)).re : ℂ) * ker t x y)).trans
    (add_le_add (norm_add_le _ _ |>.trans (add_le_add le_rfl h1)) h2)
  rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num, RCLike.norm_conj, ← dist_eq_norm z x] at h3
  rw [disc_eq ht hr hs, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ phi z x by unfold phi; positivity),
    Real.norm_of_nonneg (show 0 ≤ phi z y by unfold phi; positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h3 (by unfold phi; positivity)) ?_
  unfold phi bump den
  field_simp
  nlinarith [sq_le_sq₀ hr.le hs.le |>.mpr hle]

lemma disc_le {t : ℝ} (ht : 0 < t) {z x y : ℂ} (hx : t ≤ dist z x) (hy : t ≤ dist z y) :
    ‖disc t z x y‖ ≤ 10 * (phi z x * bump (dist z x) z y) +
      10 * (phi z y * bump (dist z y) z x) := by
  rcases le_total (dist z x) (dist z y) with h|h
  · exact le_add_of_le_of_nonneg (disc_small ht hx hy h) (by unfold phi bump den; positivity)
  have he : disc t z x y = disc t z y x := by
    unfold disc
    rw [skew t x y]
    ring
  rw [he]
  exact le_add_of_nonneg_of_le (by unfold phi bump den; positivity) (disc_small ht hy hx h)

/- Integrate the symmetric comparison and divide by the total weight. -/
variable {K : Set ℂ} [CompactSpace K] {ν : Measure K} [IsFiniteMeasure ν]

lemma double_bound {A : K → K → ℂ} {R : K → K → ℝ}
    (ha : Continuous (fun p : K × K => A p.1 p.2))
    (hr : Continuous (fun p : K × K => R p.1 p.2))
    (h : ∀ x y, ‖A x y + A y x‖ ≤ R x y + R y x) :
    ‖∫ x, ∫ y, A x y ∂ν ∂ν‖ ≤ ∫ x, ∫ y, R x y ∂ν ∂ν := by
  have ha' : Continuous (fun p : K × K => A p.2 p.1) := ha.comp (show Continuous (fun p : K × K => (p.2,p.1)) by fun_prop)
  have hr' : Continuous (fun p : K × K => R p.2 p.1) := hr.comp (show Continuous (fun p : K × K => (p.2,p.1)) by fun_prop)
  let m := ν.prod ν
  have hi : ‖∫ p : K × K, A p.1 p.2 + A p.2 p.1 ∂m‖ ≤
      ∫ p : K × K, R p.1 p.2 + R p.2 p.1 ∂m :=
    (norm_integral_le_integral_norm _).trans
      (integral_mono (ci (ha.add ha').norm) (ci (hr.add hr')) fun p => h p.1 p.2)
  unfold m at hi
  rw [integral_add (ci ha) (ci ha'), integral_add (ci hr) (ci hr'), integral_prod _ (ci ha),
    integral_prod_symm _ (ci ha'), integral_prod _ (ci hr), integral_prod_symm _ (ci hr')] at hi
  dsimp only at hi
  rw [← two_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num] at hi
  linarith

set_option maxHeartbeats 900000 in
lemma outside {t C L : ℝ} (ht : 0 < t) (hg : growth ν C) (hc : 0 < C)
    (hm : 0 < ν univ) (hT : ∀ᵐ (x : K) ∂ν, ‖∫ y, ker t (x : ℂ) y ∂ν‖ ≤ L)
    {z : ℂ} (hz : ∀ x : K, t ≤ dist z (x : ℂ)) :
    ‖∫ x, obs z x ∂ν‖ ≤ 10 * (16*C+1) + L := by
  have hp (x : K) := ht.trans_le (hz x)
  have ho : Continuous (fun y : K => obs z y) := by
    unfold obs
    exact (continuous_const.sub continuous_subtype_val).inv₀ fun y =>
      norm_pos_iff.mp (by change 0 < ‖z - (y:ℂ)‖; rw [← dist_eq_norm]; exact hp y)
  have hf : Continuous (fun x : K => phi z x) :=
    continuous_const.div (by fun_prop) fun x => (pow_pos (hp x) 2).ne'
  have hfp (x : K) : 0 < phi z x := one_div_pos.mpr (pow_pos (hp x) 2)
  have hk : Continuous (fun p : K × K => ker t p.1 p.2) :=
    (kc ht).comp (show Continuous (fun p : K × K => ((p.1:ℂ),(p.2:ℂ))) by fun_prop)
  let A := fun x y : K => (phi z x : ℂ) * (obs z y - ker t x y)
  let R := fun x y : K => 10 * (phi z x * bump (dist z x) z y)
  have ha : Continuous (fun p : K × K => A p.1 p.2) :=
    (Complex.continuous_ofReal.comp (hf.comp continuous_fst)).mul ((ho.comp continuous_snd).sub hk)
  have hr : Continuous (fun p : K × K => R p.1 p.2) := by
    unfold R
    refine continuous_const.mul ((hf.comp continuous_fst).mul ?_)
    unfold bump
    exact Continuous.div (by fun_prop) (by unfold den; fun_prop)
      fun p => (dp (hp p.1) _ _).ne'
  have hi := double_bound (ν := ν) (A := A) (R := R) ha hr (by
    intro x y
    have he : A x y + A y x = disc t z x y := by
      unfold A disc
      rw [skew t y x]
      ring
    rw [he]
    exact disc_le ht (hz x) (hz y))

  let b (x : K) := ∫ y, ker t x y ∂ν
  have hb : Continuous b := by unfold b; apply pc; exact hk
  let M := ∫ x, phi z x ∂ν
  have hm' : 0 < M := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hfp x).le) (ci hf)).mpr
    exact hm.trans_le (measure_mono (fun x _ => (hfp x).ne'))
  have hR : (∫ x, ∫ y, R x y ∂ν ∂ν) ≤ 10 * (16*C+1) * M := by
    unfold M
    rw [← integral_const_mul]
    refine integral_mono (ci (pc (f := R) hr)) (ci (by fun_prop)) ?_
    intro x
    dsimp only [R]
    rw [integral_const_mul, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (bump_bound hg hc z (hp x)) (hfp x).le]
  have hL : ‖∫ x, (phi z x : ℂ) * b x ∂ν‖ ≤ L * M := by
    unfold M
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (ci (by fun_prop)) (ci (by fun_prop)) ?_)
    filter_upwards [hT] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfp x).le, mul_comm L]
    exact mul_le_mul_of_nonneg_left hx (hfp x).le
  have he : (∫ x, ∫ y, A x y ∂ν ∂ν) + (∫ x, (phi z x : ℂ) * b x ∂ν) =
      (M : ℂ) * (∫ x, obs z x ∂ν) := by
    unfold M
    rw [← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add (ci (pc (f := A) ha)) (ci (by fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A, b]
    rw [integral_const_mul, integral_sub (ci ho) (ci (kcont ht x))]
    ring
  have hsum := (norm_add_le _ _).trans (add_le_add (hi.trans hR) hL)
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm'.le] at hsum
  apply le_of_mul_le_mul_left _ hm'
  linarith

/- Choose L once for every scale and realize the fixed point as a density. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

lemma uniform {C : ℝ} (hg : growth μ C) (hc : 0 < C) (hm : 0 < μ.real univ)
    (hfin : energy μ < ⊤) :
    ∃ L : ℝ, 2 ≤ L ∧ ∀ t : ℝ, 0 < t →
      6 * (∫ x, W μ t x ∂μ) ≤ L * μ.real univ := by
  let m := μ.real univ
  let P := (energy μ).toReal + 3 * (m * (16*C+1)^2)
  have hp : 0 ≤ P := by unfold P m; positivity
  have hm' : 0 < m := hm
  refine ⟨6 + 24 * P / m, by linarith [div_nonneg (by positivity : 0 ≤ 24 * P) hm'.le], ?_⟩
  intro t ht
  have hq := qc (μ := μ) ht
  have h1 : Continuous (T μ t 1) := tc ht continuous_const
  have hi : (∫ x, Q μ t x ∂μ) ≤ P := by
    unfold Q
    rw [← tri_eq (cycont ht)]
    exact cy_bound ht hg hc hfin
  have he := massQ (μ := μ) ht
  unfold W
  rw [integral_add, integral_add, integral_const, smul_eq_mul, integral_const_mul,
    integral_const_mul]
  · change _ ≤ (6 + 24 * P / m) * m
    rw [add_mul, div_mul_cancel₀ _ hm'.ne']
    unfold m
    linarith
  all_goals exact ci (by fun_prop)

lemma smooth_measure {t L : ℝ} (ht : 0 < t) (hl : 2 ≤ L) (hm : 0 < μ.real univ)
    (hb : 6 * (∫ x, W μ t x ∂μ) ≤ L * μ.real univ) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ ν ≤ μ ∧ μ.real univ / 2 ≤ ν.real univ ∧
      ∀ᵐ (x : K) ∂ν, ‖∫ y, ker t (x : ℂ) y ∂ν‖ ≤ L := by
  obtain ⟨g, hg, hm', ht'⟩ := density ht hl hm hb
  let w := fun x => ENNReal.ofReal (g x)
  have hw : Measurable w := g.continuous.measurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂μ, w x < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hw1 (x : K) : (w x).toReal = g x := ENNReal.toReal_ofReal (hg x).1
  have hle : μ.withDensity w ≤ μ := by
    apply le_trans _ (withDensity_one (μ := μ)).le
    apply withDensity_mono
    exact ae_of_all _ fun x => (ENNReal.ofReal_le_ofReal (hg x).2).trans_eq ENNReal.ofReal_one
  have : IsFiniteMeasure (μ.withDensity w) := ⟨lt_of_le_of_lt (hle univ) (measure_lt_top μ _)⟩
  refine ⟨_, inferInstanceAs (IsFiniteMeasure (μ.withDensity w)), hle, ?_, ?_⟩
  · have he := integral_withDensity_eq_integral_toReal_smul hw hf (fun _ => (1:ℝ))
    simp only [integral_const, smul_eq_mul, mul_one, hw1] at he
    exact hm'.trans_eq he.symm
  rw [ae_withDensity_iff hw]
  refine ae_of_all _ fun x hx => ?_
  rw [integral_withDensity_eq_integral_toReal_smul hw hf]
  simp only [hw1, Complex.real_smul, mul_comm (↑(g _) : ℂ)]
  exact ht' x (fun h => hx (by simp [w, h]))

/- A weak cluster point retains at least half the mass. At each fixed exterior
point the reciprocal kernel is continuous and all sufficiently small scales
satisfy the same bound. -/
variable {K : Set ℂ} [CompactSpace K] {μ : Measure K} [IsFiniteMeasure μ]

lemma weak_real {l : Filter (FiniteMeasure K)} {ν : FiniteMeasure K} (hl : l ≤ 𝓝 ν)
    {f : K → ℝ} (hf : Continuous f) :
    Tendsto (fun m : FiniteMeasure K => ∫ x, f x ∂(m : Measure K)) l
      (𝓝 (∫ x, f x ∂(ν : Measure K))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto id l (𝓝 ν) from tendsto_id.mono_left hl)
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

lemma weak_complex {l : Filter (FiniteMeasure K)} {ν : FiniteMeasure K} (hl : l ≤ 𝓝 ν)
    {f : K → ℂ} (hf : Continuous f) :
    Tendsto (fun m : FiniteMeasure K => ∫ x, f x ∂(m : Measure K)) l
      (𝓝 (∫ x, f x ∂(ν : Measure K))) := by
  have he (m : FiniteMeasure K) :
      (↑(∫ x, (f x).re ∂(m : Measure K)) : ℂ) +
      ↑(∫ x, (f x).im ∂(m : Measure K)) * Complex.I = ∫ x, f x ∂(m : Measure K) := by
    have hi : (∫ x, (f x).im ∂(m : Measure K)) = (∫ x, f x ∂(m : Measure K)).im :=
      integral_im (ci hf)
    rw [iRe hf, hi, Complex.re_add_im]
  have h := (weak_real hl (Complex.continuous_re.comp hf)).ofReal.add
    ((weak_real hl (Complex.continuous_im.comp hf)).ofReal.mul_const Complex.I)
  simpa only [Function.comp_apply, he] using h

omit [IsFiniteMeasure μ] in
lemma limit {A : ℝ} (hm : 0 < μ.real univ)
    (h : ∀ t : ℝ, 0 < t → ∃ ν : FiniteMeasure K,
      (ν : Measure K).real univ ≤ μ.real univ ∧ μ.real univ / 2 ≤ (ν : Measure K).real univ ∧
      ∀ z : ℂ, (∀ x : K, t ≤ dist z (x : ℂ)) → ‖∫ x, obs z x ∂(ν : Measure K)‖ ≤ A) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ 0 < ν univ ∧
      ∀ z ∉ K, ‖∫ x, obs z x ∂ν‖ ≤ A := by
  let t := fun n : ℕ => 1 / ((n : ℝ)+1)
  choose v hv using fun n => h (t n) (by unfold t; positivity)
  let B : ℝ≥0 := (μ univ).toNNReal
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_compactSpace K B
  have hm' : Filter.map v atTop ≤ 𝓟 {m : FiniteMeasure K | m.mass ≤ B} := by
    rw [le_principal_iff, mem_map]
    exact Eventually.of_forall fun n => (show (v n).mass ≤ B from
      (show ((v n).mass : ℝ) ≤ (B : ℝ) from (hv n).1))
  obtain ⟨ν, _, hν⟩ := hcomp hm'
  let l := 𝓝 ν ⊓ Filter.map v atTop
  have : NeBot l := hν
  have hl : l ≤ 𝓝 ν := inf_le_left
  have hl' : l ≤ Filter.map v atTop := inf_le_right
  have hmν : μ.real univ / 2 ≤ (ν : Measure K).real univ := by
    have ht := weak_real hl (continuous_const (y := (1:ℝ)))
    simp only [integral_const, smul_eq_mul, mul_one] at ht
    apply ge_of_tendsto ht
    exact (show ∀ᶠ m : FiniteMeasure K in Filter.map v atTop,
      μ.real univ / 2 ≤ (m : Measure K).real univ from
      eventually_map.mpr (Eventually.of_forall fun n => (hv n).2.1)).filter_mono hl'
  have hpos := (half_pos hm).trans_le hmν
  refine ⟨(ν : Measure K), inferInstance, ENNReal.toReal_pos_iff.mp hpos |>.1, ?_⟩
  intro z hz
  have ho : Continuous (fun x : K => obs z x) := by
    unfold obs
    exact (continuous_const.sub continuous_subtype_val).inv₀
      fun x => sub_ne_zero.mpr (fun he => hz (by
        change z = (x : ℂ) at he
        rw [he]
        exact x.property))
  apply le_of_tendsto (weak_complex hl ho).norm
  apply Eventually.filter_mono hl'
  rw [eventually_map]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).isClosed.isOpen_compl.mem_nhds hz)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  apply (hv n).2.2 z
  intro x
  refine le_trans (le_of_lt hn) ?_
  rw [dist_comm]
  exact le_of_not_gt fun he => hr' (Metric.mem_ball.mpr he) x.property

lemma result (hm : 0 < μ.real univ) {C : ℝ} (hc : 0 < C) (hg : growth μ C)
    (hfin : energy μ < ⊤) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ 0 < ν univ ∧
      ∀ z ∉ K, ‖∫ w : K, (z - (w : ℂ))⁻¹ ∂ν‖ ≤ 1 := by
  obtain ⟨L, hl, hb⟩ := uniform hg hc hm hfin
  let A := 10 * (16*C+1) + L
  have hA : 0 < A := by unfold A; linarith
  have h : ∀ t : ℝ, 0 < t → ∃ ν : FiniteMeasure K,
      (ν : Measure K).real univ ≤ μ.real univ ∧ μ.real univ / 2 ≤ (ν : Measure K).real univ ∧
      ∀ z : ℂ, (∀ x : K, t ≤ dist z (x : ℂ)) → ‖∫ x, obs z x ∂(ν : Measure K)‖ ≤ A := by
    intro t ht
    obtain ⟨ν, hf, hle, hm', ht'⟩ := smooth_measure ht hl hm (hb t ht)
    have hg' : growth ν C := fun a r hr =>
      (ENNReal.toReal_mono (measure_ne_top μ _) (hle _)).trans (hg a r hr)
    have hp : 0 < ν univ := (ENNReal.toReal_pos_iff.mp ((half_pos hm).trans_le hm')).1
    exact ⟨⟨ν, hf⟩, ENNReal.toReal_mono (measure_ne_top μ _) (hle _), hm',
      fun _ hz => outside ht hg' hc hp ht' hz⟩
  obtain ⟨ν, hf, hp, hz⟩ := limit hm h
  let d := ENNReal.ofReal (1/A)
  have hd : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (d • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hd.lt_top (measure_lt_top ν _)⟩
  refine ⟨d • ν, inferInstance, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    have hd' : 0 < d := ENNReal.ofReal_pos.mpr (by positivity)
    exact pos_of_ne_zero (mul_ne_zero hd'.ne' hp.ne')
  intro z hzk
  rw [integral_smul_measure, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    show d.toReal = 1/A from ENNReal.toReal_ofReal (by positivity), one_div,
    inv_mul_le_iff₀ hA, mul_one]
  exact hz z hzk

end Melnikov

theorem OMA.solution : OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R2.H2 := by
  intro K hK c μ hf hp hg he
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C,hC,hg⟩ := hg
  exact Melnikov.result (μ := μ) (ENNReal.toReal_pos hp.ne' (measure_ne_top μ _))
    (by positivity : 0 < 2 * C) (Melnikov.enlarge hg hC) he

end
