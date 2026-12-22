import OMAStatements.S_mo_269404
import Mathlib

-- Problem: mo-269404
-- Upstream: https://mathoverflow.net/questions/269404
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace OMA.Aux_mo_269404
open OMA.S_mo_269404
variable {R : ℝ}

def U (R : ℝ) := {z : ℂ | 0 < 1 - z.im^2 + min 0 (2*z.re*R)}

def Q (z : ℂ) (y : Box R) := z^2 + 2*z*(y.val.1 : ℂ) + y.val.2

lemma good {z : ℂ} (hz : z ∈ U R) (y : Box R) : 0 < (Q z y).re := by
  have h : min 0 (2*z.re*R) ≤ 2*z.re*y.val.1 := by
    rcases le_total 0 (2*z.re) with hp | hp
    · exact (min_le_left _ _).trans (mul_nonneg hp y.property.1.1)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left y.property.2.1 hp)
  change 0 < 1 - z.im^2 + min 0 (2*z.re*R) at hz
  simp [Q, pow_two]
  nlinarith [show 1 ≤ y.val.2 from y.property.1.2]

def F (z : ℂ) (y : Box R) := Q z y ^ (-(1/2 : ℂ))
def D (z : ℂ) (y : Box R) := -(1/2 : ℂ) * Q z y ^ (-(1/2 : ℂ) - 1) *
  (2*z + 2*y.val.1)

lemma derivF {z : ℂ} (hz : z ∈ U R) (y : Box R) :
    HasDerivAt (fun w => F w y) (D z y) z := by
  have h : HasDerivAt (fun w => Q w y) (2*z + 2*y.val.1) z := by
    unfold Q
    convert! (((hasDerivAt_id' z).pow 2).add
      (((hasDerivAt_id' z).const_mul 2).mul_const (y.val.1 : ℂ))).add_const
        (y.val.2 : ℂ) using 1; norm_num
  exact h.cpow_const (Or.inl (good hz y))

lemma openU (R : ℝ) : IsOpen (U R) := by
  unfold U
  exact isOpen_lt continuous_const (by fun_prop)

variable (μ : Measure (Box R)) [IsFiniteMeasure μ]

lemma diffInt : DifferentiableOn ℂ (fun z => ∫ y, F z y ∂μ) (U R) := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((openU R).mem_nhds hz)
  have hc : ∀ w ∈ U R, Continuous (fun y : Box R => F w y) := by
    intro w hw
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (show Continuous (fun y : Box R => Q w y) by unfold Q; fun_prop).continuousAt.cpow
      continuousAt_const (Or.inl (good hw y))
  have hd : ∀ p : ℂ × Box R, p.1 ∈ U R → ContinuousAt (fun p => D p.1 p.2) p := by
    intro p hp
    have hq : Continuous (fun p : ℂ × Box R => Q p.1 p.2) := by unfold Q; fun_prop
    unfold D
    exact (continuousAt_const.mul (hq.continuousAt.cpow continuousAt_const
      (Or.inl (good hp p.2)))).mul (by fun_prop)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod
    (isCompact_univ (X := Box R))).exists_bound_of_continuousOn
      (f := fun p => D p.1 p.2) (fun p hp => (hd p (hsub hp.1)).continuousWithinAt)
  have hdz : Continuous (fun y : Box R => D z y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hd (z,y) hz).comp (f := fun y => (z,y)) (by fun_prop)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w y => F w y) (F' := fun w y => D w y)
    (Metric.closedBall_mem_nhds z hr)
    (by filter_upwards [(openU R).mem_nhds hz] with w hw using (hc w hw).aestronglyMeasurable)
    ((hc z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hdz.aestronglyMeasurable
    (ae_of_all μ fun y w hw => hC (w,y) ⟨hw,mem_univ _⟩)
    (integrable_const C)
    (ae_of_all μ fun y w hw => derivF (hsub hw) y)).2.differentiableAt.differentiableWithinAt

def G (c : ℝ) (z : ℂ) := (∫ y, F z y ∂μ) + (c : ℂ) *
  ((1 + z^2) ^ (1/2 : ℂ) + z)

lemma diffG (c : ℝ) : DifferentiableOn ℂ (G μ c) (U R) := by
  intro z hz
  have hp : 1 + z^2 ∈ Complex.slitPlane := by
    left
    change 0 < 1 - z.im^2 + min 0 (2*z.re*R) at hz
    simp [pow_two]
    nlinarith [min_le_left (0:ℝ) (2*z.re*R)]
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 + w^2) z := by fun_prop
  exact (diffInt μ z hz).add (differentiableAt_const _ |>.mul
    (((hd.hasDerivAt.cpow_const hp).differentiableAt.add (hasDerivAt_id' z).differentiableAt))).differentiableWithinAt

omit [IsFiniteMeasure μ] in
lemma realG (c t : ℝ) (ht : (t : ℂ) ∈ U R) :
    G μ c t = ((remainder μ t + c * (Real.sqrt (1+t^2) + t) : ℝ) : ℂ) := by
  unfold G remainder
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity), ← integral_complex_ofReal]
  push_cast
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have he : Q (t : ℂ) y = ((t^2 + 2*t*y.val.1 + y.val.2 : ℝ) : ℂ) := by
    unfold Q
    push_cast
    rfl
  have hp := good ht y
  rw [he, Complex.ofReal_re] at hp
  unfold F
  rw [he, one_div, Real.sqrt_eq_rpow, one_div, Complex.ofReal_cpow hp.le,
    Complex.cpow_neg]
  push_cast
  rw [one_div]

lemma disk_eq {t : ℝ} (ht : t < 0) : disk t = Real.sqrt (1+t^2) + t := by
  have hp (x : ℝ) : 0 < x^2 + t^2 := by nlinarith
  have hc : Continuous (fun x : ℝ => x / Real.sqrt (x^2 + t^2)) :=
    continuous_id.div (by fun_prop) (fun x => (Real.sqrt_pos.mpr (hp x)).ne')
  unfold disk
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.sqrt (x^2 + t^2)) _ (hc.intervalIntegrable _ _)]
  · simp [Real.sqrt_sq_eq_abs, abs_of_neg ht]
  · intro x _
    convert! ((((hasDerivAt_id' x).pow 2).add_const (t^2)).sqrt (hp x).ne') using 1
    norm_num
    ring

lemma extend (hR : 1 ≤ R) {a V c : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Ioo (-a) 0, remainder μ t + c * disk t = V)
    (t : ℝ) (ht : 0 < t) :
    remainder μ t + c * (Real.sqrt (1+t^2) + t) = V := by
  let b := -1 / (2*R)
  have hr : 0 < 2*R := by linarith
  have hb : b < 0 := div_neg_of_neg_of_pos (by norm_num) hr
  have hu (x : ℝ) (hx : x ∈ Ioi b) : (x : ℂ) ∈ U R := by
    have hh := (div_lt_iff₀ hr).mp (show -1 / (2*R) < x from hx)
    simp only [U, mem_ofPred_eq, Complex.ofReal_im, Complex.ofReal_re]
    rw [add_comm, ← neg_lt_iff_pos_add, lt_min_iff]
    constructor <;> nlinarith
  have han : AnalyticOnNhd ℝ (fun x : ℝ => G μ c x) (Ioi b) := by
    intro x hx
    have hg : AnalyticAt ℝ (G μ c) (x : ℂ) :=
      ((diffG μ c).analyticAt ((openU R).mem_nhds (hu x hx))).restrictScalars
    exact hg.comp (Complex.ofRealCLM.analyticAt x)
  obtain ⟨x,hx,hx0⟩ := exists_between (max_lt hb (neg_neg_of_pos ha))
  have he : (fun y : ℝ => G μ c y) =ᶠ[𝓝 x] fun _ => (V : ℂ) := by
    filter_upwards [Ioo_mem_nhds hx hx0] with y hy
    obtain ⟨hyb,hya⟩ := max_lt_iff.mp hy.1
    have e := h y ⟨hya,hy.2⟩
    rw [disk_eq hy.2] at e
    rw [realG μ c y (hu y hyb), e]
  have ht' : t ∈ Ioi b := hb.trans ht
  have eq := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ioi (show x ∈ Ioi b from (max_lt_iff.mp hx).1) he ht'
  change G μ c t = (V : ℂ) at eq
  rw [realG μ c t (hu t ht')] at eq
  exact Complex.ofReal_injective eq

lemma bounds (t : ℝ) (ht : 0 < t) :
    0 ≤ remainder μ t ∧ remainder μ t ≤ μ.real univ / t := by
  let f (y : Box R) := t^2 + 2*t*y.val.1 + y.val.2
  have hf (y : Box R) : t^2 ≤ f y := by
    have hy : 0 ≤ y.val.1 := y.property.1.1
    have hy' : 1 ≤ y.val.2 := y.property.1.2
    unfold f
    linarith [mul_nonneg (show 0 ≤ 2*t by positivity) hy]
  have hs (y : Box R) : t ≤ Real.sqrt (f y) :=
    (Real.sqrt_sq ht.le).symm.le.trans (Real.sqrt_le_sqrt (hf y))
  have hc : Continuous (fun y => 1 / Real.sqrt (f y)) :=
    continuous_const.div (by unfold f; fun_prop) (fun y => (ht.trans_le (hs y)).ne')
  constructor
  · exact integral_nonneg fun y => one_div_nonneg.mpr (Real.sqrt_nonneg _)
  · calc
      _ ≤ ∫ _y : Box R, 1 / t ∂μ :=
        integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) (fun y => one_div_le_one_div_of_le ht (hs y))
      _ = _ := by rw [integral_const, smul_eq_mul, ← mul_div_assoc, mul_one]

end OMA.Aux_mo_269404

open OMA.Aux_mo_269404 in
theorem OMA.solution : type_of% @OMA.S_mo_269404.main := by
  intro R hR μ inst V a hV ha
  rintro ⟨c,hc,h⟩
  have he := extend μ hR ha h
  rcases hc.eq_or_lt with hc0 | hc0
  · subst c
    let t := μ.real univ / V + 1
    have ht : 0 < t := by unfold t; positivity
    have hl : μ.real univ / t < V := by
      rw [div_lt_iff₀ ht, mul_comm V, ← div_lt_iff₀ hV]
      exact lt_add_one _
    linarith [(bounds μ t ht).2, he t ht]
  · let t := V / c + 1
    have ht : 0 < t := by unfold t; positivity
    have hl : V < t * c := (div_lt_iff₀ hc0).mp (lt_add_one _)
    nlinarith [(bounds μ t ht).1, he t ht, Real.sqrt_nonneg (1+t^2)]
