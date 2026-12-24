import OMAStatements.S_mo_176760
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

-- Credit: @ywb10150011

/-!
# Smooth superharmonic approximation with zero boundary values

Source: Tomás, MathOverflow 176760, https://mathoverflow.net/questions/176760
Agent: Codex, model: GPT-6.

Construct a positive superharmonic barrier r, zero on the boundary, by
composing a defining function first with an exponential and then with
a concave saturation. Smoothly clip the mollification of the zero
extension of u at m r. The clip agrees with m r in a boundary collar,
where convolution need not preserve superharmonicity. Inside, concavity
gives the sign of the Laplacian. For fixed m the cost of clipping the
gradient is controlled by the integral of the squared gradient difference
on {m r ≤ u}. A weighted Hardy estimate makes this cost vanish as m grows.

For the Hardy inequality compare L. D'Ambrosio and S. Dipierro,
Hardy inequalities on Riemannian manifolds and applications, Theorem 2.1
(https://arxiv.org/abs/1210.5723). We give the Euclidean argument below.
-/

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff ENNReal Convolution
open OMA.S_mo_176760
namespace Approx176760
noncomputable section
variable {n : ℕ}

/-! ## One-sided smoothing of the positive part -/

section
def theta (d s : ℝ) := Real.smoothTransition (d⁻¹ * s - 1)
def cap (d s : ℝ) := ∫ t in (0 : ℝ)..s, theta d t

lemma smooth_theta (d : ℝ) : ContDiff ℝ ∞ (theta d) := by
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const : ContDiff ℝ ∞ (fun s : ℝ => d⁻¹ * s - 1))

lemma theta_mono {d : ℝ} (hd : 0 < d) : Monotone (theta d) := by
  intro x y h
  exact Real.smoothTransition.monotone
    (sub_le_sub (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)) (le_refl 1))

lemma cap_deriv (d x : ℝ) : HasDerivAt (cap d) (theta d x) x := by
  have h := (smooth_theta d).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma smooth_cap (d : ℝ) : ContDiff ℝ ∞ (cap d) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (cap_deriv d x).differentiableAt, ?_⟩
  rw [show deriv (cap d) = theta d from funext fun x => (cap_deriv d x).deriv]
  exact smooth_theta d

lemma theta_zero {d s : ℝ} (hd : 0 < d) (hs : s ≤ d) : theta d s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hd.le)
  rw [inv_mul_cancel₀ hd.ne'] at h
  exact sub_nonpos.mpr h

lemma theta_one {d s : ℝ} (hd : 0 < d) (hs : 2*d ≤ s) : theta d s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hd.le)
  rw [mul_left_comm, inv_mul_cancel₀ hd.ne', mul_one] at h
  linarith

lemma cap_zero {d s : ℝ} (hd : 0 < d) (hs : s ≤ d) : cap d s = 0 := by
  have h : EqOn (theta d) (fun _ => (0 : ℝ)) (uIcc (0 : ℝ) s) := by
    intro t ht
    exact theta_zero hd (ht.2.trans (sup_le hd.le hs))
  unfold cap
  rw [intervalIntegral.integral_congr h]
  simp

lemma cap_bounds {d s : ℝ} (hd : 0 < d) : 0 ≤ cap d s ∧ cap d s ≤ max s 0 ∧
    s - 2 * d ≤ cap d s := by
  rcases le_total s 0 with hs | hs
  · rw [cap_zero hd (hs.trans hd.le), max_eq_right hs]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  have hg : 0 ≤ cap d s := intervalIntegral.integral_nonneg hs
    (fun _ _ => Real.smoothTransition.nonneg _)
  have hc := (smooth_theta d).continuous
  refine ⟨hg, ?_, ?_⟩
  · rw [max_eq_left hs]
    have h1 : cap d s ≤ ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hs (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun _ _ => Real.smoothTransition.le_one _)
    simpa using h1
  · rcases le_total s (2*d) with h | h
    · exact (sub_nonpos.mpr h).trans hg
    have ho : EqOn (theta d) (fun _ => (1 : ℝ)) (uIcc (2*d) s) := by
      rw [uIcc_of_le h]
      exact fun _ hx => theta_one hd hx.1
    have hp : 0 ≤ ∫ t in (0 : ℝ)..(2*d), theta d t :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => Real.smoothTransition.nonneg _)
    unfold cap
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable 0 (2*d)) (hc.intervalIntegrable (2*d) s),
        intervalIntegral.integral_congr ho, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_left hp

theorem value_bounds {a b d : ℝ} (hd : 0 < d) :
    min a b ≤ a - cap d (a-b) ∧ a - cap d (a-b) ≤ min a b + 2*d := by
  obtain ⟨h0, h1, h2⟩ := cap_bounds (s := a-b) hd
  rcases le_total a b with h | h
  · rw [min_eq_left h, cap_zero hd ((sub_nonpos.mpr h).trans hd.le)]
    constructor <;> linarith
  · rw [min_eq_right h]
    rw [max_eq_left (sub_nonneg.mpr h)] at h1
    constructor <;> linarith

/-- After summing, the second term may have either sign in the strip where its weight is zero. -/
theorem sign {d r A B g : ℝ} (hd : 0 < d) (hA : A ≤ 0) (hg : 0 ≤ g)
    (hB : r ≤ d ∨ B ≤ 0) :
    (1 - theta d r) * A + theta d r * B - deriv (theta d) r * g ≤ 0 := by
  have h₁ : theta d r ≤ 1 := Real.smoothTransition.le_one _
  have h₂ : 0 ≤ theta d r := Real.smoothTransition.nonneg _
  have h₃ : 0 ≤ deriv (theta d) r := (theta_mono hd).deriv_nonneg
  have hm : theta d r * B ≤ 0 := by
    rcases hB with hr | hB
    · rw [theta_zero hd hr, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos h₂ hB
  exact sub_nonpos.mpr ((add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁) hA)
    hm).trans (mul_nonneg h₃ hg))

end

/-! ## Euclidean differentiation -/

section
variable {f g : E n → ℝ} {h : ℝ → ℝ}

lemma diffS (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma smoothD (i : Fin n) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma suppD (i : Fin n) (f : E n → ℝ) : tsupport (D i f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  apply subset_tsupport
  intro he
  exact hx (show (fderiv ℝ f x) (EuclideanSpace.single i 1) = 0 by rw [he]; rfl)

lemma compD (i : Fin n) (hf : HasCompactSupport f) : HasCompactSupport (D i f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (suppD i f)

lemma smoothLap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  unfold lap
  exact ContDiff.sum fun i _ => smoothD i (smoothD i hf)

lemma D_sub (i : Fin n) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D i (fun x => f x - g x) = fun x => D i f x - D i g x := by
  funext x
  unfold D
  rw [fderiv_fun_sub (hf x) (hg x)]
  rfl

lemma D_mul (i : Fin n) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    D i (fun x => f x * g x) = fun x => f x * D i g x + g x * D i f x := by
  funext x
  unfold D
  rw [fderiv_fun_mul (hf x) (hg x)]
  rfl

lemma D_scale (i : Fin n) (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    D i (fun x => c * f x) = fun x => c * D i f x := by
  funext x
  unfold D
  rw [fderiv_const_mul (diffS hf x)]
  rfl

lemma lap_scale (c : ℝ) (hf : ContDiff ℝ ∞ f) (x : E n) :
    lap (fun y => c * f y) x = c * lap f x := by
  unfold lap
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [D_scale i c hf, D_scale i c (smoothD i hf)]

lemma D_comp (i : Fin n) {h' : ℝ → ℝ} (hh : ∀ x, HasDerivAt h (h' x) x)
    (hf : Differentiable ℝ f) :
    D i (fun x => h (f x)) = fun x => h' (f x) * D i f x := by
  funext x
  have he := ((hh (f x)).comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv
  change fderiv ℝ (h ∘ f) x _ = _
  rw [he]
  rfl

lemma lap_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E n) :
    lap (fun y => f y - g y) x = lap f x - lap g x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D_sub i (diffS hf) (diffS hg), D_sub i (diffS (smoothD i hf)) (diffS (smoothD i hg))]

def gradSq (f : E n → ℝ) (x : E n) := ∑ i, (D i f x)^2

lemma lap_comp {h' h'' : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt h (h' x) x)
    (h₂ : ∀ x, HasDerivAt h' (h'' x) x) (hf : ContDiff ℝ ∞ f) (x : E n) :
    lap (fun y => h (f y)) x = h' (f x) * lap f x + h'' (f x) * gradSq f x := by
  have hh' : Differentiable ℝ h' := fun y => (h₂ y).differentiableAt
  unfold lap gradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_comp i h₁ (diffS hf), D_mul i (show Differentiable ℝ (fun y => h' (f y)) from hh'.comp (diffS hf)) (diffS (smoothD i hf))]
  rw [D_comp i h₂ (diffS hf)]
  ring

end

/-! ## A concave smooth minimum -/

section
/-- A regularized minimum that agrees with its first argument at small gaps. -/
def clip (d : ℝ) (a b : E n → ℝ) : E n → ℝ := fun x => a x - cap d (a x - b x)

variable {a b : E n → ℝ} {d : ℝ}

lemma Dclip (i : Fin n) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : E n) :
    D i (clip d a b) x = (1 - theta d (a x - b x)) * D i a x +
      theta d (a x - b x) * D i b x := by
  have hs : ContDiff ℝ ∞ (fun x => a x - b x) := ha.sub hb
  have hc : ContDiff ℝ ∞ (fun x => cap d (a x - b x)) := (smooth_cap d).comp hs
  unfold clip
  rw [D_sub i (diffS ha) (diffS hc), D_comp i (cap_deriv d) (diffS hs),
    D_sub i (diffS ha) (diffS hb)]
  ring

lemma smoothClip (d : ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (clip d a b) := ha.sub ((smooth_cap d).comp (ha.sub hb))

lemma lapClip {x : E n} (hd : 0 < d) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hA : lap a x ≤ 0 ∨ 2*d ≤ a x - b x)
    (hB : a x - b x ≤ d ∨ lap b x ≤ 0) : lap (clip d a b) x ≤ 0 := by
  have hs : ContDiff ℝ ∞ (fun x => a x - b x) := ha.sub hb
  have hc : ContDiff ℝ ∞ (fun x => cap d (a x - b x)) := (smooth_cap d).comp hs
  have ht : ∀ s, HasDerivAt (theta d) (deriv (theta d) s) s :=
    fun s => (((smooth_theta d).differentiable (by simp)) s).hasDerivAt
  have hg : 0 ≤ gradSq (fun y => a y - b y) x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold clip
  rw [lap_sub ha hc, lap_comp (cap_deriv d) ht hs, lap_sub ha hb]
  rcases hA with hA | hA
  · linarith only [sign hd hA hg hB]
  · rw [theta_one hd hA]
    have h : lap b x ≤ 0 := hB.resolve_left (by linarith)
    have hn : 0 ≤ deriv (theta d) (a x - b x) := (theta_mono hd).deriv_nonneg
    linarith only [h, mul_nonneg hn hg]

lemma pos_cap_gap {s d : ℝ} (hd : 0 < d) (hs : 0 < s) : 0 < s - cap d s := by
  have hg : Monotone (fun t => t - cap d t) := by
    have h t : HasDerivAt (fun y => y - cap d y) (1 - theta d t) t :=
      (hasDerivAt_id' t).sub (cap_deriv d t)
    apply monotone_of_deriv_nonneg (fun t => (h t).differentiableAt)
    intro t
    rw [(h t).deriv]
    exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  exact lt_of_lt_of_le (a := 0) (b := min d s - cap d (min d s))
    (by rw [cap_zero hd (min_le_left _ _), sub_zero]; exact lt_min hd hs) (hg (min_le_right _ _))

end

/-! ## A positive superharmonic defining barrier -/

section
variable {Ω : Set (E n)} {f : E n → ℝ}

lemma gradSq_nonneg (f : E n → ℝ) (x : E n) : 0 ≤ gradSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradSq_cont (hf : ContDiff ℝ ∞ f) : Continuous (gradSq f) :=
  continuous_finsetSum _ fun i _ => (smoothD i hf).continuous.pow 2

lemma find_rate (hk : IsCompact (frontier Ω)) (hf : ContDiff ℝ ∞ f)
    (hn : ∀ x ∈ frontier Ω, ∃ i, D i f x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ frontier Ω, lap f x < c * gradSq f x := by
  let U := fun c : ℝ => {x | lap f x < c * gradSq f x}
  have hop : ∀ c, IsOpen (U c) := fun c =>
    isOpen_lt (smoothLap hf).continuous (continuous_const.mul (gradSq_cont hf))
  have hmono : Monotone U := by
    intro c e h x hx
    exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right h (gradSq_nonneg f x))
  have hcover : frontier Ω ⊆ ⋃ c, U c := by
    intro x hx
    obtain ⟨i, hi⟩ := hn x hx
    have hpos : 0 < gradSq f x :=
      Finset.sum_pos' (fun j _ => sq_nonneg (D j f x)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    exact mem_iUnion.mpr ⟨lap f x / gradSq f x + 1,
      (div_lt_iff₀ hpos).mp (lt_add_one _)⟩
  obtain ⟨c,hc⟩ := hk.elim_directed_cover U hop hcover hmono.directed_le
  exact ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x hx => hmono (le_max_right _ _) (hc hx)⟩

def raiseS (c t : ℝ) := 1 - Real.exp (-c * t)

lemma raise_lap {c : ℝ} (hc : 0 < c) (hf : ContDiff ℝ ∞ f)
    {x : E n} (hl : lap f x < c * gradSq f x) :
    lap (fun z => raiseS c (f z)) x < 0 := by
  have e (t : ℝ) : HasDerivAt (fun y => Real.exp (-c * y)) (Real.exp (-c * t) * (-c)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-c)).exp
  have r1 (t : ℝ) : HasDerivAt (raiseS c) (-(Real.exp (-c * t) * (-c))) t := (e t).const_sub 1
  have r2 (t : ℝ) : HasDerivAt (fun y => -(Real.exp (-c * y) * (-c)))
      (-(Real.exp (-c*t) * (-c) * (-c))) t := ((e t).mul_const (-c)).neg
  rw [lap_comp r1 r2 hf]
  linarith only [mul_neg_of_pos_of_neg (mul_pos (Real.exp_pos (-c*f x)) hc) (sub_neg.mpr hl)]

lemma lap_zero (x : E n) : lap (fun _ => 0) x = 0 := by
  have h (i : Fin n) : D i (fun _ => 0) = fun _ => 0 := by funext y; simp [D]
  simp only [lap, h, Finset.sum_const_zero]

/-- A smooth positive superharmonic barrier on an arbitrary smooth bounded domain. -/
def Barrier (Ω : Set (E n)) (r : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ r ∧ (∀ x ∈ Ω, 0 < r x) ∧ (∀ x ∈ frontier Ω, r x = 0) ∧
    ∀ x ∈ Ω, lap r x ≤ 0

lemma positive_floor {K : Set (E n)} (hk : IsCompact K) (hf : Continuous f)
    (hp : ∀ x ∈ K, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, 2*δ ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn h hf.continuousOn
  exact ⟨f x / 2, half_pos (hp x hx), fun y hy => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hmin hy⟩

lemma barrier_exists (ho : Domain Ω) : ∃ r, Barrier Ω r := by
  obtain ⟨hop, _, hb, d, hd, hΩ, hfr⟩ := ho
  have hk := hb.isCompact_closure
  have hk' := hk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨c,hc,hl⟩ := find_rate (f := d) hk' hd (fun x hx => (hfr x hx).2)
  let a : E n → ℝ := fun x => raiseS c (d x)
  have ha : ContDiff ℝ ∞ a := contDiff_const.sub (contDiff_const.mul hd).exp
  have hap (x) (hx : x ∈ Ω) : 0 < a x := by
    have h : 0 < d x := by rw [hΩ] at hx; exact hx
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) h))
  have ha0 (x) (hx : x ∈ frontier Ω) : a x = 0 := by simp [a,raiseS,(hfr x hx).1]
  have hL (x) (hx : x ∈ frontier Ω) : lap a x < 0 := raise_lap hc hd (hl x hx)
  have hcore : ∀ x ∈ closure Ω ∩ {z | 0 ≤ lap a z}, 0 < a x := by
    rintro x ⟨hx,hlx⟩
    apply hap
    by_contra hn
    exact (not_lt.mpr hlx) (hL x (by rw [hop.frontier_eq]; exact ⟨hx,hn⟩))
  obtain ⟨δ,hδ,hcut⟩ := positive_floor
    (hk.inter_right (isClosed_le continuous_const (smoothLap ha).continuous)) ha.continuous hcore
  refine ⟨clip δ a (fun _ => 0), smoothClip δ ha contDiff_const, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [clip, sub_zero] using pos_cap_gap hδ (hap x hx)
  · intro x hx
    simp [clip,ha0 x hx, cap_zero hδ hδ.le]
  · intro x hx
    refine lapClip hδ ha contDiff_const ?_ (Or.inr (lap_zero x).le)
    rcases le_total (lap a x) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa only [sub_zero] using hcut x ⟨subset_closure hx,h⟩)

end

/-! ## The weighted energy inequality on test functions -/

section
variable {Ω : Set (E n)} {r w : E n → ℝ}

lemma smoothQuotient (hr : Barrier Ω r) (hw : Test Ω w) :
    ContDiff ℝ ∞ (w / r) ∧ HasCompactSupport (w / r) ∧
    (fun x => (w / r) x * r x) = w := by
  have hz : ∀ x, x ∉ tsupport w → w x = 0 := fun _ hx => image_eq_zero_of_notMem_tsupport hx
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_), ?_, ?_⟩
  · by_cases hx : x ∈ tsupport w
    · exact hw.1.contDiffAt.div hr.1.contDiffAt (hr.2.1 x (hw.2.2 hx)).ne'
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [Pi.div_apply, show w y = 0 from hy]
  · apply HasCompactSupport.of_support_subset_isCompact hw.2.1
    intro x hx
    by_contra hn
    exact hx (by simp [hz x hn])
  · funext x
    by_cases hx : x ∈ tsupport w
    · exact div_mul_cancel₀ _ (hr.2.1 x (hw.2.2 hx)).ne'
    simp [hz x hx]

lemma splitHardy (W R A B : ℝ) :
    (W * B)^2 ≤ 4 * (W * B + R * A)^2 -
      2 * ((W * R * A + W * (W * B + R * A)) * B) := by
  nlinarith only [sq_nonneg (W*B + 2*R*A)]

lemma intPair {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) : Integrable (fun x => f x * g x) := by
  exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (
    show HasCompactSupport (f * g) from kf.mul_right)

lemma partsD (i : Fin n) {f g : E n → ℝ} (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * D i g x) = -(∫ x, D i f x * g x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (intPair (smoothD i hf) (compD i kf) hg) (intPair hf kf (smoothD i hg))
    (intPair hf kf hg) (fun x _ => diffS hf x) (fun x _ => diffS hg x)

lemma intSq {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) :
    Integrable (fun x => (f x)^2) := by
  simpa only [pow_two] using intPair hf kf hf

lemma intWeight (hr : Barrier Ω r) (hw : Test Ω w) (i : Fin n) :
    Integrable (fun x => (w x / r x * D i r x)^2) := by
  obtain ⟨hq,hk,_⟩ := smoothQuotient hr hw
  exact intSq (f := (w / r) * D i r) (hq.mul (smoothD i hr.1)) hk.mul_right

lemma hardyD (hr : Barrier Ω r) (hw : Test Ω w) (i : Fin n) :
    (∫ x, (w x / r x * D i r x)^2) ≤ 4 * (∫ x, (D i w x)^2) +
    2 * (∫ x, (w * (w / r)) x * D i (D i r) x) := by
  obtain ⟨hq,hk,he⟩ := smoothQuotient hr hw
  let q := w / r
  let p := w * q
  have hp : ContDiff ℝ ∞ p := hw.1.mul hq
  have kp : HasCompactSupport p := hw.2.1.mul_right
  have h1 : D i w = fun x => q x * D i r x + r x * D i q x := by
    have h := D_mul i (diffS hq) (diffS hr.1)
    rw [he] at h
    exact h
  have h2 : D i p = fun x => w x * D i q x + q x * D i w x :=
    D_mul i (diffS hw.1) (diffS hq)
  rw [partsD i hp kp (smoothD i hr.1), mul_neg, ← sub_eq_add_neg,
    ← integral_const_mul, ← integral_const_mul, ← integral_sub
    ((intSq (smoothD i hw.1) (compD i hw.2.1)).const_mul _)
    ((intPair (smoothD i hp) (compD i kp) (smoothD i hr.1)).const_mul _)]
  refine integral_mono (intWeight hr hw i) (((intSq (smoothD i hw.1)
    (compD i hw.2.1)).const_mul _).sub
      ((intPair (smoothD i hp) (compD i kp) (smoothD i hr.1)).const_mul _)) ?_
  intro x
  change (q x * D i r x)^2 ≤ 4 * (D i w x)^2 - 2 * (D i p x * D i r x)
  have hh : w x = q x * r x := (congrFun he x).symm
  simp only [h2, h1, hh]
  exact splitHardy _ _ _ _

lemma hardySmooth (hr : Barrier Ω r) (hw : Test Ω w) (i : Fin n) :
    (∫ x, (w x / r x * D i r x)^2) ≤ 4 * (∑ j, ∫ x, (D j w x)^2) := by
  obtain ⟨hq,_,_⟩ := smoothQuotient hr hw
  let p := w * (w / r)
  have hp : ContDiff ℝ ∞ p := hw.1.mul hq
  have kp : HasCompactSupport p := hw.2.1.mul_right
  have hnon : (∑ j, ∫ x, p x * D j (D j r) x) ≤ 0 := by
    rw [← integral_finsetSum _ (fun j _ => intPair hp kp (smoothD j (smoothD j hr.1)))]
    apply integral_nonpos
    intro x
    change (∑ j, p x * D j (D j r) x) ≤ 0
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ Ω
    · apply mul_nonpos_of_nonneg_of_nonpos _ (hr.2.2.2 x hx)
      change 0 ≤ w x * (w x / r x)
      rw [← mul_div_assoc, ← sq]
      exact div_nonneg (sq_nonneg _) (hr.2.1 x hx).le
    · have hwx : w x = 0 := image_eq_zero_of_notMem_tsupport (mt (@hw.2.2 x) hx)
      simp [p, hwx]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hardyD hr hw j)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hu
  exact (Finset.single_le_sum (f := fun j => ∫ x, (w x / r x * D j r x)^2)
    (fun j _ => integral_nonneg (fun x => sq_nonneg _)) (Finset.mem_univ i)).trans
      (hu.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnon)))

end

/-! ## Subsequences and Fatou bounds -/

section
variable {μ : Measure (E n)} {u : E n → ℝ}

lemma norm2_formula (h : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (∫ x, u x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
      ofReal_integral_eq_lintegral_ofReal h.integrable_sq
        (Eventually.of_forall (fun x => sq_nonneg _))]
  norm_num
  simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]

lemma subseq_ae {w : ℕ → E n → ℝ} (hw : ∀ j, MemLp (w j) 2 μ) (hu : MemLp u 2 μ)
    (h : Tendsto (fun j => ∫ x, (w j x - u x)^2 ∂μ) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun j => w (k j) x) atTop (𝓝 (u x)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    (fun j => (hw j).1) hu.1 ?_).exists_seq_tendsto_ae
  simp_rw [norm2_formula ((hw _).sub hu)]
  have ht := (ENNReal.tendsto_ofReal h).ennrpow_const (1/2)
  simpa only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2),
    Pi.sub_apply] using ht

lemma bound_ae_limit {F : ℕ → E n → ℝ} (hm : AEStronglyMeasurable u μ)
    (hp : ∀ x, 0 ≤ u x) (hi : ∀ j, Integrable (F j) μ)
    (hn : ∀ j x, 0 ≤ F j x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (u x)))
    {M : ℝ} (hb : ∀ᶠ j in atTop, (∫ x, F j x ∂μ) ≤ M) :
    Integrable u μ := by
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr ?_⟩
  let G := fun j x => ENNReal.ofReal (F j x)
  calc
    _ = ∫⁻ x, liminf (fun j => G j x) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx using (ENNReal.tendsto_ofReal hx).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ x, G j x ∂μ) atTop :=
      lintegral_liminf_le' (fun j => (hi j).aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal M := by
      refine liminf_le_of_le (h := ?_)
      intro b h
      obtain ⟨j,hj,hj'⟩ := (h.and hb).exists
      apply hj.trans
      rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall (hn j))]
      exact ENNReal.ofReal_le_ofReal hj'
    _ < ⊤ := ENNReal.ofReal_lt_top

end

/-! ## Passing the weight estimate to the Sobolev closure -/

section
lemma sq_add_bd (A B : ℝ) : (A + B)^2 ≤ 2*A^2 + 2*B^2 := by
  nlinarith only [sq_nonneg (A-B)]

lemma splitEnergy {μ : Measure (E n)} {v w : E n → ℝ}
    (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, v x ^ 2 ∂μ) ≤ 2 * (∫ x, (v x - w x)^2 ∂μ) + 2 * (∫ x, w x ^ 2 ∂μ) := by
  have hi : Integrable (fun x => 2 * (v x - w x)^2) μ :=
    (hv.sub hw).integrable_sq.const_mul _
  have hj := hw.integrable_sq.const_mul (2:ℝ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono hv.integrable_sq (hi.add hj) (fun x => ?_)
  simpa only [sub_add_cancel] using sq_add_bd (v x - w x) (w x)

variable {Ω : Set (E n)} {r u : E n → ℝ} {g : Fin n → E n → ℝ}

/-- The needed weighted Hardy estimate passes to H¹₀ by approximation and Fatou. -/
lemma weight_integrable (hr : Barrier Ω r) (hu : H10 Ω u g) (i : Fin n) :
    Integrable (fun x => (u x / r x * D i r x)^2) := by
  obtain ⟨hu, hg, _, _, w, hw, hc⟩ := hu
  have hw' (j : ℕ) : MemLp (w j) 2 volume :=
    (hw j).1.continuous.memLp_of_hasCompactSupport (hw j).2.1
  obtain ⟨k,hk,ht⟩ := subseq_ae hw' hu hc.1
  have hev : ∀ᶠ j in atTop, ∀ l, (∫ x, (D l (w (k j)) x - g l x)^2) ≤ 1 := by
    apply eventually_all.mpr
    exact fun l => ((hc.2 l).comp hk.tendsto_atTop).eventually_le_const zero_lt_one
  refine bound_ae_limit
    (F := fun j x => (w (k j) x / r x * D i r x)^2)
    (M := 4 * ∑ l, (2 + 2 * (∫ x, g l x ^ 2)))
    ((((hu.aemeasurable.div hr.1.continuous.aemeasurable).aestronglyMeasurable).mul
      (smoothD i hr.1).continuous.aestronglyMeasurable).pow 2)
    (fun _ => sq_nonneg _) (fun j => intWeight hr (hw (k j)) i)
    (fun _ _ => sq_nonneg _) ?_ ?_
  · filter_upwards [ht] with x hx using ((hx.div_const (r x)).mul_const (D i r x)).pow 2
  · filter_upwards [hev] with j hj
    refine (hardySmooth hr (hw (k j)) i).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ => ?_) (by norm_num))
    have hd : MemLp (D l (w (k j))) 2 volume :=
      (smoothD l (hw (k j)).1).continuous.memLp_of_hasCompactSupport (compD l (hw (k j)).2.1)
    exact (splitEnergy hd (hg l)).trans (by linarith only [hj l])

end

/-! ## Differentiating convolutions -/

section
open ContinuousLinearMap
variable {f u : E n → ℝ}

def cv (f u : E n → ℝ) : E n → ℝ := f ⋆[lsmul ℝ ℝ, volume] u

lemma cv_eval (f u : E n → ℝ) (x : E n) :
    cv f u x = ∫ y, f (x - y) * u y := by
  unfold cv
  rw [convolution_eq_swap]
  rfl

lemma cv_smooth (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (cv f u) :=
  hk.contDiff_convolution_left (lsmul ℝ ℝ) hf hu

lemma Dcv (i : Fin n) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : LocallyIntegrable u volume) : D i (cv f u) = cv (D i f) u := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  funext x
  have h := hk.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hu x
  have hf' := hf.continuous_fderiv (by simp)
  have he := (hk.fderiv ℝ).convolutionExists_left (precompL (E n) L) hf' hu x
  change fderiv ℝ (f ⋆[L, volume] u) x _ = (D i f ⋆[L, volume] u) x
  rw [h.fderiv, convolution_def, integral_apply he.integrable, convolution_def]
  rfl

lemma flipD (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (x : E n) (i : Fin n) :
    D i (fun y => f (x-y)) = fun y => - D i f (x-y) := by
  funext y
  have h : HasFDerivAt (fun z => x-z) (-(ContinuousLinearMap.id ℝ (E n))) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  have h1 := ((diffS hf (x-y)).hasFDerivAt.comp y h).fderiv
  change fderiv ℝ (f ∘ (fun z => x-z)) y _ = _
  rw [h1]
  simp [D]

lemma flipLap (f : E n → ℝ) (hf : ContDiff ℝ ∞ f) (x y : E n) :
    lap (fun z => f (x-z)) y = lap f (x-y) := by
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flipD f hf]
  have hh : ∀ h : E n → ℝ, D i (fun z => -h z) = fun z => -D i h z := by
    intro h
    funext z
    simp [D, fderiv_fun_neg]
  rw [hh (fun z => D i f (x-z)), flipD _ (smoothD i hf)]
  exact neg_neg _

lemma lapcv (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : LocallyIntegrable u volume) (x : E n) :
    lap (cv f u) x = ∫ y, u y * lap (fun z => f (x-z)) y := by
  have intD (i : Fin n) : Integrable (fun y => D i (D i f) (x-y) * u y) := by
    exact ((compD i (compD i hk)).convolutionExists_left (lsmul ℝ ℝ)
      (smoothD i (smoothD i hf)).continuous hu x).integrable_swap
  simp_rw [flipLap f hf x, mul_comm (u _), lap, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => intD i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Dcv i hf hk hu, Dcv i (smoothD i hf) (compD i hk) hu, cv_eval]

end

/-! ## Mollification in the interior -/

section
def stepR (k : ℕ) := 1 / ((k : ℝ)+1)
lemma stepR_pos (k : ℕ) : 0 < stepR k := by unfold stepR; positivity
lemma stepR_lim : Tendsto stepR atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def bump (n k : ℕ) : ContDiffBump (0 : E n) :=
  ⟨stepR k / 2, stepR k, half_pos (stepR_pos k), half_lt_self (stepR_pos k)⟩

def ker (k : ℕ) : E n → ℝ := (bump n k).normed volume
def moll (k : ℕ) (u : E n → ℝ) := cv (ker k) u

lemma kerS (n k : ℕ) : ContDiff ℝ ∞ (@ker n k) := (bump n k).contDiff_normed
lemma kerC (n k : ℕ) : HasCompactSupport (@ker n k) := (bump n k).hasCompactSupport_normed
lemma kerN (k : ℕ) (x : E n) : 0 ≤ ker k x := (bump n k).nonneg_normed x
lemma kerI (n k : ℕ) : (∫ x : E n, ker k x) = 1 := (bump n k).integral_normed
lemma kerInt (n k : ℕ) : Integrable (@ker n k) := (bump n k).integrable_normed

variable {Ω : Set (E n)} {u : E n → ℝ} {g : Fin n → E n → ℝ}

lemma mollS (k : ℕ) (hu : MemLp u 2 volume) : ContDiff ℝ ∞ (moll k u) :=
  cv_smooth (kerS _ _) (kerC _ _) (hu.locallyIntegrable (by norm_num))

lemma mollN (hu : ∀ᵐ x, 0 ≤ u x) (k : ℕ) (x : E n) : 0 ≤ moll k u x := by
  rw [moll, cv_eval]
  exact integral_nonneg_of_ae (hu.mono (fun y hy => mul_nonneg (kerN k (x-y)) hy))

lemma flippedS (x : E n) (k : ℕ) : ContDiff ℝ ∞ (fun y => ker k (x-y)) :=
  (kerS n k).comp (contDiff_const.sub contDiff_id)

lemma flippedC (x : E n) (k : ℕ) : HasCompactSupport (fun y => ker k (x-y)) :=
  (kerC n k).comp_homeomorph (Homeomorph.subLeft x)

lemma flippedSupport (x : E n) (k : ℕ) :
    tsupport (fun y => ker k (x-y)) ⊆ closedBall x (stepR k) := by
  apply closure_minimal _ isClosed_closedBall
  intro y hy
  have h : x - y ∈ tsupport (@ker n k) := subset_tsupport _ hy
  rw [ker, ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right] at h
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact h

lemma Dmoll (hu : H10 Ω u g) (k : ℕ) (i : Fin n) : D i (moll k u) = moll k (g i) := by
  funext x
  have ht := hu.2.2.2.1 _ (flippedS x k) (flippedC x k) i
  rw [flipD _ (kerS n k)] at ht
  simp only [mul_neg, integral_neg, neg_inj] at ht
  rw [moll, Dcv i (kerS _ _) (kerC _ _) (hu.1.locallyIntegrable (by norm_num)),
    moll, cv_eval, cv_eval]
  simpa only [mul_comm] using ht

lemma mollSuper (hu : MemLp u 2 volume) (hs : IsSuper Ω u)
    (k : ℕ) (x : E n) (hx : closedBall x (stepR k) ⊆ Ω) :
    lap (moll k u) x ≤ 0 := by
  rw [moll, lapcv (kerS _ _) (kerC _ _) (hu.locallyIntegrable (by norm_num))]
  exact hs _ ⟨flippedS x k, flippedC x k, (flippedSupport x k).trans hx⟩ (fun y => kerN _ _)

lemma mollAE (hu : LocallyIntegrable u volume) :
    ∀ᵐ x, Tendsto (fun k => moll k u x) atTop (𝓝 (u x)) := by
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump n) (K := 2) stepR_lim
    (Eventually.of_forall fun k => by change stepR k ≤ 2 * (stepR k / 2); linarith) hu

end

/-! ## Control of squared mollification error -/

section
open ContinuousLinearMap
variable {u : E n → ℝ}

lemma moll_integral (k : ℕ) (hu : Integrable u) :
    (∫ x, moll k u x) = ∫ x, u x := by
  unfold moll cv
  rw [integral_convolution _ (kerInt _ _) hu, kerI]
  simp

lemma moll_integrable (k : ℕ) (hu : Integrable u) :
    Integrable (moll k u) :=
  ((kerInt n k).convolution_integrand (lsmul ℝ ℝ) hu).integral_prod_left

lemma moll_square (hu : MemLp u 2 volume) (k : ℕ) (x : E n) :
    moll k u x ^ 2 ≤ moll k (fun y => u y ^ 2) x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let w := fun y => ker k (x-y)
  have hi : Integrable w := (kerInt n k).comp_sub_left x
  have hj : Integrable (fun y => w y * u y) :=
    ((kerC n k).convolutionExists_left L (kerS n k).continuous
      (hu.locallyIntegrable (by norm_num)) x).integrable_swap
  have hk : Integrable (fun y => w y * u y ^ 2) :=
    ((kerC n k).convolutionExists_left L (kerS n k).continuous
      (hu.integrable_sq.locallyIntegrable) x).integrable_swap
  have ht : (∫ y, w y) = 1 := (integral_sub_left_eq_self (@ker n k) volume x).trans (kerI n k)
  let c := ∫ y, w y * u y
  have hb : (∫ y, 2 * c * (w y * u y) - c^2 * w y) ≤ ∫ y, w y * u y ^ 2 := by
    refine integral_mono ((hj.const_mul _).sub (hi.const_mul _)) hk ?_
    intro y
    change 2 * c * (w y * u y) - c^2 * w y ≤ w y * u y^2
    linarith only [mul_nonneg (show 0 ≤ w y from kerN k _) (sq_nonneg (u y - c))]
  rw [integral_sub (hj.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul, ht] at hb
  rw [moll, cv_eval, moll, cv_eval]
  change c^2 ≤ ∫ y, w y * u y^2
  change 2*c*c-c^2*1 ≤ _ at hb
  linarith only [hb]

lemma sq_sub_bd (a b : ℝ) : (a-b)^2 ≤ 2*a^2 + 2*b^2 := by
  nlinarith only [sq_nonneg (a+b)]

lemma moll_bound (hu : MemLp u 2 volume) (k : ℕ) (x : E n) :
    (moll k u x - u x)^2 ≤ 2 * moll k (fun y => u y ^ 2) x + 2 * u x ^ 2 :=
  (sq_sub_bd _ _).trans (by linarith only [moll_square hu k x])

lemma intMollError (hu : MemLp u 2 volume) (k : ℕ) :
    Integrable (fun x => (moll k u x - u x)^2) := by
  apply (( (moll_integrable k hu.integrable_sq).const_mul (2:ℝ)).add
    (hu.integrable_sq.const_mul (2:ℝ))).mono'
  · exact (((mollS k hu).continuous.aestronglyMeasurable.sub hu.1).pow 2)
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact moll_bound hu k x

end

/-! ## Strong convergence of mollifications -/

section
variable {u : E n → ℝ}

lemma variable_bound {F B : ℕ → E n → ℝ} {b : E n → ℝ}
    (hi : ∀ k, Integrable (F k)) (hp : ∀ k x, 0 ≤ F k x)
    (hj : ∀ k, Integrable (B k)) (hs : ∀ k x, F k x ≤ B k x)
    (hb : Integrable b) (hn : ∀ x, 0 ≤ b x)
    (ht : ∀ᵐ x, Tendsto (fun k => F k x) atTop (𝓝 0))
    (hl : ∀ᵐ x, Tendsto (fun k => B k x) atTop (𝓝 (b x)))
    (he : ∀ k, (∫ x, B k x) = ∫ x, b x) :
    Tendsto (fun k => ∫ x, F k x) atTop (𝓝 0) := by
  let P := fun k x => min (B k x - F k x) (b x)
  have hP : ∀ k, Integrable (P k) := fun k => ((hj k).sub (hi k)).inf hb
  have hlim : Tendsto (fun k => ∫ x, P k x) atTop (𝓝 (∫ x, b x)) := by
    refine tendsto_integral_of_dominated_convergence b (fun k => (hP k).1) hb ?_ ?_
    · refine fun k => Eventually.of_forall fun x => ?_
      have hp' : 0 ≤ P k x := le_min (sub_nonneg.mpr (hs k x)) (hn x)
      rw [Real.norm_eq_abs,abs_of_nonneg hp']
      exact min_le_right _ _
    · filter_upwards [ht,hl] with x hx hy
      simpa only [P, sub_zero, min_self] using
        ((hy.sub hx).min (tendsto_const_nhds (x := b x)))
  refine squeeze_zero (g := fun k => (∫ x, b x) - ∫ x, P k x)
    (fun k => integral_nonneg (hp k)) (fun k => ?_) ?_
  · rw [← he k, ← integral_sub (hj k) (hP k)]
    refine integral_mono (hi k) ((hj k).sub (hP k)) (fun x => ?_)
    exact le_sub_comm.mpr (min_le_left _ _)
  · simpa using (tendsto_const_nhds (x := ∫ x, b x)).sub hlim

lemma mollL2 (hu : MemLp u 2 volume) :
    Tendsto (fun k => ∫ x, (moll k u x - u x)^2) atTop (𝓝 0) := by
  have hi := hu.integrable_sq
  refine variable_bound (intMollError hu) (fun _ _ => sq_nonneg _)
    (B := fun k x => 2 * moll k (fun y => u y^2) x + 2 * u x ^ 2)
    (b := fun x => 2 * u x ^ 2 + 2 * u x ^ 2)
    (fun k => ((moll_integrable k hi).const_mul _).add (hi.const_mul _)) (moll_bound hu)
    ((hi.const_mul _).add (hi.const_mul _)) (fun _ => by positivity) ?_ ?_ ?_
  · filter_upwards [mollAE (hu.locallyIntegrable (by norm_num))] with x hx
    simpa using (hx.sub (tendsto_const_nhds (x := u x))).pow 2
  · filter_upwards [mollAE hi.locallyIntegrable] with x hx
    exact (hx.const_mul _).add tendsto_const_nhds
  · intro k
    rw [integral_add ((moll_integrable k hi).const_mul _) (hi.const_mul _),
      integral_add (hi.const_mul _) (hi.const_mul _),
      integral_const_mul, moll_integral k hi, integral_const_mul]

lemma mollL2_on (Ω : Set (E n)) (hu : MemLp u 2 volume) :
    Tendsto (fun k => ∫ x in Ω, (moll k u x - u x)^2) atTop (𝓝 0) :=
  squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun k => setIntegral_le_integral (intMollError hu k)
      (Eventually.of_forall fun _ => sq_nonneg _)) (mollL2 hu)

end

/-! ## The boundary collar and the choice of radii -/

section
variable {Ω : Set (E n)} {r u : E n → ℝ}

lemma D_congr {f g : E n → ℝ} {x : E n} (i : Fin n) (h : f =ᶠ[𝓝 x] g) :
    D i f =ᶠ[𝓝 x] D i g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  simp only [D,hy]

lemma compactBarrier (ho : Domain Ω) : ∃ r, Barrier Ω r ∧ HasCompactSupport r := by
  obtain ⟨a, ha⟩ := barrier_exists ho
  obtain ⟨R,hR⟩ := ho.2.2.1.isCompact_closure.isBounded.subset_ball (0 : E n)
  let c : ContDiffBump (0 : E n) := ⟨max R 1, max R 1 + 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), lt_add_one _⟩
  let f : E n → ℝ := fun x => c x * a x
  have he : ∀ x ∈ closure Ω, f =ᶠ[𝓝 x] a := by
    intro x hx
    filter_upwards [isOpen_ball.mem_nhds (hR hx)] with y hy
    have h : y ∈ closedBall (0:E n) c.rIn :=
      mem_closedBall.mpr ((mem_ball.mp hy).le.trans (le_max_left _ _))
    exact show c y * a y = a y by rw [c.one_of_mem_closedBall h,one_mul]
  refine ⟨f, ⟨c.contDiff.mul ha.1, ?_, ?_, ?_⟩,
    show HasCompactSupport ((c : E n → ℝ) * a) from c.hasCompactSupport.mul_right⟩
  · intro x hx
    rw [(he x (subset_closure hx)).eq_of_nhds]
    exact ha.2.1 x hx
  · intro x hx
    exact (he x (frontier_subset_closure hx)).eq_of_nhds.trans (ha.2.2.1 x hx)
  · intro x hx
    refine le_trans (le_of_eq ?_) (ha.2.2.2 x hx)
    exact Finset.sum_congr rfl fun i _ =>
      (D_congr i (D_congr i (he x (subset_closure hx)))).eq_of_nhds

lemma safe_band (ho : Domain Ω) (hr : Barrier Ω r) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ k in atTop, ∀ x ∈ Ω, d ≤ r x → closedBall x (stepR k) ⊆ Ω := by
  let K := closure Ω ∩ {x | d ≤ r x}
  have hk : IsCompact K := ho.2.2.1.isCompact_closure.inter_right
    (isClosed_le continuous_const hr.1.continuous)
  have hsub : K ⊆ Ω := by
    rintro x ⟨hx,h⟩
    by_contra hx'
    have he := hr.2.2.1 x (by rw [ho.1.frontier_eq]; exact ⟨hx,hx'⟩)
    exact (not_lt.mpr h) (he.trans_lt hd)
  obtain ⟨δ,hδ,hδ'⟩ := hk.exists_cthickening_subset_open ho.1 hsub
  filter_upwards [stepR_lim.eventually_le_const hδ] with k hk
  intro x hx hh
  exact (closedBall_subset_closedBall hk).trans
    ((closedBall_subset_cthickening (E := K) (x := x) ⟨subset_closure hx,hh⟩ δ).trans hδ')

lemma scaleBarrier (hr : Barrier Ω r) {m : ℝ} (hm : 0 < m) :
    Barrier Ω (fun x => m * r x) := by
  refine ⟨contDiff_const.mul hr.1, fun x hx => mul_pos hm (hr.2.1 x hx), ?_, ?_⟩
  · intro x hx
    simp [hr.2.2.1 x hx]
  · intro x hx
    rw [lap_scale m hr.1]
    exact mul_nonpos_of_nonneg_of_nonpos hm.le (hr.2.2.2 x hx)

lemma clip_zero {a b d : ℝ} (hd : 0 < d) (ha : a = 0) (hb : 0 ≤ b) :
    a - cap d (a-b) = 0 := by
  rw [ha,cap_zero hd (by linarith),sub_zero]

lemma good_clip (hr : Barrier Ω r) (kr : HasCompactSupport r)
    (hu : MemLp u 2 volume) (hp : ∀ᵐ x, 0 ≤ u x) (hs : IsSuper Ω u)
    {d : ℝ} (hd : 0 < d) {k : ℕ}
    (hk : ∀ x ∈ Ω, d ≤ r x → closedBall x (stepR k) ⊆ Ω) :
    Good Ω (clip d r (moll k u)) := by
  refine ⟨smoothClip d hr.1 (mollS k hu), ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact kr
    intro x hx
    by_contra he
    exact hx (clip_zero hd (image_eq_zero_of_notMem_tsupport he) (mollN hp k x))
  · exact fun x hx => clip_zero hd (hr.2.2.1 x hx) (mollN hp k x)
  · intro x hx
    exact (le_min (hr.2.1 x hx).le (mollN hp k x)).trans (value_bounds hd).1
  · intro x hx
    refine lapClip hd hr.1 (mollS k hu) (.inl (hr.2.2.2 x hx)) ?_
    by_cases h : d ≤ r x
    · exact Or.inr (mollSuper hu hs k x (hk x hx h))
    · exact Or.inl (by linarith [mollN hp k x])

lemma chooseRadii (ho : Domain Ω) (hr : Barrier Ω r) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ j, ∀ x ∈ Ω, stepR j ≤ r x → closedBall x (stepR (k j)) ⊆ Ω := by
  have hex (j : ℕ) : ∃ k : ℕ, j ≤ k ∧
      ∀ x ∈ Ω, stepR j ≤ r x → closedBall x (stepR k) ⊆ Ω :=
    ((eventually_ge_atTop j).and (safe_band ho hr (stepR_pos j))).exists
  choose k h h' using hex
  exact ⟨k, tendsto_atTop_mono h tendsto_id, h'⟩

end

/-! ## Removing the barrier in the energy norm -/

section
/-- The strip on which the barrier can affect the limiting gradient. -/
def strip (a u F : E n → ℝ) : E n → ℝ := {x | a x ≤ u x}.indicator F

def wall (r : E n → ℝ) (m : ℕ) : E n → ℝ := fun x => (m:ℝ) * r x

variable {Ω : Set (E n)} {u r a F : E n → ℝ} {g : Fin n → E n → ℝ}

lemma wallBig (hr : Barrier Ω r) (x : E n) (hx : x ∈ Ω) (s : ℝ) :
    ∀ᶠ m : ℕ in atTop, s < wall r m x :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const (hr.2.1 x hx)).eventually (eventually_gt_atTop s)

lemma strip_nonneg (a u : E n → ℝ) (hp : ∀ x, 0 ≤ F x) (x : E n) :
    0 ≤ strip a u F x := by
  unfold strip
  exact Set.indicator_nonneg (fun y _ => hp y) x

lemma strip_le (a u : E n → ℝ) (hp : ∀ x, 0 ≤ F x) (x : E n) :
    strip a u F x ≤ F x := Set.indicator_le_self' (fun y _ => hp y) x

lemma strip_meas (ha : Continuous a) (hu : MemLp u 2 volume) (hi : Integrable F) :
    AEStronglyMeasurable (strip a u F) volume :=
  hi.1.indicator₀ (nullMeasurableSet_le ha.aemeasurable hu.aemeasurable)

lemma wallS (hr : Barrier Ω r) (m : ℕ) : ContDiff ℝ ∞ (wall r m) := contDiff_const.mul hr.1

lemma wallC (kr : HasCompactSupport r) (m : ℕ) : HasCompactSupport (wall r m) :=
  show HasCompactSupport ((fun _ => (m:ℝ)) * r) from kr.mul_left

lemma tailValue (ho : Domain Ω) (hr : Barrier Ω r) (hu : MemLp u 2 volume)
    (hp : ∀ᵐ x, 0 ≤ u x) :
    Tendsto (fun m => ∫ x in Ω, (min (wall r m x) (u x) - u x)^2) atTop (𝓝 0) := by
  have hmeas (m : ℕ) : AEStronglyMeasurable
      (fun x => (min (wall r m x) (u x) - u x)^2) (volume.restrict Ω) :=
    (((((wallS hr m).continuous.aestronglyMeasurable.inf hu.1).sub hu.1).pow 2).restrict)
  rw [← integral_zero (μ := volume.restrict Ω) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun x => u x^2) hmeas
    hu.integrable_sq.integrableOn ?_ ?_
  · intro m
    filter_upwards [ae_restrict_mem ho.1.measurableSet,ae_restrict_of_ae hp] with x hx hux
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have ht : 0 ≤ wall r m x := mul_nonneg (Nat.cast_nonneg _) (hr.2.1 x hx).le
    nlinarith only [le_min ht hux, min_le_right (wall r m x) (u x), hux]
  · filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [wallBig hr x hx (u x)] with m hm
    simp [min_eq_right hm.le]

lemma tailGrad (ho : Domain Ω) (hr : Barrier Ω r) (kr : HasCompactSupport r)
    (hu : H10 Ω u g) (i : Fin n) :
    Tendsto (fun m => ∫ x in Ω, strip (wall r m) u
      (fun y => (D i (wall r m) y - g i y)^2) x) atTop (𝓝 0) := by
  let W := fun x => 2 * (u x / r x * D i r x)^2 + 2 * (g i x)^2
  have hi : Integrable W :=
    ((weight_integrable hr hu i).const_mul _).add ((hu.2.1 i).integrable_sq.const_mul _)
  have hmeas (m : ℕ) := strip_meas (wallS hr m).continuous hu.1
    ((((smoothD i (wallS hr m)).continuous.memLp_of_hasCompactSupport
      (compD i (wallC kr m))).sub (hu.2.1 i)).integrable_sq)
  rw [← integral_zero (μ := volume.restrict Ω) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence W (fun m => (hmeas m).restrict)
    hi.integrableOn ?_ ?_
  · intro m
    filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (strip_nonneg _ _ (fun _ => sq_nonneg _) x)]
    by_cases h : wall r m x ≤ u x
    · rw [strip, indicator_of_mem (show x ∈ {y | wall r m y ≤ u y} from h)]
      have hm : (m:ℝ) ≤ u x / r x := (le_div_iff₀ (hr.2.1 x hx)).mpr h
      have hb := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
      refine (sq_sub_bd _ _).trans ?_
      unfold wall W
      rw [D_scale i (m : ℝ) hr.1]
      simp only [mul_pow]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (by norm_num)) le_rfl
    · simp [strip,h,W]
      positivity
  · filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [wallBig hr x hx (u x)] with m hm
    simp [strip,not_le.mpr hm]

end

/-! ## Function values for a fixed barrier -/

section
def approxS (a u : E n → ℝ) (k : ℕ → ℕ) (j : ℕ) :=
  clip (stepR j) a (moll (k j) u)

variable {Ω : Set (E n)} {u a : E n → ℝ} {g : Fin n → E n → ℝ} {k : ℕ → ℕ}

lemma valApprox (ho : Domain Ω) (ha : Barrier Ω a) (ka : HasCompactSupport a)
    (hu : MemLp u 2 volume) (hp : ∀ᵐ x, 0 ≤ u x) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => ∫ x in Ω, (approxS a u k j x - u x)^2) atTop
      (𝓝 (∫ x in Ω, (min (a x) (u x) - u x)^2)) := by
  have hi : Integrable (fun x => 2*(a x)^2 + 2*(u x)^2) := ((intSq ha.1 ka).const_mul (2:ℝ)).add (hu.integrable_sq.const_mul (2:ℝ))
  have hm (j : ℕ) : AEStronglyMeasurable
      (fun x => (approxS a u k j x - u x)^2) (volume.restrict Ω) :=
    (((smoothClip (stepR j) ha.1 (mollS (k j) hu)).continuous.aestronglyMeasurable.sub hu.1).pow 2).restrict
  refine tendsto_integral_of_dominated_convergence (fun x => 2*(a x)^2 + 2*(u x)^2)
    hm hi.integrableOn ?_ ?_
  · intro j
    filter_upwards [ae_restrict_mem ho.1.measurableSet] with x hx
    have h₁ : 0 ≤ approxS a u k j x :=
      (le_min (ha.2.1 x hx).le (mollN hp (k j) x)).trans (value_bounds (stepR_pos j)).1
    have h₂ : approxS a u k j x ≤ a x :=
      sub_le_self _ (cap_bounds (stepR_pos j)).1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_sub_bd _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) (by norm_num)) le_rfl)
  · filter_upwards [ae_restrict_of_ae (s := Ω) (mollAE (hu.locallyIntegrable (by norm_num)))]
      with x hx
    have hl : Tendsto (fun j => min (a x) (moll (k j) u x)) atTop (𝓝 (min (a x) (u x))) :=
      tendsto_const_nhds.min (hx.comp hk)
    have ht : Tendsto (fun j => approxS a u k j x) atTop (𝓝 (min (a x) (u x))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl
        (h := fun j => min (a x) (moll (k j) u x) + 2 * stepR j) ?_
        (fun j => (value_bounds (stepR_pos j)).1) (fun j => (value_bounds (stepR_pos j)).2)
      simpa using hl.add (stepR_lim.const_mul 2)
    exact (ht.sub tendsto_const_nhds).pow 2

end

/-! ## Gradient estimates including the contact set -/

section
/-- Majorize the barrier part of the squared error, keeping the entire
    contact set. No a.e. assertion about its level sets is needed. -/
def major (a u g : E n → ℝ) (i : Fin n) (k : ℕ → ℕ) (j : ℕ) (x : E n) :=
  max (((1 - theta (stepR j) (a x - moll (k j) u x)) * (D i a x - g x))^2)
    (strip a u (fun y => (D i a y - g y)^2) x)

lemma mul_sq_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (z : ℝ) :
    (t * z)^2 ≤ z^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by simpa using pow_le_pow_left₀ ht ht' 2)

variable {Ω : Set (E n)} {u a g : E n → ℝ} {k : ℕ → ℕ}

lemma major_bounds (a u g : E n → ℝ) (i : Fin n) (k : ℕ → ℕ) (j : ℕ) (x : E n) :
    0 ≤ major a u g i k j x ∧ major a u g i k j x ≤ (D i a x - g x)^2 := by
  refine ⟨le_max_of_le_left (sq_nonneg _), max_le ?_
    (strip_le _ _ (fun _ => sq_nonneg _) x)⟩
  exact mul_sq_bound (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _)) _

lemma auxDiffInt (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hg : MemLp g 2 volume) (i : Fin n) : Integrable (fun y => (D i a y - g y)^2) :=
  (((smoothD i ha).continuous.memLp_of_hasCompactSupport (compD i ka)).sub hg).integrable_sq

lemma major_int (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (i : Fin n) (k : ℕ → ℕ) (j : ℕ) :
    Integrable (major a u g i k j) := by
  have hi := auxDiffInt ha ka hg i
  have hθ : Continuous (fun x => 1 - theta (stepR j) (a x - moll (k j) u x)) :=
    continuous_const.sub ((smooth_theta _).continuous.comp
      (ha.continuous.sub (mollS _ hu).continuous))
  refine hi.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((hθ.aestronglyMeasurable.mul
      ((smoothD i ha).continuous.aestronglyMeasurable.sub hg.1)).pow 2).sup
      (strip_meas ha.continuous hu hi)
  · rw [Real.norm_eq_abs, abs_of_nonneg (major_bounds _ _ _ _ _ _ _).1]
    exact (major_bounds _ _ _ _ _ _ _).2

lemma major_lim (Ω : Set (E n)) (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (i : Fin n) (hk : Tendsto k atTop atTop) :
    Tendsto (fun j => ∫ x in Ω, major a u g i k j x) atTop
      (𝓝 (∫ x in Ω, strip a u (fun y => (D i a y - g y)^2) x)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => (D i a y - g y)^2)
    (fun j => (major_int ha ka hu hg i k j).1.restrict)
    (auxDiffInt ha ka hg i).integrableOn ?_ ?_
  · intro j
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (major_bounds _ _ _ _ _ _ _).1]
    exact (major_bounds _ _ _ _ _ _ _).2
  · filter_upwards [ae_restrict_of_ae (s := Ω) (mollAE (hu.locallyIntegrable (by norm_num)))]
      with x hx
    refine tendsto_const_nhds.congr' ?_
    by_cases h : a x ≤ u x
    · filter_upwards with j
      refine le_antisymm (le_max_right _ _) ?_
      rw [strip, indicator_of_mem (show x ∈ {y | a y ≤ u y} from h)]
      exact (major_bounds _ _ _ _ _ _ _).2
    · have ht : Tendsto (fun j => a x - moll (k j) u x - 2 * stepR j) atTop
          (𝓝 (a x - u x - 2 * 0)) :=
        (tendsto_const_nhds.sub (hx.comp hk)).sub (stepR_lim.const_mul 2)
      filter_upwards [ht.eventually_const_lt (by simpa using sub_pos.mpr (not_le.mp h) :
        0 < a x - u x - 2 * 0)] with j hj
      have ht' := theta_one (stepR_pos j) (sub_pos.mp hj).le
      simp [major,strip,ht',h]

end

/-! ## Controlling both terms of the gradient -/

section
variable {Ω : Set (E n)} {u a : E n → ℝ} {g : Fin n → E n → ℝ} {k : ℕ → ℕ}

lemma split_sq (A B G t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1-t)*A + t*B - G)^2 ≤ 2*((1-t)*(A-G))^2 + 2*(B-G)^2 := by
  rw [show (1-t)*A + t*B - G = (1-t)*(A-G) + t*(B-G) by ring]
  exact (sq_add_bd _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_sq_bound ht ht' _) (by norm_num)))

lemma grad_compare (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hu : H10 Ω u g) (i : Fin n) (k : ℕ → ℕ) (j : ℕ) (hv : Good Ω (approxS a u k j)) :
    (∫ x in Ω, (D i (approxS a u k j) x - g i x)^2) ≤
      2 * (∫ x in Ω, major a u (g i) i k j x) +
      2 * (∫ x in Ω, (moll (k j) (g i) x - g i x)^2) := by
  have hi := (major_int ha ka hu.1 (hu.2.1 i) i k j).const_mul (2:ℝ)
  have hi' := (intMollError (hu.2.1 i) (k j)).const_mul (2:ℝ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi.integrableOn hi'.integrableOn]
  refine integral_mono (auxDiffInt hv.1 hv.2.1 (hu.2.1 i) i).integrableOn
    (hi.integrableOn.add hi'.integrableOn) (fun x => ?_)
  change (D i (clip _ _ _) x - g i x)^2 ≤ _
  rw [Dclip i ha (mollS _ hu.1), Dmoll hu]
  exact (split_sq _ _ _ _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) le_rfl)

lemma grad_small (ha : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (hu : H10 Ω u g) (i : Fin n) (hk : Tendsto k atTop atTop)
    (hv : ∀ j, Good Ω (approxS a u k j)) {ε : ℝ}
    (he : 2 * (∫ x in Ω, strip a u (fun y => (D i a y - g i y)^2) x) < ε) :
    ∀ᶠ j in atTop, (∫ x in Ω, (D i (approxS a u k j) x - g i x)^2) < ε := by
  have hl := ((major_lim Ω ha ka hu.1 (hu.2.1 i) i hk).const_mul 2).add
    (((mollL2_on Ω (hu.2.1 i)).comp hk).const_mul 2)
  filter_upwards [hl.eventually_lt_const (by simpa using he)] with j hj
  exact lt_of_le_of_lt (grad_compare ha ka hu i k j (hv j)) hj

end

/-! ## Diagonal choice of approximants -/

section
/-- First choose the height of the barrier by the Hardy estimate, then
    shrink the width of the smooth minimum and its convolution radius. -/
lemma one_approx {Ω : Set (E n)} {u : E n → ℝ} {g : Fin n → E n → ℝ}
    (ho : Domain Ω) (hu : H10 Ω u g) (hp : ∀ᵐ x, 0 ≤ u x) (hs : IsSuper Ω u)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v, Good Ω v ∧ (∫ x in Ω, (v x - u x)^2) < ε ∧
      ∀ i, (∫ x in Ω, (D i v x - g i x)^2) < ε := by
  obtain ⟨r,hr,kr⟩ := compactBarrier ho
  have hm₁ := (tailValue ho hr hu.1 hp).eventually_lt_const he
  have hm₂ : ∀ᶠ m in atTop, ∀ i, 2 * (∫ x in Ω, strip (wall r m) u
      (fun y => (D i (wall r m) y - g i y)^2) x) < ε := by
    refine eventually_all.mpr fun i => ?_
    exact ((tailGrad ho hr kr hu i).const_mul 2).eventually_lt_const (by simpa using he)
  obtain ⟨m, hm, hm₁', hm₂'⟩ := ((eventually_gt_atTop 0).and (hm₁.and hm₂)).exists
  have ha : Barrier Ω (wall r m) := scaleBarrier hr (by exact_mod_cast hm : 0 < (m:ℝ))
  have ka := wallC kr m
  obtain ⟨k, hk, hfit⟩ := chooseRadii ho ha
  have hv (j : ℕ) : Good Ω (approxS (wall r m) u k j) :=
    good_clip ha ka hu.1 hp hs (stepR_pos j) (hfit j)
  have hj₁ := (valApprox ho ha ka hu.1 hp hk).eventually_lt_const hm₁'
  have hj₂ : ∀ᶠ j in atTop, ∀ i, (∫ x in Ω,
      (D i (approxS (wall r m) u k j) x - g i x)^2) < ε :=
    eventually_all.mpr fun i => grad_small ha.1 ka hu i hk hv (hm₂' i)
  obtain ⟨j,hj⟩ := (hj₁.and hj₂).exists
  exact ⟨_,hv j,hj⟩

end

end
end Approx176760

open MeasureTheory Filter Set
open scoped Topology
open OMA.S_mo_176760 Approx176760

theorem OMA.solution : type_of% @OMA.S_mo_176760.main := by
  intro n _ Ω ho u g hu hp hs
  choose v hv using fun j => one_approx ho hu hp hs (stepR_pos j)
  refine ⟨v,fun j => (hv j).1,?_,fun i => ?_⟩
  · exact squeeze_zero (fun j => integral_nonneg fun x => sq_nonneg _)
      (fun j => (hv j).2.1.le) stepR_lim
  · exact squeeze_zero (fun j => integral_nonneg fun x => sq_nonneg _)
      (fun j => ((hv j).2.2 i).le) stepR_lim
