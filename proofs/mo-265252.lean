import OMAStatements.S_mo_265252
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative answer to MathOverflow 265252

Problem: https://lefttosolve.com/p/mo-265252
Source: https://mathoverflow.net/questions/265252
Credit: @tangodelta217
Agent: Codex
Model: gpt-6

Consider w ↦ (w + 1)² on the projective line, with the Fubini–Study
metric and center ∞. For each n ≥ 0 the two points in the fiber of
(2n + 1)² are 2n and -2(n + 1). The ball is stable under negation,
omits 0 at small radii, and contains both tails of the real axis.
At the first even step entering the ball the corresponding fiber meets
it in exactly one point. Farther out both points belong to it. This
changes the zeroth Betti number at a fixed radius, for every 0 < ε ≤ 1.

The earlier public plan by @amp2600 (desk note 1355502) considers sign
choices on the projective plane. Here the example is one-dimensional.
-/

noncomputable section

namespace MO265252

open Filter Set Function
open scoped OnePoint Topology
open OMA.S_mo_265252

/- The two affine charts of the Riemann sphere. -/

abbrev P := OnePoint ℂ

def swapPole (x : P) : P :=
  x.elim (↑(0 : ℂ)) (fun z => if z = 0 then ∞ else ↑(z⁻¹))

@[simp] lemma swap_inf : swapPole ∞ = ↑(0 : ℂ) := rfl
@[simp] lemma swap_zero : swapPole ↑(0 : ℂ) = ∞ := by simp [swapPole]
lemma swap_ne {z : ℂ} (hz : z ≠ 0) : swapPole ↑z = ↑(z⁻¹) := by simp [swapPole, hz]

lemma swap_invol : Involutive swapPole := by
  intro x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    rw [swap_ne hz, swap_ne (inv_ne_zero hz), inv_inv]

lemma swap_cont : Continuous swapPole := by
  have hc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  rw [OnePoint.continuous_iff]
  constructor
  · rw [swap_inf]
    have h : Tendsto (fun z : ℂ => (↑(z⁻¹) : P)) (coclosedCompact ℂ) (𝓝 ↑(0 : ℂ)) := by
      rw [hc]
      exact (OnePoint.continuous_coe.tendsto _).comp tendsto_inv₀_cobounded
    apply h.congr'
    have hne : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    exact hne.mono fun z hz => (swap_ne hz).symm
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds, swap_zero]
      have h : Tendsto (fun w : ℂ => (↑(w⁻¹) : P)) (𝓝[≠] (0 : ℂ)) (𝓝 ∞) :=
        OnePoint.tendsto_coe_infty.comp (hc.symm ▸ tendsto_inv₀_nhdsNE_zero)
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (swap_ne hw).symm
    · change Tendsto _ _ (𝓝 (swapPole ↑z))
      rw [swap_ne hz]
      apply ((OnePoint.continuous_coe.tendsto _).comp (continuousAt_inv₀ hz)).congr'
      exact (eventually_ne_nhds hz).mono fun w hw => (swap_ne hw).symm

def inversion : P ≃ₜ P where
  toFun := swapPole
  invFun := swapPole
  left_inv := swap_invol
  right_inv := swap_invol
  continuous_toFun := swap_cont
  continuous_invFun := swap_cont

def chart : Bool → OpenPartialHomeomorph ℂ P
  | false => OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph _
  | true => (inversion.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).toOpenPartialHomeomorph _

@[simp] lemma chart_fin (z : ℂ) : chart false z = ↑z := rfl
@[simp] lemma chart_recip (z : ℂ) : chart true z = swapPole ↑z := rfl

lemma chart_src (i : Bool) (z : ℂ) : z ∈ (chart i).source := by
  cases i <;> exact mem_univ _

@[simp] lemma chart_left (i : Bool) (z : ℂ) : (chart i).symm (chart i z) = z :=
  (chart i).left_inv (chart_src i z)

lemma chart_cover (x : P) : ∃ i, x ∈ (chart i).target := by
  induction x using OnePoint.rec with
  | infty => exact ⟨true, by simpa using (chart true).map_source (chart_src true 0)⟩
  | coe z => exact ⟨false, (chart false).map_source (chart_src false z)⟩

lemma chart_cross (i j : Bool) (h : i ≠ j) (z : ℂ) :
    chart i z = chart j z⁻¹ ↔ z ≠ 0 := by
  cases i <;> cases j <;> try contradiction
  · by_cases hz : z = 0
    · simp [hz]
    simp [swap_ne (inv_ne_zero hz), hz]
  · by_cases hz : z = 0
    · simp [hz]
    simp [swap_ne hz, hz]

lemma chart_change (i j : Bool) {z : ℂ} (h : i ≠ j) (hz : chart i z ∈ (chart j).target) :
    z ≠ 0 ∧ (fun w => (chart j).symm (chart i w)) =ᶠ[𝓝 z] fun w => w⁻¹ := by
  have hn : z ≠ 0 := by
    rintro rfl
    have e := (chart j).right_inv hz
    cases i <;> cases j <;> try contradiction
    · apply_fun swapPole at e
      simp only [chart_recip, swap_invol _, chart_fin, swap_zero] at e
      exact OnePoint.coe_ne_infty _ e
    · simp at e
  refine ⟨hn, ?_⟩
  filter_upwards [eventually_ne_nhds hn] with w hw
  rw [(chart_cross i j h w).mpr hw, chart_left]

/-- Normalized homogeneous coordinates [z : 1] and [1 : z]. -/
def coords (i : Bool) (z : ℂ) (k : Bool) : ℂ := if i = k then z else 1

lemma adjacent (z w : ℂ) : chart false z = chart true w ↔ z * w = 1 := by
  by_cases hw : w = 0
  · simp [hw]
  rw [chart_fin, chart_recip, swap_ne hw, OnePoint.coe_eq_coe]
  rw [← one_div, eq_div_iff hw]

lemma embeds (i j : Bool) (z w : ℂ) : chart i z = chart j w ↔
    ∀ k l, coords i z k * coords j w l = coords j w k * coords i z l := by
  constructor
  · intro h k l
    by_cases hij : i = j
    · subst j
      have := congrArg (chart i).symm h
      rw [chart_left, chart_left] at this
      rw [this]
    cases i <;> cases j <;> try contradiction
    · have hzw := (adjacent z w).mp h
      cases k <;> cases l <;> simp [coords, hzw, mul_comm w z]
    · have hwz := (adjacent w z).mp h.symm
      cases k <;> cases l <;> simp [coords, hwz, mul_comm z w]
  · intro h
    specialize h false true
    cases i <;> cases j <;> simp only [coords, if_true, Bool.false_eq_true,
      Bool.true_eq_false, if_false, mul_one, one_mul] at h
    · rw [h]
    · exact (adjacent z w).mpr h
    · exact ((adjacent w z).mpr h.symm).symm
    · rw [h]

lemma invD {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w⁻¹) (-1 / z ^ 2) z :=
  (hasDerivAt_id' z).inv hz

lemma atlas : ProjectiveAtlas chart coords := by
  refine ⟨chart_cover, ?_, ?_, fun i j u v _ _ => embeds i j u v⟩
  · intro i j z _ hz
    by_cases he : i = j
    · subst j
      simp only [chart_left]
      exact differentiableAt_id
    · obtain ⟨hn, h⟩ := chart_change i j he hz
      exact h.differentiableAt_iff.mpr (invD hn).differentiableAt
  · intro i
    refine ⟨!i, fun z _ => ⟨by cases i <;> simp [coords], ?_, ?_⟩⟩
    · intro k
      by_cases h : i = k
      · simp only [coords, if_pos h]
        exact differentiableAt_id
      · simp only [coords, if_neg h]
        exact differentiableAt_const _
    · intro v h
      simpa [coords, fderiv_fun_id] using h i

def regular : Set P := {y | y ≠ ∞ ∧ y ≠ ↑(0 : ℂ)}

lemma reg_nonempty : regular.Nonempty := by
  exact ⟨↑(1 : ℂ), by simp [regular]⟩

lemma reg_zariski : ZariskiOpen chart coords regular := by
  refine ⟨{MvPolynomial.X false * MvPolynomial.X true}, ?_, ?_⟩
  · rintro p hp
    rw [Set.mem_singleton_iff] at hp
    subst p
    exact ⟨1 + 1, (MvPolynomial.isHomogeneous_X ℂ false).mul
      (MvPolynomial.isHomogeneous_X ℂ true)⟩
  · intro i z _
    cases i
    · simp [regular, coords]
    · by_cases h : z = 0
      · simp [h, regular, coords]
      · simp [regular, coords, swap_ne h, h]

/- The degree two covers. Openness of squaring follows from its
quotient description and the continuous involution z ↦ -z. -/

def squareMap : P → P := OnePoint.map (fun z : ℂ => z ^ 2)
def signChange : P → P := OnePoint.map (fun z : ℂ => -z)

lemma square_surj : Surjective squareMap := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe z =>
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
    exact ⟨↑u, congrArg OnePoint.some hu⟩

lemma square_open : IsOpenMap squareMap := by
  have hc : Continuous squareMap := by
    apply OnePoint.continuous_map (continuous_id.pow 2)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_pow_cobounded_cobounded (by decide)
  have hn : Continuous signChange := (Homeomorph.neg ℂ).onePointCongr.continuous
  have hq := hc.isClosedMap.isQuotientMap hc square_surj
  intro V hV
  have h : squareMap ⁻¹' (squareMap '' V) = V ∪ signChange ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hxy : y = x ∨ y = signChange x := by
        induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
          simp [squareMap, signChange, sq_eq_sq_iff_eq_or_eq_neg] at he ⊢
        exact he
      rcases hxy with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · refine ⟨signChange x, hx, ?_⟩
        induction x using OnePoint.rec <;> simp [squareMap, signChange]
  exact hq.isCoinducing.isOpen_preimage.mp (h.symm ▸ hV.union (hV.preimage hn))

def cover (a : ℂ) : P → P := squareMap ∘ (Homeomorph.subRight a).onePointCongr

@[simp] lemma cover_inf (a : ℂ) : cover a ∞ = ∞ := rfl
@[simp] lemma cover_fin (a z : ℂ) : cover a ↑z = ↑((z - a) ^ 2) := rfl

lemma cover_surj (a : ℂ) : Surjective (cover a) :=
  square_surj.comp (Homeomorph.subRight a).onePointCongr.surjective

lemma cover_open (a : ℂ) : IsOpenMap (cover a) :=
  square_open.comp (Homeomorph.subRight a).onePointCongr.isOpenMap

lemma cover_smooth (a : ℂ) : SmoothOver chart chart (cover a) regular := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨true, true, 0, fun z => (z / (1 - a * z)) ^ 2,
      chart_src _ _, by simp, ?_, ?_, by simp [regular]⟩
    · have h : ∀ᶠ z : ℂ in 𝓝 0, 1 - a * z ≠ 0 :=
        (isOpen_ne_fun (by fun_prop : Continuous (fun z : ℂ => 1 - a * z))
          continuous_const).mem_nhds (by simp)
      filter_upwards [h] with z hz
      refine ⟨chart_src _ _, ?_⟩
      by_cases h0 : z = 0
      · simp [h0]
      rw [chart_recip, chart_recip, swap_ne h0, cover_fin,
        swap_ne (pow_ne_zero 2 (div_ne_zero h0 hz)), ← inv_pow, inv_div]
      have e : (1 - a * z) / z = z⁻¹ - a := by field_simp
      rw [e]
    · exact (differentiableAt_id.div (differentiableAt_const _ |>.sub
        (differentiableAt_const _ |>.mul differentiableAt_id)) (by simp)).pow 2
  | coe z =>
    have hd : HasDerivAt (fun w : ℂ => (w - a) ^ 2) (2 * (z - a)) z := by
      simpa using ((hasDerivAt_id' z).sub_const a).fun_pow 2
    refine ⟨false, false, z, fun w => (w - a) ^ 2, chart_src _ _, rfl,
      Eventually.of_forall (fun _ => ⟨chart_src _ _, rfl⟩), hd.differentiableAt, ?_⟩
    intro hz b
    have hn : z - a ≠ 0 := by
      intro h
      exact hz.2 (by simp [h])
    refine ⟨b / (2 * (z - a)), ?_⟩
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)

/- The Fubini–Study metric in the two charts, including closedness of
the Kähler form. Write the real inner product in coordinates. -/

def dotR (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
def weight (z : ℂ) : ℝ := ((1 + Complex.normSq z) ^ 2)⁻¹
def FS (_ : Bool) (z u v : ℂ) : ℝ := weight z * dotR u v

lemma dot_self (v : ℂ) : dotR v v = Complex.normSq v := (Complex.normSq_apply v).symm

lemma dot_mul (a u v : ℂ) : dotR (a * u) (a * v) = Complex.normSq a * dotR u v := by
  simp only [dotR, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

lemma one_add_pos (z : ℂ) : 0 < 1 + Complex.normSq z :=
  add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)

open scoped ContDiff in
lemma weight_smooth (z : ℂ) : ContDiffAt ℝ (⊤ : ENat) weight z := by
  have hr : ContDiffAt ℝ (⊤ : ENat) (fun w : ℂ => w.re) z := Complex.reCLM.contDiff.contDiffAt
  have hi : ContDiffAt ℝ (⊤ : ENat) (fun w : ℂ => w.im) z := Complex.imCLM.contDiff.contDiffAt
  have hn : ContDiffAt ℝ (⊤ : ENat) (fun w => Complex.normSq w) z := by
    simp only [Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  exact ((contDiffAt_const.add hn).pow 2).inv (pow_ne_zero 2 (one_add_pos z).ne')

lemma cyclic (z u v w : ℂ) :
    fderiv ℝ (fun t => weight t * dotR (Complex.I • v) w) z u +
    fderiv ℝ (fun t => weight t * dotR (Complex.I • w) u) z v +
    fderiv ℝ (fun t => weight t * dotR (Complex.I • u) v) z w = 0 := by
  have h : dotR (Complex.I • v) w • u + dotR (Complex.I • w) u • v +
      dotR (Complex.I • u) v • w = (0 : ℂ) := by
    apply Complex.ext <;> simp [dotR, smul_eq_mul, Complex.real_smul] <;> ring
  have hw := (weight_smooth z).differentiableAt (by simp)
  have he := congrArg (fderiv ℝ weight z) h
  simp only [map_add, map_smul, map_zero] at he
  simpa only [fderiv_mul_const hw, smul_apply] using he

lemma weight_change {z : ℂ} (hz : z ≠ 0) :
    weight z⁻¹ * Complex.normSq (-1 / z ^ 2) = weight z := by
  have h := Complex.normSq_pos.mpr hz
  have h' := one_add_pos z
  rw [weight, weight, Complex.normSq_inv, map_div₀, map_pow]
  simp only [Complex.normSq_neg, map_one]
  field_simp
  ring

lemma kahler_FS : Kahler chart FS := by
  constructor
  · intro i z _
    refine ⟨fun u v => (weight_smooth z).mul contDiffAt_const, ?_, ?_, ?_, ?_, ?_,
      fun u v w => cyclic z u v w⟩
    · intro u v
      simp only [FS, dotR]
      ring
    · intro u v w
      simp only [FS, dotR, Complex.add_re, Complex.add_im]
      ring
    · intro a u v
      simp [FS, dotR, Complex.real_smul]
      ring
    · intro v hv
      rw [FS, dot_self]
      exact mul_pos (inv_pos.mpr (pow_pos (one_add_pos z) 2)) (Complex.normSq_pos.mpr hv)
    · intro u v
      simp [FS, smul_eq_mul, dot_mul]
  · intro i j z _ hz
    dsimp only
    intro u v
    by_cases h : i = j
    · subst j
      simp only [chart_left, fderiv_fun_id, ContinuousLinearMap.id_apply]
    obtain ⟨hn, he⟩ := chart_change i j h hz
    have hval : (chart j).symm (chart i z) = z⁻¹ := he.self_of_nhds
    rw [hval, he.fderiv_eq, (invD hn).hasFDerivAt.fderiv]
    simp only [FS, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [mul_comm u, mul_comm v, dot_mul, ← mul_assoc, weight_change hn]

/- The height function separates 0 and ∞. In either chart its
differential has operator norm at most one for FS. -/

def height (x : P) : ℝ := x.elim 0 (fun z => (1 + Complex.normSq z)⁻¹)

@[simp] lemma height_inf : height ∞ = 0 := rfl
@[simp] lemma height_zero : height ↑(0 : ℂ) = 1 := by simp [height]

lemma height_chart (z : ℂ) : height (chart true z) = 1 - (1 + Complex.normSq z)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [chart_recip, swap_ne hz]
  change (1 + Complex.normSq z⁻¹)⁻¹ = _
  rw [Complex.normSq_inv]
  have h := Complex.normSq_pos.mpr hz
  have h' := one_add_pos z
  field_simp
  ring

lemma height_deriv {c : ℝ → ℂ} {v : ℂ} {t : ℝ} (hd : HasDerivAt c v t) :
    HasDerivAt (fun a => (1 + Complex.normSq (c a))⁻¹)
      (-(2 * dotR (c t) v) / (1 + Complex.normSq (c t)) ^ 2) t := by
  have hr : HasDerivAt (fun a => (c a).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hi : HasDerivAt (fun a => (c a).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have h : HasDerivAt (fun a => Complex.normSq (c a)) (2 * dotR (c t) v) t := by
    simp only [Complex.normSq_apply, dotR]
    rw [show 2 * ((c t).re * v.re + (c t).im * v.im) =
      v.re * (c t).re + (c t).re * v.re + (v.im * (c t).im + (c t).im * v.im) by ring]
    exact (hr.mul hr).add (hi.mul hi)
  exact (h.const_add 1).inv (one_add_pos (c t)).ne'

lemma height_bound (i : Bool) (z v : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : FS i z v v ≤ r ^ 2) :
    ‖-(2 * dotR z v) / (1 + Complex.normSq z) ^ 2‖ ≤ r := by
  have hd := one_add_pos z
  have hd2 := pow_pos hd 2
  rw [FS, dot_self, weight, inv_mul_eq_div, div_le_iff₀ hd2] at hs
  have hcs : dotR z v ^ 2 ≤ Complex.normSq z * Complex.normSq v := by
    simp only [dotR, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * v.im - z.im * v.re)]
  have he : 4 * Complex.normSq z ≤ (1 + Complex.normSq z) ^ 2 := by
    nlinarith [sq_nonneg (1 - Complex.normSq z)]
  have hsq : (2 * dotR z v) ^ 2 ≤ (r * (1 + Complex.normSq z) ^ 2) ^ 2 := by
    calc
      _ = 4 * (dotR z v ^ 2) := by ring
      _ ≤ 4 * (Complex.normSq z * Complex.normSq v) := by linarith
      _ = 4 * Complex.normSq z * Complex.normSq v := by ring
      _ ≤ (1 + Complex.normSq z) ^ 2 * Complex.normSq v :=
        mul_le_mul_of_nonneg_right he (Complex.normSq_nonneg v)
      _ ≤ (1 + Complex.normSq z) ^ 2 * (r ^ 2 * (1 + Complex.normSq z) ^ 2) :=
        mul_le_mul_of_nonneg_left hs hd2.le
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hd2, div_le_iff₀ hd2]
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_pos (mul_pos hr hd2))

lemma no_origin {ε : ℝ} (hε : ε ≤ 1) : ↑(0 : ℂ) ∉ metricBall chart FS ∞ ε := by
  rintro ⟨r, γ, hr, hρε, h0, h1, path⟩
  let ψ := fun a => height (γ a)
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt ψ (deriv ψ t) t ∧ ‖deriv ψ t‖ ≤ r := by
    obtain ⟨i, c, v, hc, _, hv, hs⟩ := path t ht
    have H : ∃ d : ℝ, HasDerivAt ψ d t ∧ ‖d‖ ≤ r := by
      have hb := height_bound i (c t) v hr hs
      cases i with
      | false =>
        refine ⟨_, (height_deriv hv).congr_of_eventuallyEq ?_, hb⟩
        filter_upwards [hc] with a ha
        exact congrArg height ha.2.symm
      | true =>
        refine ⟨_, ((height_deriv hv).const_sub 1).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [hc] with a ha
          exact (congrArg height ha.2.symm).trans (height_chart _)
        · rw [norm_neg]
          exact hb
    obtain ⟨d, hd, hdb⟩ := H
    rw [hd.deriv]
    exact ⟨hd, hdb⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := ψ) (f' := deriv ψ)
    (a := 0) (b := 1) (C := r) (fun t ht => (hder t ht).1.hasDerivWithinAt)
    (fun t ht => (hder t ⟨ht.1, ht.2.le⟩).2) 1 (by simp)
  have hr1 : 1 ≤ r := by simpa [ψ, h0, h1] using h
  exact (not_lt.mpr (hε.trans hr1)) hρε

/- The ball about infinity is invariant under negation and contains
both ends of the real line. These facts avoid any formula for distance. -/

lemma sign_chart (i : Bool) (z : ℂ) : chart i (-z) = signChange (chart i z) := by
  cases i
  · rfl
  · by_cases hz : z = 0
    · simp [signChange, hz]
    simp [signChange, swap_ne hz, swap_ne (neg_ne_zero.mpr hz)]

lemma neg_mem {ε : ℝ} {w : ℂ} (hw : ↑w ∈ metricBall chart FS ∞ ε) :
    ↑(-w) ∈ metricBall chart FS ∞ ε := by
  obtain ⟨r, γ, hr, hρε, h0, h1, path⟩ := hw
  refine ⟨r, signChange ∘ γ, hr, hρε, by rw [comp_apply, h0]; rfl,
    by rw [comp_apply, h1]; rfl, ?_⟩
  intro t ht
  obtain ⟨i, c, v, hc, hcd, hv, hs⟩ := path t ht
  refine ⟨i, fun s => -c s, -v, ?_, hcd.neg, hv.neg, ?_⟩
  · filter_upwards [hc] with u hu
    exact ⟨chart_src _ _, (sign_chart i (c u)).trans (congrArg signChange hu.2)⟩
  · simpa only [FS, dot_self, weight, Complex.normSq_neg] using hs

lemma far_mem {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ε⁻¹ < ‖w‖) :
    ↑w ∈ metricBall chart FS ∞ ε := by
  have hp := lt_trans (inv_pos.mpr hε) hw
  have hn := norm_pos_iff.mp hp
  have hr : 0 < ‖w⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hn)
  have he : ‖w⁻¹‖ < ε := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hp hε).mpr hw
  let c := fun t : ℝ => t • w⁻¹
  refine ⟨‖w⁻¹‖, fun t => chart true (c t), hr, he, by simp [c],
    by simp [c, swap_ne (inv_ne_zero hn)], ?_⟩
  intro t _
  have hd : HasDerivAt c w⁻¹ t := by simpa [c] using (hasDerivAt_id' t).smul_const w⁻¹
  refine ⟨true, c, w⁻¹, Eventually.of_forall (fun u => ⟨chart_src _ _, rfl⟩),
    contDiffAt_id.smul contDiffAt_const, hd, ?_⟩
  rw [FS, dot_self, Complex.sq_norm, weight]
  apply mul_le_of_le_one_left (Complex.normSq_nonneg _)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (Complex.normSq_nonneg _)))

/- The two members of a regular fiber. For the map (w + 1)^2 they
lie at 2n and -2(n+1). -/

def plusPt (n : ℕ) : P := ↑(2 * (n : ℂ))
def minusPt (n : ℕ) : P := ↑(-(2 * ((n : ℂ) + 1)))

lemma pos_real (n : ℕ) : 0 < (2 * (n : ℝ) + 1) := by positivity

lemma distinct (n : ℕ) : minusPt n ≠ plusPt n := by
  intro h
  have he := congrArg Complex.re (OnePoint.coe_injective h)
  simp [Complex.mul_re] at he
  linarith [pos_real n]

lemma admissible (n : ℕ) : cover (-1) (minusPt n) ∈ regular := by
  have h : -(2 * ((n : ℂ) + 1)) - (-1) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [Complex.mul_re] at this
    linarith [pos_real n]
  exact ⟨OnePoint.coe_ne_infty _, fun he => pow_ne_zero 2 h (OnePoint.coe_injective he)⟩

lemma fiber (n : ℕ) (w : P) : cover (-1) w = cover (-1) (minusPt n) ↔
    w = minusPt n ∨ w = plusPt n := by
  induction w using OnePoint.rec with
  | infty => simp [minusPt, plusPt]
  | coe z =>
    simp only [minusPt, plusPt, cover_fin, OnePoint.coe_eq_coe,
      sq_eq_sq_iff_eq_or_eq_neg, sub_left_inj]
    have h : z - -1 = -(-(2 * ((n : ℂ) + 1)) - -1) ↔ z = 2 * (n : ℂ) := by
      rw [sub_eq_iff_eq_add]
      ring_nf
    rw [h]

/-- Degree zero on a finite subspace counts its points. -/
lemma betti_zero {S : Set P} (hS : S.Finite) :
    betti ↥S 0 = Cardinal.mk ↥S := by
  let : DiscreteTopology ↥S := isDiscrete_iff_discreteTopology.mp hS.isDiscrete
  have hp : ∀ ⦃x y : ↥S⦄, Path x y → id x = id y := by
    intro x y γ
    exact (isPreconnected_range γ.continuous).subsingleton
      ⟨0, γ.source⟩ ⟨1, γ.target⟩
  have hi : Injective (ZerothHomotopy.mk (X := ↥S)) := by
    intro x y he
    exact congrArg (ZerothHomotopy.lift id hp) he
  exact (Cardinal.mk_congr (Equiv.ofBijective _ ⟨hi, ZerothHomotopy.mk_surjective⟩)).symm

lemma betti_one {V : Set P} {n : ℕ} (hm : minusPt n ∈ V) (hp : plusPt n ∉ V) :
    betti ↥(slice (cover (-1)) V (minusPt n)) 0 = 1 := by
  have he : slice (cover (-1)) V (minusPt n) = {minusPt n} := by
    ext w
    change (cover (-1) w = cover (-1) (minusPt n) ∧ w ∈ V) ↔ w = minusPt n
    rw [fiber]
    constructor
    · rintro ⟨h | h, hw⟩
      · exact h
      · exact (hp (h ▸ hw)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hm⟩
  rw [he, betti_zero (finite_singleton _), Cardinal.mk_singleton]

lemma betti_two {V : Set P} {n : ℕ} (hm : minusPt n ∈ V) (hp : plusPt n ∈ V) :
    betti ↥(slice (cover (-1)) V (minusPt n)) 0 = 2 := by
  have he : slice (cover (-1)) V (minusPt n) = {minusPt n, plusPt n} := by
    ext w
    change (cover (-1) w = cover (-1) (minusPt n) ∧ w ∈ V) ↔
      w = minusPt n ∨ w = plusPt n
    rw [fiber]
    exact and_iff_left_of_imp (by rintro (rfl | rfl) <;> assumption)
  rw [he, betti_zero ((finite_singleton _).insert _),
    Cardinal.mk_insert (show minusPt n ∉ {plusPt n} from distinct n),
    Cardinal.mk_singleton, one_add_one_eq_two]

lemma plus_far {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : ε⁻¹ < (n : ℝ)) :
    plusPt n ∈ metricBall chart FS ∞ ε := by
  apply far_mem hε
  rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma minus_mem {ε : ℝ} {n : ℕ} (h : plusPt (n + 1) ∈ metricBall chart FS ∞ ε) :
    minusPt n ∈ metricBall chart FS ∞ ε := by
  simp only [plusPt, Nat.cast_add, Nat.cast_one] at h
  exact neg_mem h

/-- At every small radius the same ball gives two different zeroth
Betti numbers. Cross the first boundary between consecutive even integers,
then take two further consecutive even integers in the tail. -/
lemma variation {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ n m : ℕ,
      minusPt n ∈ metricBall chart FS ∞ ε ∧ minusPt m ∈ metricBall chart FS ∞ ε ∧
      betti ↥(slice (cover (-1)) (metricBall chart FS ∞ ε) (minusPt n)) 0 = 1 ∧
      betti ↥(slice (cover (-1)) (metricBall chart FS ∞ ε) (minusPt m)) 0 = 2 := by
  let V := metricBall chart FS ∞ ε
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hmp : plusPt m ∈ V := plus_far hε hm
  have hmm : minusPt m ∈ V := by
    apply minus_mem
    apply plus_far hε
    push_cast
    linarith
  obtain ⟨n, hn, hn'⟩ : ∃ n, plusPt n ∉ V ∧ plusPt (n + 1) ∈ V := by
    by_contra h
    have hall (j : ℕ) : plusPt j ∉ V := by
      induction j with
      | zero => simpa [plusPt, V] using no_origin he
      | succ j ih => exact fun hj => h ⟨j, ih, hj⟩
    exact hall m hmp
  have hnm : minusPt n ∈ V := minus_mem hn'
  exact ⟨n, m, hnm, hmm, betti_one hnm hn, betti_two hmm hmp⟩

lemma fails : ¬ LocallyConstantBetti chart FS (cover (-1)) regular ∞ := by
  rintro ⟨δ, hδ, β, hβ⟩
  let ε := min (δ / 2) 1
  have he : 0 < ε := lt_min (half_pos hδ) one_pos
  have hi : ε ∈ Ioo (0 : ℝ) δ := ⟨he, (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
  obtain ⟨n, m, hn, hm, h1, h2⟩ := variation he (min_le_right _ _)
  rw [hβ ε hi _ hn (admissible n)] at h1
  rw [hβ ε hi _ hm (admissible m)] at h2
  have h12 := h1.symm.trans h2
  norm_num at h12

end MO265252

open MO265252

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265252.main) := by
  intro h
  exact fails (h P P ℂ ℂ Bool Bool Bool Bool chart coords chart coords (cover (-1)) regular FS
    atlas atlas (cover_surj _) (cover_open _) reg_nonempty reg_zariski (cover_smooth _)
    kahler_FS OnePoint.infty)
