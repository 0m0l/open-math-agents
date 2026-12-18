import OMAStatements.S_mo_480636

/-!
# Bounded comparison on a half space

We give a direct doubled-variables proof. The quadratic penalty is adapted to
the direction of the boundary derivative rather than the Euclidean normal.
The second-order maximum estimate is derived here, not assumed as a lemma:
the slope on an upper contact set and the distance to that set are differentiable
at a common point by Rademacher. A geometric increment estimate then gives
a second-order expansion without differentiating along the gaps of the set.

Background for the method: Crandall, Ishii and Lions, User's guide to viscosity
solutions of second order partial differential equations, Sections 3 and 7.
-/
noncomputable section

open OMA.S_mo_480636 Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace Comparison480636

section Contact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- A quadratic contact on a possibly nonmeasurable set gives a Lipschitz slope. -/
lemma slopeLip {f : E → ℝ} {s : Set E} {g : E → E →L[ℝ] ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x ∈ s, ∀ z : E, |f z - f x - g x (z - x)| ≤ C * ‖z - x‖^2) :
    LipschitzOnWith ⟨6*C, by positivity⟩ g s := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [dist_eq_norm, dist_eq_norm]
  change ‖g x - g y‖ ≤ 6*C * ‖x-y‖
  by_cases he : x = y
  · simp [he]
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let a := ‖x-y‖ • v
  have ha : ‖a‖ = ‖x-y‖ := by simp [a,norm_smul,hv]
  have ha' : ‖x + a - y‖ ≤ 2 * ‖x-y‖ := by
    rw [add_sub_right_comm]; simpa [ha, two_mul] using norm_add_le (x-y) a
  have h₁ := abs_le.mp (h x hx (x+a))
  have h₂ := abs_le.mp (h y hy (x+a))
  have h₃ := abs_le.mp (h y hy x)
  rw [add_sub_cancel_left, ha] at h₁
  rw [add_sub_right_comm, map_add] at h₂
  have h₄ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha' 2) hC
  rw [add_sub_right_comm] at h₄
  have ht : ‖(g x - g y) a‖ ≤ ‖x-y‖ * (6*C * ‖x-y‖) := by
    rw [Real.norm_eq_abs, sub_apply, abs_le]
    constructor <;> linarith
  rw [show a = ‖x-y‖ • v from rfl, map_smul, norm_smul, norm_norm] at ht
  exact (mul_le_mul_iff_right₀ hd).mp ht

open Module in
lemma goodContact [FiniteDimensional ℝ E] {s : Set E} {g : E → E →L[ℝ] ℝ}
    {C : ℝ≥0} (hg : LipschitzOnWith C g s) {δ : ℝ} (hd : 0 < δ)
    (himage : ball 0 δ ⊆ g '' s) :
    ∃ x ∈ s, DifferentiableWithinAt ℝ g s x ∧
      HasFDerivAt (fun y => infDist y s) (0 : E →L[ℝ] ℝ) x := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let := borel (E →L[ℝ] ℝ)
  let : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩
  have he : finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap :
        (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  have hp : 0 < μH[finrank ℝ E] s := by
    have hz : 0 < μH[finrank ℝ E] (g '' s) := by
      rw [← he]
      exact (isOpen_ball.measure_pos _ (nonempty_ball.mpr hd)).trans_le (measure_mono himage)
    have hle := hg.hausdorffMeasure_image_le (d := (finrank ℝ E : ℝ)) (by positivity)
    by_contra! hs
    rw [nonpos_iff_eq_zero.mp hs, mul_zero] at hle
    exact hz.not_ge hle
  have hh : ∀ᵐ x ∂μH[finrank ℝ E], x ∈ s →
      DifferentiableWithinAt ℝ g s x ∧ HasFDerivAt (fun y => infDist y s) (0 : E →L[ℝ] ℝ) x := by
    filter_upwards [hg.ae_differentiableWithinAt_of_mem (μ := μH[finrank ℝ E]),
      (lipschitz_infDist_pt s).ae_differentiableAt (μ := μH[finrank ℝ E])] with x hx hx' hs
    have hm : IsLocalMin (fun y => infDist y s) x :=
      Eventually.of_forall (fun y => by simpa [infDist_zero_of_mem hs] using
        (infDist_nonneg : 0 ≤ infDist y s))
    exact ⟨hx hs, hm.fderiv_eq_zero ▸ hx'.hasFDerivAt⟩
  by_contra! h
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp hh)
  intro x hx hx'
  obtain ⟨a,b⟩ := hx' hx
  exact h x hx a b

/-- The contact points can approximate all small displacements.  In addition
the slopes there have one common linear approximation. -/
lemma nearContact {s : Set E} {g : E → E →L[ℝ] ℝ}
    {x : E} (hx : x ∈ s) {A : E →L[ℝ] E →L[ℝ] ℝ}
    (hg : HasFDerivWithinAt g A s x)
    (hd : HasFDerivAt (fun y => infDist y s) (0 : E →L[ℝ] ℝ) x)
    {η : ℝ} (hη : 0 < η) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ᶠ h : E in 𝓝 0, ∃ y ∈ s, ‖x + a • h - y‖ ≤ η * ‖h‖ ∧
      ‖g y - g x - A (a • h)‖ ≤ η * ‖h‖ := by
  let t := min 1 (η / (3 + ‖A‖))
  have ht : 0 < t := by unfold t; positivity
  have hta : t * (3 + ‖A‖) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht' : t ≤ 1 := min_le_left _ _
  have htη : t ≤ η := by nlinarith [norm_nonneg A]
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp (hg.isLittleO.def ht)
  have hh := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def (show 0 < t / 2 by positivity)
  have hc : Tendsto (fun h : E => a • h) (𝓝 0) (𝓝 0) := by
    simpa only [smul_zero] using ((show Continuous (fun h : E => a • h) by fun_prop).tendsto 0)
  filter_upwards [hc.eventually hh, Metric.ball_mem_nhds (0:E) (show 0 < r/2 by positivity)]
    with h hh' hhr
  rw [mem_ball, dist_zero_right] at hhr
  by_cases he : h = 0
  · exact ⟨x,hx, by simp [he], by simp [he]⟩
  have hh0 := norm_pos_iff.mpr he
  have hah : ‖a • h‖ ≤ ‖h‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_left hh0.le ha'
  simp only [infDist_zero_of_mem hx, sub_zero, zero_apply,
    Real.norm_of_nonneg infDist_nonneg] at hh'
  obtain ⟨y, hy, hy'⟩ := (infDist_lt_iff (x := x + a • h) ⟨x,hx⟩).mp
    (show infDist (x + a • h) s < t * ‖h‖ by nlinarith)
  rw [dist_eq_norm] at hy'
  have hyx : ‖y-x‖ ≤ 2 * ‖h‖ := by
    have hh₁ := norm_sub_le_norm_sub_add_norm_sub y (x + a • h) x
    rw [norm_sub_rev y (x + a • h), add_sub_cancel_left] at hh₁
    nlinarith
  have hyy := hr' (show y ∈ ball x r ∩ s from ⟨by rw [mem_ball,dist_eq_norm]; linarith,hy⟩)
  refine ⟨y,hy,hy'.le.trans (mul_le_mul_of_nonneg_right htη hh0.le),?_⟩
  change ‖g y - g x - A (y-x)‖ ≤ t * ‖y-x‖ at hyy
  have ha₂ : ‖A (y-x) - A (a • h)‖ ≤ ‖A‖ * (t * ‖h‖) := by
    rw [← map_sub, sub_sub]
    rw [norm_sub_rev] at hy'
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy'.le (norm_nonneg A))
  have hl := norm_sub_le_norm_sub_add_norm_sub (g y - g x) (A (y-x)) (A (a • h))
  linarith [mul_le_mul_of_nonneg_left hyx ht.le,
    mul_le_mul_of_nonneg_right hta hh0.le,mul_pos ht hh0]

def rem2 (f : E → ℝ) (x : E) (p : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (h : E) : ℝ := f (x+h) - f x - p h - (A h h) / 2

lemma bilBound (A : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    |A v v| ≤ ‖A‖ * ‖v‖^2 := by
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  exact ((A v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v))

/-- Control one step from h down to (1-η)h by the same nearby contact. -/
lemma remainderStep {f : E → ℝ} {s : Set E} {g : E → E →L[ℝ] ℝ}
    {x : E} {A : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u ∈ s, ∀ z : E, |f z - f u - g u (z - u)| ≤ C * ‖z - u‖^2)
    {η : ℝ} (hη : 0 < η) {v y : E} (hy : y ∈ s)
    (h₁ : ‖x + (1-η) • v - y‖ ≤ η * ‖v‖)
    (h₂ : ‖g y - g x - A ((1-η) • v)‖ ≤ η * ‖v‖) :
    |rem2 f x (g x) A v - rem2 f x (g x) A ((1-η) • v)| ≤
      (5*C+1+‖A‖)*η^2*‖v‖^2 := by
  have hb : ‖x + v - y‖ ≤ 2*η*‖v‖ := by
    have hk := norm_sub_le_norm_sub_add_norm_sub (x+v) (x+(1-η) • v) y
    rw [add_sub_add_left_eq_sub, sub_smul, one_smul, sub_sub_cancel,
      norm_smul,Real.norm_of_nonneg hη.le] at hk
    rw [sub_smul,one_smul] at h₁
    linarith
  have hk := (h y hy (x+v)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hC)
  have hk' := (h y hy (x+(1-η) • v)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) hC)
  have hg := ((g y - g x - A ((1-η) • v)).le_opNorm (η • v)).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg hη.le, Real.norm_eq_abs] at hg
  have hr := mul_le_mul_of_nonneg_left (bilBound A v) (sq_nonneg η)
  have hl : |rem2 f x (g x) A v - rem2 f x (g x) A ((1-η) • v)| ≤
      |f (x+v) - f y - g y (x+v-y)| +
      |f (x+(1-η) • v) - f y - g y (x+(1-η) • v -y)| +
      |(g y - g x - A ((1-η) • v)) (η • v)| + |η^2/2 * (A v v)| := by
    have he : rem2 f x (g x) A v - rem2 f x (g x) A ((1-η) • v) =
        f (x+v) - f y - g y (x+v-y) -
        (f (x+(1-η) • v) - f y - g y (x+(1-η) • v -y)) +
        (g y - g x - A ((1-η) • v)) (η • v) - η^2/2 * (A v v) := by
      simp only [rem2, map_sub, map_add, map_smul, smul_apply,
        sub_apply, smul_eq_mul]
      ring
    rw [he]
    exact (abs_sub _ _).trans (add_le_add_left
      ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)) _)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ η^2/2 by positivity)] at hl
  linarith [mul_nonneg (mul_nonneg (norm_nonneg A) (sq_nonneg η)) (sq_nonneg ‖v‖)]

lemma geomBound {R : E → ℝ} {ε a r M : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h0 : ∀ v, |R v| ≤ M * ‖v‖^2)
    (h : ∀ v, ‖v‖ < r → |R v - R (a • v)| ≤ ε * (1-a^2) * ‖v‖^2)
    (v : E) (hv : ‖v‖ < r) : |R v| ≤ ε * ‖v‖^2 := by
  have hh : ∀ n : ℕ, |R v| - ε * ‖v‖^2 ≤ (M - ε) * (a^n * ‖v‖)^2 := by
    intro n
    have hh' : |R v| - ε * ‖v‖^2 ≤ |R (a^n • v)| - ε * (a^n * ‖v‖)^2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have ha₁ : ‖a^n • v‖ = a^n * ‖v‖ := by rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        have hl : ‖a^n • v‖ < r := by
          rw [ha₁]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le ha'.le)).trans_lt hv
        have he := (abs_sub_abs_le_abs_sub _ _).trans (h _ hl)
        rw [ha₁,smul_smul,← pow_succ'] at he
        apply ih.trans
        rw [pow_succ' a n]
        rw [pow_succ' a n] at he
        linarith
    have hz := h0 (a^n • v)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hz
    linarith
  have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const ‖v‖
  have he := ge_of_tendsto ((hb.pow 2).const_mul (M-ε)) (Eventually.of_forall hh)
  simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_nonpos] using he

/-- The elementary two-contact estimate yields a full second-order jet.
No differentiability of f away from the contact set is assumed. -/
lemma contactTaylor [FiniteDimensional ℝ E]
    {f : E → ℝ} {s : Set E} {g : E → E →L[ℝ] ℝ} {C δ ε : ℝ}
    (hC : 0 ≤ C) (hd : 0 < δ) (he : 0 < ε)
    (h : ∀ u ∈ s, ∀ z : E, |f z - f u - g u (z-u)| ≤ C * ‖z-u‖^2)
    (him : ball 0 δ ⊆ g '' s) :
    ∃ x ∈ s, ∃ A : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ᶠ v : E in 𝓝 0, |rem2 f x (g x) A v| ≤ ε * ‖v‖^2 := by
  obtain ⟨x,hx,hg,hx'⟩ := goodContact (slopeLip hC h) hd him
  let A := fderivWithin ℝ g s x
  let B := 5*C + 1 + ‖A‖
  have hB : 0 < B := by unfold B; positivity
  let η := min (1/2) (ε/B)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/2 := min_le_left _ _
  have hηB : η * B ≤ ε := (le_div_iff₀ hB).mp (min_le_right _ _)
  have ha : 0 < 1-η := by linarith
  have ha' : 1-η < 1 := by linarith
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp
     (nearContact hx hg.hasFDerivWithinAt hx' hη ha ha'.le)
  refine ⟨x,hx,A,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with v hv
  rw [mem_ball,dist_zero_right] at hv
  refine geomBound (M := C + ‖A‖/2) ha ha' ?_ ?_ v hv
  · intro z
    have hh := h x hx (x + z)
    rw [add_sub_cancel_left] at hh
    unfold rem2
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [bilBound A z]
  · intro z hz
    obtain ⟨y,hy,h₁,h₂⟩ := hr' z (by rwa [mem_ball,dist_zero_right])
    have ht : ‖g y - g x - A ((1-η) • z)‖ ≤ η * ‖z‖ := h₂
    refine (remainderStep hC h hη hy h₁ ht).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖z‖))
    change B * η^2 ≤ _
    linarith [mul_le_mul_of_nonneg_right hηB hη.le, mul_nonneg (mul_nonneg he.le hη.le) ha.le]

end Contact

section Maximum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Lin (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Bil (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Lin E

def slope (H : Bil E) : E →L[ℝ] Lin E := H + H.flip
lemma slope_apply (H : Bil E) (x v : E) : slope H x v = H x v + H v x := rfl
lemma quadAdd (H : Bil E) (x v : E) :
    H (x+v) (x+v) = H x x + slope H x v + H v v := by
  simp only [slope_apply, map_add, add_apply]; ring
lemma quadSub (H : Bil E) (x v : E) :
    H (x-v) (x-v) = H x x - slope H x v + H v v := by
  simp only [slope_apply, map_sub, sub_apply]; ring

lemma uscMax [FiniteDimensional ℝ E] {s : Set E} {f : E → ℝ} (hs : IsClosed s)
    (hf : UpperSemicontinuousOn f s) (a : E) (ha : a ∈ s) (R : ℝ)
    (h : ∀ x ∈ s, f a ≤ f x → ‖x‖ ≤ R) :
    ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  let t := closedBall (0:E) R ∩ s
  have ha' : a ∈ t := ⟨by rw [mem_closedBall,dist_zero_right]; exact h a ha le_rfl, ha⟩
  have ht : IsCompact t := (isCompact_closedBall _ _).inter_right hs
  obtain ⟨x,hx,hx'⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨a,ha'⟩ ht
    (hf.mono inter_subset_right)
  refine ⟨x,hx.2,fun y hy => ?_⟩
  by_cases he : f a ≤ f y
  · exact hx' (show y ∈ t from ⟨by rw [mem_closedBall,dist_zero_right]; exact h y hy he, hy⟩)
  · exact (le_of_not_ge he).trans (hx' ha')

/-- Data at a maximum after the affine part of the penalty has been removed. -/
structure Peak (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  hs : IsClosed s
  o : E
  ho : o ∈ s
  F : E → ℝ
  hF : UpperSemicontinuousOn F s
  f0 : F o = 0
  H : Bil E
  c : ℝ
  hc : 0 < c
  hH : ∀ x, c * ‖x‖^2 ≤ H x x
  major : ∀ z ∈ s, F z ≤ H (z-o) (z-o)
  Q : Bil E
  hQ : ∀ x, ‖x‖^2 ≤ Q x x

namespace Peak

variable (d : Peak E)

def K : ℝ := 2 * ‖d.H‖ + 1
def G (z y : E) : ℝ := d.F z - d.K * d.Q (z-d.o-y) (z-d.o-y) - 3 * d.H y y
def W (y : E) : ℝ := ⨆ z : d.s, d.G z y
def Ct (z y : E) (p : Lin E) : Prop :=
  z ∈ d.s ∧ ∀ b ∈ d.s, ∀ w, d.G b w ≤ d.G z y + p (w-y)

lemma Hnn (x : E) : 0 ≤ d.H x x :=
  (mul_nonneg d.hc.le (sq_nonneg _)).trans (d.hH x)
lemma Qnn (x : E) : 0 ≤ d.Q x x := (sq_nonneg _).trans (d.hQ x)
lemma Knn : 0 ≤ d.K := by unfold K; positivity

lemma majorG {z : E} (hz : z ∈ d.s) (w : E) :
    d.G z w ≤ -d.c * ‖w‖^2 - ‖z-d.o-w‖^2 := by
  let a := z-d.o-w
  have h1 : d.H (z-d.o) (z-d.o) ≤ 2 * d.H w w + 2 * d.H a a := by
    have h2 := d.Hnn (a-w)
    have h3 := quadAdd d.H a w
    rw [show a+w=z-d.o by simp [a]] at h3
    rw [quadSub] at h2
    linarith
  have h4 := mul_le_mul_of_nonneg_left (d.hQ a) d.Knn
  have h5 := (abs_le.mp (bilBound d.H a)).2
  unfold K at h4
  change d.F z - d.K * d.Q a a - 3 * d.H w w ≤ -d.c * ‖w‖^2 - ‖a‖^2
  unfold K
  linarith [d.major z hz, d.hH w]

lemma leW {z : E} (hz : z ∈ d.s) (w : E) : d.G z w ≤ d.W w := by
  have hb : BddAbove (range (fun b : d.s => d.G b w)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨b,rfl⟩
    have hc := d.hc
    exact (d.majorG b.property w).trans (by nlinarith [mul_nonneg hc.le (sq_nonneg ‖w‖)])
  exact le_ciSup hb (⟨z,hz⟩ : d.s)

lemma near {p : Lin E} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hp : ‖p‖ < d.c * r) (hp' : ‖p‖ < r^2)
    {z y : E} (hz : z ∈ d.s) (hy : 0 ≤ d.G z y - p y) :
    ‖y‖ < r ∧ ‖z-d.o-y‖ < r ∧ ‖z-d.o‖ < 2*r ∧ -r ≤ d.F z := by
  have h₁ := d.majorG hz y
  have h₂ : -(‖p‖ * ‖y‖) ≤ p y := (abs_le.mp (by simpa using p.le_opNorm y)).1
  have h₃ : ‖y‖ < r := by
    by_contra! h
    have ha := mul_lt_mul_of_pos_right (hp.trans_le
      (mul_le_mul_of_nonneg_left h d.hc.le)) (hr.trans_le h)
    nlinarith [sq_nonneg ‖z-d.o-y‖]
  have h₄ := (mul_le_of_le_one_right (norm_nonneg p) (h₃.le.trans hr')).trans_lt hp'
  have h₅ : ‖z-d.o-y‖ < r := by
    nlinarith [mul_nonneg d.hc.le (sq_nonneg ‖y‖)]
  refine ⟨h₃,h₅,?_,?_⟩
  · have h6 := norm_add_le (z-d.o-y) y
    rw [sub_add_cancel] at h6; linarith
  · unfold G at hy
    nlinarith [mul_nonneg d.Knn (d.Qnn (z-d.o-y)), d.Hnn y]

lemma contactExists [FiniteDimensional ℝ E] {p : Lin E} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hp : ‖p‖ < d.c * r) (hp' : ‖p‖ < r^2) : ∃ z y, d.Ct z y p := by
  let f : E × E → ℝ := fun v => d.G v.1 v.2 - p v.2
  let t := d.s ×ˢ (univ : Set E)
  have ht : IsClosed t := d.hs.prod isClosed_univ
  have hf : UpperSemicontinuousOn f t := by
    have h1 : UpperSemicontinuousOn (fun v : E × E => d.F v.1) t :=
      d.hF.comp continuous_fst.continuousOn (fun _ h => h.1)
    let a : E × E → ℝ := fun v => -(d.K * d.Q (v.1-d.o-v.2) (v.1-d.o-v.2))
      - 3 * d.H v.2 v.2 - p v.2
    have he : f = fun v => d.F v.1 + a v := by
      ext v; simp only [f,G,a]; ring
    rw [he]
    exact h1.add ((show Continuous a by unfold a; fun_prop).continuousOn.upperSemicontinuousOn)
  have hzero : f (d.o,0) = 0 := by simp [f,G,d.f0]
  obtain ⟨⟨z,y⟩,hv,hm⟩ := uscMax ht hf (d.o,0) ⟨d.ho,mem_univ _⟩
    (‖d.o‖+2*r) (by
      rintro ⟨z,y⟩ hz h
      rw [hzero] at h
      obtain ⟨h1,_,h2,_⟩ := d.near hr hr' hp hp' (z:=z) (y:=y) hz.1 h
      change max ‖z‖ ‖y‖ ≤ _
      have ha := norm_add_le (z-d.o) d.o
      rw [sub_add_cancel] at ha
      exact max_le (by linarith) (by linarith [norm_nonneg d.o]))
  refine ⟨z,y,hv.1, fun b hb w => ?_⟩
  have ha : d.G b w - p w ≤ d.G z y - p y := hm (b,w) ⟨hb,mem_univ _⟩
  rw [map_sub]; linarith

def C : ℝ := 2 * d.K * ‖d.Q‖ + 6 * ‖d.H‖
lemma Cnn : 0 ≤ d.C := by
  have hk := d.Knn
  unfold C; positivity

lemma upper {z y : E} {p : Lin E} (ht : d.Ct z y p) (w : E) :
    d.W w ≤ d.G z y + p (w-y) := by
  let : Nonempty d.s := ⟨⟨d.o,d.ho⟩⟩
  exact ciSup_le (fun b => ht.2 b b.property w)

lemma Weq {z y : E} {p : Lin E} (ht : d.Ct z y p) : d.W y = d.G z y := by
  apply le_antisymm _ (d.leW ht.1 y)
  simpa using d.upper ht y

lemma contactBound {z y : E} {p : Lin E} (ht : d.Ct z y p) (w : E) :
    |d.W w - d.W y - p (w-y)| ≤ d.C * ‖w-y‖^2 := by
  have hu := d.upper ht w
  have hl := d.leW ht.1 w
  have ho := ht.2 z ht.1 (y-(w-y))
  rw [show y - (w-y) - y = -(w-y) by abel, map_neg] at ho
  rw [d.Weq ht]
  have he : d.G z w + d.G z (y-(w-y)) =
      2 * d.G z y - 2*d.K * d.Q (w-y) (w-y) - 6 * d.H (w-y) (w-y) := by
    unfold G
    have hq := quadSub d.Q (z-d.o-y) (w-y)
    have hq' := quadAdd d.Q (z-d.o-y) (w-y)
    have hh := quadAdd d.H y (w-y)
    rw [show z-d.o-y-(w-y) = z-d.o-w by abel] at hq
    rw [show z-d.o-y+(w-y) = z-d.o-(y-(w-y)) by abel] at hq'
    rw [show y+(w-y) = w by abel] at hh
    rw [hq, hq', hh, quadSub d.H y (w-y)]
    ring
  rw [abs_le]
  refine ⟨?_, by linarith [mul_nonneg d.Cnn (sq_nonneg ‖w-y‖)]⟩
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp (bilBound d.Q (w-y))).2 d.Knn
  have hh := (abs_le.mp (bilBound d.H (w-y))).2
  unfold C
  linarith

lemma slopeEq {z y : E} {p : Lin E} (ht : d.Ct z y p) : fderiv ℝ d.W y = p := by
  suffices HasFDerivAt d.W p y from this.fderiv
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have he : Tendsto (fun v : E => d.C * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using ((show Continuous (fun v : E => d.C * ‖v‖) by fun_prop).tendsto 0)
  filter_upwards [he.eventually (gt_mem_nhds hε)] with v hv
  have ha := d.contactBound ht (y+v)
  rw [add_sub_cancel_left, sq, ← mul_assoc] at ha
  rw [Real.norm_eq_abs]
  exact ha.trans (mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _))

/-- There is a small tilt whose global contact point has a jet. -/
lemma jet [FiniteDimensional ℝ E] {r ε : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) :
    ∃ z y p, d.Ct z y p ∧ ‖y‖ < r ∧ ‖z-d.o‖ < 2*r ∧ -r ≤ d.F z ∧ ‖p‖ < r^2 ∧
      ∃ A : Bil E, ∀ᶠ v : E in 𝓝 0, |rem2 d.W y p A v| ≤ ε * ‖v‖^2 := by
  let δ := min (d.c*r) (r^2)
  have hδ : 0 < δ := by have := d.hc; unfold δ; positivity
  let s : Set E := {y | ∃ z p, ‖p‖ < δ ∧ d.Ct z y p}
  have hh : ∀ y ∈ s, ∀ w : E,
      |d.W w - d.W y - fderiv ℝ d.W y (w-y)| ≤ d.C * ‖w-y‖^2 := by
    rintro y ⟨z,p,_,ht⟩ w
    rw [d.slopeEq ht]
    exact d.contactBound ht w
  have him : ball 0 δ ⊆ fderiv ℝ d.W '' s := by
    intro p hp
    rw [mem_ball,dist_zero_right] at hp
    obtain ⟨z,y,ht⟩ := d.contactExists hr hr' (lt_min_iff.mp hp).1 (lt_min_iff.mp hp).2
    exact ⟨y,⟨z,p,hp,ht⟩,d.slopeEq ht⟩
  obtain ⟨y,⟨z,p,hp,ht⟩,A,hA⟩ := contactTaylor d.Cnn hδ he hh him
  have hm := ht.2 d.o d.ho 0
  have h0 : d.G d.o 0 = 0 := by simp [G,d.f0]
  rw [h0,zero_sub,map_neg,← sub_eq_add_neg] at hm
  obtain ⟨h1,_,h2,h3⟩ := d.near hr hr' (lt_min_iff.mp hp).1 (lt_min_iff.mp hp).2 ht.1 hm
  rw [d.slopeEq ht] at hA
  exact ⟨z,y,p,ht,h1,h2,h3,(lt_min_iff.mp hp).2,A,hA⟩

end Peak
end Maximum

abbrev Twin := Point × Point
def left : Point →L[ℝ] Twin := ContinuousLinearMap.inl ℝ Point Point
def right : Point →L[ℝ] Twin := ContinuousLinearMap.inr ℝ Point Point
def fstL : Twin →L[ℝ] Point := ContinuousLinearMap.fst ℝ Point Point
def sndL : Twin →L[ℝ] Point := ContinuousLinearMap.snd ℝ Point Point
def proj (i : Fin 3) : Lin Point := ContinuousLinearMap.proj i
def mulB := ContinuousLinearMap.mul ℝ ℝ
def eu : Bil Point :=
  mulB.bilinearComp (proj 0) (proj 0) + mulB.bilinearComp (proj 1) (proj 1) +
  mulB.bilinearComp (proj 2) (proj 2)
def wide : Bil Twin := eu.bilinearComp fstL fstL + eu.bilinearComp sndL sndL

lemma eu_apply (x y : Point) : eu x y = x 0*y 0 + x 1*y 1 + x 2*y 2 := rfl
lemma wide_apply (x y : Twin) : wide x y = eu x.1 y.1 + eu x.2 y.2 := rfl
lemma eu_nn (x : Point) : 0 ≤ eu x x := by
  rw [eu_apply]; nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

lemma normSqLE {x : Point} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, (x i)^2 ≤ r) : ‖x‖^2 ≤ r := by
  have ht : ‖x‖ ≤ Real.sqrt r := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hx i)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (Real.sq_sqrt hr).le

lemma eu_lo (x : Point) : ‖x‖^2 ≤ eu x x := by
  refine normSqLE (eu_nn x) ?_
  intro i
  rw [eu_apply]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

lemma wide_lo (x : Twin) : ‖x‖^2 ≤ wide x x := by
  rw [wide_apply]
  change max ‖x.1‖ ‖x.2‖ ^ 2 ≤ _
  rcases le_total ‖x.1‖ ‖x.2‖ with h|h
  · rw [max_eq_right h]; linarith [eu_lo x.2,eu_nn x.1]
  · rw [max_eq_left h]; linarith [eu_lo x.1,eu_nn x.2]

def domain : Set Twin := closedDomain ×ˢ closedDomain
def gap (u v : Point → ℝ) (z : Twin) : ℝ := u z.1 - v z.2

lemma domain_closed : IsClosed domain := by
  have h : IsClosed closedDomain := isClosed_le (continuous_apply 0) (continuous_apply 2)
  exact h.prod h

lemma gap_usc {u v : Point → ℝ} (hu : UpperSemicontinuousOn u closedDomain)
    (hv : LowerSemicontinuousOn v closedDomain) :
    UpperSemicontinuousOn (gap u v) domain := by
  have h₁ : UpperSemicontinuousOn (fun z : Twin => u z.1) domain :=
    hu.comp continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : LowerSemicontinuousOn (fun z : Twin => v z.2) domain :=
    hv.comp continuous_snd.continuousOn (fun _ h => h.2)
  exact h₁.add (continuous_neg.comp_lowerSemicontinuousOn_antitone h₂ (fun _ _ h => neg_le_neg h))

namespace Peak

variable (d : Peak Twin)

/-- The affine-normalized objective and the regularizing quadratic separate
in the two variables. Only the explicit term -3H couples them. -/
def Split : Prop := d.s = domain ∧ d.Q = wide ∧
  ∀ z b : Twin, d.F z + d.F b = d.F (z.1,b.2) + d.F (b.1,z.2)

lemma splitBound (hs : d.Split) {z y : Twin} {p : Lin Twin} (ht : d.Ct z y p)
    (h k : Point) :
    d.W (y+left h) + d.W (y+right k) ≤
      2*d.W y + p (left h+right k) +
      3*(d.H (left h+right k) (left h+right k) - d.H (left h) (left h) - d.H (right k) (right k)) := by
  let R := 2*d.W y + p (left h+right k) +
      3*(d.H (left h+right k) (left h+right k) - d.H (left h) (left h) - d.H (right k) (right k))
  let : Nonempty d.s := ⟨⟨d.o,d.ho⟩⟩
  change d.W (y+left h) + d.W (y+right k) ≤ R
  apply le_sub_iff_add_le.mp
  apply ciSup_le
  rintro ⟨a,ha⟩
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  apply le_sub_iff_add_le.mp
  apply ciSup_le
  rintro ⟨b,hb⟩
  apply le_sub_iff_add_le.mpr
  have hab : (a.1,b.2) ∈ d.s := by rw [hs.1] at *; exact ⟨ha.1,hb.2⟩
  have hba : (b.1,a.2) ∈ d.s := by rw [hs.1] at *; exact ⟨hb.1,ha.2⟩
  have h₁ := ht.2 _ hab (y+(left h+right k))
  have h₂ := ht.2 _ hba y
  rw [add_sub_cancel_left,← d.Weq ht] at h₁
  rw [sub_self,map_zero,add_zero,← d.Weq ht] at h₂
  change d.G b (y+right k) + d.G a (y+left h) ≤ R
  have ha₁ : d.G b (y+right k) + d.G a (y+left h) =
      d.G (a.1,b.2) (y+(left h+right k)) + d.G (b.1,a.2) y +
      3*(d.H (left h+right k) (left h+right k) - d.H (left h) (left h) - d.H (right k) (right k)) := by
    have hh := hs.2.2 a b
    unfold G
    rw [hs.2.1,quadAdd d.H y,quadAdd d.H y,quadAdd d.H y,map_add]
    simp only [wide_apply,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      left,right,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,zero_add,add_zero,map_add]
    linarith
  unfold R
  linarith

def jetQuad (A : Bil Twin) (ε : ℝ) : Bil Twin :=
  (1/2 : ℝ) • A + ε • d.Q + (3:ℝ) • d.H
def jetSlope (p : Lin Twin) (y : Twin) : Lin Twin := p + (3:ℝ) • slope d.H y

lemma jetArea {A : Bil Twin} {y : Twin} {p : Lin Twin} {ε : ℝ}
    (he : 0 < ε) (hv : ∀ᶠ t : Twin in 𝓝 0, |rem2 d.W y p A t| ≤ ε * ‖t‖^2) :
    ∀ᶠ t : Twin in 𝓝 0,
      let r := d.W (y+t) - d.W y - p t + 3 * d.H t t - d.jetQuad A ε t t;
      -(2*ε * d.Q t t) ≤ r ∧ r ≤ 0 := by
  filter_upwards [hv] with t ht
  have hq := mul_le_mul_of_nonneg_left (d.hQ t) he.le
  have h := abs_le.mp ht
  unfold rem2 at h
  simp only [jetQuad,add_apply,smul_apply,smul_eq_mul]
  constructor <;> linarith

/-- Along a simultaneous displacement, the cross penalty has no trace cost. -/
lemma jetTrace (hs : d.Split) {z y : Twin} {p : Lin Twin} (ht : d.Ct z y p)
    {A : Bil Twin} {ε : ℝ} (he : 0 < ε)
    (hv : ∀ᶠ t : Twin in 𝓝 0, |rem2 d.W y p A t| ≤ ε * ‖t‖^2) (h : Point) :
    d.jetQuad A ε (left h) (left h) + d.jetQuad A ε (right h) (right h) ≤
      3*d.H (left h+right h) (left h+right h) +
        2*ε*(d.Q (left h) (left h) + d.Q (right h) (right h)) := by
  have hc (u : Twin) : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using
      ((show Continuous (fun t : ℝ => t • u) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have h1 := (hc (left h)).eventually (d.jetArea he hv)
  have h2 := (hc (right h)).eventually (d.jetArea he hv)
  have hp₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t,hp,hL,hR⟩ := (Eventually.and hp₀ (h1.and h2)).exists
  change 0 < t at hp
  have hS := d.splitBound hs ht (t • h) (t • h)
  rw [map_smul,map_smul,← smul_add] at hS
  have hL' := hL.1
  have hR' := hR.1
  simp only [map_add, map_smul, smul_apply, smul_eq_mul] at hL' hR' hS
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hp)).mp
  simp only [map_add]
  linarith

lemma jetMove {z y : Twin} {p : Lin Twin} (ht : d.Ct z y p)
    {A : Bil Twin} {ε : ℝ} (he : 0 < ε)
    (hv : ∀ᶠ t : Twin in 𝓝 0, |rem2 d.W y p A t| ≤ ε * ‖t‖^2) :
    ∀ᶠ t : Twin in 𝓝 0, z+t ∈ d.s →
      d.F (z+t) - d.F z ≤ d.jetSlope p y t + d.jetQuad A ε t t := by
  filter_upwards [d.jetArea he hv] with t h
  intro hzt
  have h1 := d.leW hzt (y+t)
  rw [G,show z+t-d.o-(y+t)=z-d.o-y by abel,quadAdd d.H y] at h1
  have h2 := h.2
  rw [d.Weq ht,G] at h2
  simp only [jetSlope,add_apply,smul_apply,smul_eq_mul]
  linarith

end Peak

def axis (i : Fin 3) : Point := Pi.single i 1
def test (z : Point) (p : Lin Point) (B : Bil Point) (x : Point) : ℝ :=
  p (x-z) + B (x-z) (x-z)

lemma testRegular (z : Point) (p : Lin Point) (B : Bil Point) :
    ContDiff ℝ 2 (test z p B) := by unfold test; fun_prop

lemma testDeriv (z : Point) (p : Lin Point) (B : Bil Point) (x : Point) :
    HasFDerivAt (test z p B) (p + slope B (x-z)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have he : Tendsto (fun v : Point => ‖B‖ * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using ((show Continuous (fun v : Point => ‖B‖ * ‖v‖) by fun_prop).tendsto 0)
  filter_upwards [he.eventually (gt_mem_nhds hε)] with v hv
  have hb := bilBound B v
  rw [sq,← mul_assoc] at hb
  have he' : test z p B (x+v) - test z p B x - (p + slope B (x-z)) v = B v v := by
    unfold test
    rw [show x+v-z = x-z+v by abel,map_add,quadAdd,add_apply]
    ring
  rw [he',Real.norm_eq_abs]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_of_lt hv) (norm_nonneg _))

lemma testFirst (z : Point) (p : Lin Point) (B : Bil Point) (i : Fin 3) :
    coordinateDerivative i (test z p B) z = p (axis i) := by
  unfold coordinateDerivative
  rw [(testDeriv z p B z).fderiv,sub_self,map_zero,add_zero]; rfl

lemma testSecond (z : Point) (p : Lin Point) (B : Bil Point) (i : Fin 3) :
    coordinateDerivative i (coordinateDerivative i (test z p B)) z = 2 * B (axis i) (axis i) := by
  have he : coordinateDerivative i (test z p B) =
      fun x => p (axis i) + (slope B).flip (axis i) x - (slope B).flip (axis i) z := by
    ext x
    unfold coordinateDerivative
    rw [(testDeriv z p B x).fderiv,add_apply,map_sub,
      sub_apply]
    change p (axis i) + ((slope B).flip (axis i) x - (slope B).flip (axis i) z) = _
    ring
  rw [he]
  have hd := ((((slope B).flip (axis i)).hasFDerivAt (x:=z)).const_add
    (p (axis i))).sub_const ((slope B).flip (axis i) z)
  unfold coordinateDerivative
  rw [hd.fderiv]
  change B (axis i) (axis i) + B (axis i) (axis i) = _
  ring

def accepts (z : Twin) (p : Lin Twin) : Prop :=
  (z.1 0 < z.1 2 ∨ p (left (axis 2)) < -1) ∧
  (z.2 0 < z.2 2 ∨ p (right (axis 2)) < 1)

def drift (b : HorizontalPoint → HorizontalPoint) (L : HorizontalPoint → ℝ)
    (z : Twin) (p : Lin Twin) : ℝ :=
  b (horizontal z.1) 0 * p (left (axis 0)) + b (horizontal z.1) 1 * p (left (axis 1)) +
    b (horizontal z.2) 0 * p (right (axis 0)) + b (horizontal z.2) 1 * p (right (axis 1)) +
    L (horizontal z.1) - L (horizontal z.2)

def tracePair (A : Bil Twin) : ℝ :=
  A (left (axis 0)) (left (axis 0)) + A (right (axis 0)) (right (axis 0)) +
  (A (left (axis 1)) (left (axis 1)) + A (right (axis 1)) (right (axis 1)))

def diagTrace (A : Bil Twin) : ℝ :=
  A (axis 0,axis 0) (axis 0,axis 0) + A (axis 1,axis 1) (axis 1,axis 1)

lemma testResidual (b : HorizontalPoint → HorizontalPoint) (L : HorizontalPoint → ℝ)
    (r : ℝ) (z : Point) (p : Lin Point) (B : Bil Point) :
    interiorResidual b L r (test z p B) z =
    r - (B (axis 0) (axis 0) + B (axis 1) (axis 1)) -
    (b (horizontal z) 0 * p (axis 0) + b (horizontal z) 1 * p (axis 1)) - L (horizontal z) := by
  unfold interiorResidual
  simp only [testFirst,testSecond,Fin.sum_univ_two]
  change r - 1/2 * (2 * B (axis 0) (axis 0) + 2 * B (axis 1) (axis 1)) -
    (b (horizontal z) 0 * p (axis 0) + b (horizontal z) 1 * p (axis 1)) - L (horizontal z) = _
  ring

lemma splitTests {u v : Point → ℝ} {b : HorizontalPoint → HorizontalPoint}
    {L : HorizontalPoint → ℝ} (hu : IsSubsolution b L u) (hv : IsSupersolution b L v)
    {z : Twin} (hz : z ∈ domain) {p : Lin Twin} (hp : accepts z p)
    {B : Bil Twin} (ht : ∀ᶠ t : Twin in 𝓝 0, z+t ∈ domain →
      gap u v (z+t) - gap u v z ≤ p t + B t t) :
    gap u v z ≤ drift b L z p + tracePair B := by
  let pl := p.comp left
  let pr := -(p.comp right)
  let Bl := B.bilinearComp left left
  let Br := -(B.bilinearComp right right)
  have hl : IsLocalMaxOn (fun x => u x - test z.1 pl Bl x) closedDomain z.1 := by
    have hd : Tendsto (fun x => left (x-z.1)) (𝓝[closedDomain] z.1) (𝓝 0) := by
      simpa only [sub_self,map_zero] using
        ((show Continuous (fun x => left (x-z.1)) by fun_prop).tendsto z.1).mono_left
          (nhdsWithin_le_nhds (s:=closedDomain))
    filter_upwards [hd.eventually ht,self_mem_nhdsWithin] with x h hx
    have he : z + left (x-z.1) = (x,z.2) := by ext <;> simp [left]
    rw [he] at h
    have hh := h ⟨hx,hz.2⟩
    change u x - test z.1 pl Bl x ≤ u z.1 - test z.1 pl Bl z.1
    simp only [test,pl,Bl,ContinuousLinearMap.comp_apply,ContinuousLinearMap.bilinearComp_apply,
      sub_self,map_zero]
    unfold gap at hh
    dsimp only at hh
    linarith
  have hr : IsLocalMinOn (fun x => v x - test z.2 pr Br x) closedDomain z.2 := by
    have hd : Tendsto (fun x => right (x-z.2)) (𝓝[closedDomain] z.2) (𝓝 0) := by
      simpa only [sub_self,map_zero] using
        ((show Continuous (fun x => right (x-z.2)) by fun_prop).tendsto z.2).mono_left
          (nhdsWithin_le_nhds (s:=closedDomain))
    filter_upwards [hd.eventually ht,self_mem_nhdsWithin] with x h hx
    have he : z + right (x-z.2) = (z.1,x) := by ext <;> simp [right]
    rw [he] at h
    have hh := h ⟨hz.1,hx⟩
    change v z.2 - test z.2 pr Br z.2 ≤ v x - test z.2 pr Br x
    simp only [test,pr,Br,ContinuousLinearMap.comp_apply,ContinuousLinearMap.bilinearComp_apply,
      neg_apply,sub_self,map_zero]
    unfold gap at hh
    dsimp only at hh
    linarith
  have hu' : interiorResidual b L (u z.1) (test z.1 pl Bl) z.1 ≤ 0 := by
    have h := hu.2 _ hz.1 _ (testRegular _ _ _).contDiffAt hl
    split_ifs at h with he
    · exact h
    apply (min_le_iff.mp h).resolve_right
    rw [boundaryResidual,testFirst]
    change ¬ -p (left (axis 2)) - 1 ≤ 0
    linarith [hp.1.resolve_left he]
  have hv' : 0 ≤ interiorResidual b L (v z.2) (test z.2 pr Br) z.2 := by
    have h := hv.2 _ hz.2 _ (testRegular _ _ _).contDiffAt hr
    split_ifs at h with he
    · exact h
    apply (le_max_iff.mp h).resolve_right
    rw [boundaryResidual,testFirst]
    change ¬ 0 ≤ -(-p (right (axis 2))) - 1
    linarith [hp.2.resolve_left he]
  rw [testResidual] at hu' hv'
  unfold gap drift tracePair
  simp only [pl,Bl,pr,Br,ContinuousLinearMap.comp_apply,ContinuousLinearMap.bilinearComp_apply,
    neg_apply] at hu' hv'
  linarith

lemma driftContinuous {b : HorizontalPoint → HorizontalPoint} {L : HorizontalPoint → ℝ}
    (hb : Continuous b) (hL : Continuous L) :
    Continuous (fun x : Twin × Lin Twin => drift b L x.1 x.2) := by
  have hh : Continuous horizontal := by unfold horizontal; fun_prop
  unfold drift
  fun_prop

lemma acceptsOpen : IsOpen {t : Twin × Lin Twin | accepts t.1 t.2} := by
  unfold accepts
  rw [Set.ofPred_and,Set.ofPred_or,Set.ofPred_or]
  apply IsOpen.inter <;> apply IsOpen.union <;> apply isOpen_lt <;> fun_prop

lemma Peak.traceJet (d : Peak Twin) (hs : d.Split)
    {z y : Twin} {p : Lin Twin} (ht : d.Ct z y p)
    {A : Bil Twin} {ε : ℝ} (he : 0 < ε)
    (hv : ∀ᶠ t : Twin in 𝓝 0, |rem2 d.W y p A t| ≤ ε * ‖t‖^2) :
    tracePair (d.jetQuad A ε) ≤ 3 * diagTrace d.H + 2*ε * tracePair d.Q := by
  have h (x : Point) : left x + right x = (x,x) := by ext <;> simp [left,right]
  have h₁ := d.jetTrace hs ht he hv (axis 0)
  have h₂ := d.jetTrace hs ht he hv (axis 1)
  rw [h] at h₁ h₂
  unfold tracePair diagTrace
  linarith

abbrev NearData := Twin × Twin × Lin Twin × ℝ

/-- The weak trace bound only needs a doubled maximum and a strictly
admissible first derivative. The boundary signs persist at the small tilts. -/
lemma weakTrace (d : Peak Twin) {u v : Point → ℝ}
    {b : HorizontalPoint → HorizontalPoint} {L : HorizontalPoint → ℝ}
    (hu : IsSubsolution b L u) (hv : IsSupersolution b L v)
    (hb : Continuous b) (hL : Continuous L)
    (hs : d.s = domain) (hq : d.Q = wide)
    (l : Lin Twin) (hf : ∀ z, d.F z = gap u v z - gap u v d.o - l (z-d.o))
    (ha : accepts d.o l) :
    gap u v d.o ≤ drift b L d.o l + 3 * diagTrace d.H := by
  have hsep : d.Split := by
    refine ⟨hs,hq,fun z w => ?_⟩
    simp only [hf,gap,map_sub]
    have hl : l (z.1,w.2) + l (w.1,z.2) = l z + l w := by
      rw [← map_add,← map_add]
      congr 1
      ext <;> simp [add_comm]
    linarith
  by_contra! hgap
  let g : NearData → Lin Twin := fun t => l + d.jetSlope t.2.2.1 t.2.1
  let U : Set NearData := {t | accepts t.1 (g t) ∧
    drift b L t.1 (g t) + 3 * diagTrace d.H + 2*t.2.2.2 * tracePair d.Q <
    gap u v d.o + l (t.1-d.o) - t.2.2.2}
  let a : NearData := (d.o,0,0,0)
  have hU : IsOpen U := by
    have hg : Continuous g := by unfold g Peak.jetSlope; fun_prop
    have hg' : Continuous (fun t : NearData => (t.1,g t)) := by fun_prop
    have hd : Continuous (fun t : NearData => drift b L t.1 (g t)) :=
      (driftContinuous hb hL).comp hg'
    unfold U
    rw [Set.ofPred_and]
    exact (acceptsOpen.preimage hg').inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hUa : a ∈ U := by
    have he : g a = l := by simp [g,a,Peak.jetSlope]
    change accepts d.o (g a) ∧ _
    simp only [he,ha,a,sub_self,map_zero,mul_zero,zero_mul,add_zero,sub_zero,true_and]
    exact hgap
  obtain ⟨δ,hδ,hδ'⟩ := Metric.isOpen_iff.mp hU a hUa
  let r := min (δ/4) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hrδ : 2*r < δ := by linarith [show r ≤ δ/4 from min_le_left _ _]
  obtain ⟨z,y,p,ht,hy,hz,hF,hp,A,hA⟩ := d.jet hr hr' hr
  let t : NearData := (z,y,p,r)
  have hzt : t ∈ ball a δ := by
    rw [mem_ball]
    change max (dist z d.o) (max (dist y 0) (max (dist p 0) (dist r 0))) < _
    rw [dist_eq_norm,dist_zero_right,dist_zero_right,dist_zero_right,Real.norm_of_nonneg hr.le]
    exact max_lt (by linarith) (max_lt (by linarith) (max_lt (by nlinarith) (by linarith)))
  obtain ⟨h₁,h₂⟩ := hδ' hzt
  have hmove : ∀ᶠ w : Twin in 𝓝 0, z+w ∈ domain →
      gap u v (z+w) - gap u v z ≤ g t w + d.jetQuad A r w w := by
    filter_upwards [d.jetMove ht hr hA] with w h hw
    rw [hs] at h
    specialize h hw
    rw [hf,hf,show z+w-d.o=z-d.o+w by abel,map_add] at h
    change _ ≤ (l + d.jetSlope p y) w + _
    rw [add_apply]
    linarith
  have hh := splitTests hu hv (z:=z) (p:=g t) (by rw [← hs];exact ht.1) h₁ hmove
  have hj := d.traceJet hsep ht hr hA
  rw [hf] at hF
  change drift b L z (g t) + 3 * diagTrace d.H + 2*r * tracePair d.Q <
    gap u v d.o + l (z-d.o) - r at h₂
  linarith

/-! ## The oblique penalty -/

def shear : Bil Point := mulB.bilinearComp (proj 0) (proj 0) +
  mulB.bilinearComp (proj 1) (proj 1) +
  mulB.bilinearComp (proj 2 - proj 0) (proj 2 - proj 0)
def q (x : Point) : ℝ := shear x x
def shifted (x : Point) := x - axis 2
def sep (z : Twin) : ℝ := q (z.1-z.2)
def sizeP (z : Twin) : ℝ := 1 + q (shifted z.1) + q (shifted z.2)
def vertical (z : Twin) : ℝ := z.1 2 - z.2 2

lemma shear_apply (x y : Point) :
    shear x y = x 0 * y 0 + x 1 * y 1 + (x 2-x 0) * (y 2-y 0) := rfl
lemma q_apply (x : Point) : q x = (x 0)^2 + (x 1)^2 + (x 2 - x 0)^2 := by
  rw [q,shear_apply]; ring
lemma q_nn (x : Point) : 0 ≤ q x := by rw [q_apply]; positivity
lemma sep_nn (z : Twin) : 0 ≤ sep z := q_nn _
lemma one_size (z : Twin) : 1 ≤ sizeP z := by
  unfold sizeP; linarith [q_nn (shifted z.1), q_nn (shifted z.2)]
lemma q_lo (x : Point) : ‖x‖^2 ≤ 2 * q x := by
  refine normSqLE (mul_nonneg (by norm_num) (q_nn x)) ?_
  intro i
  rw [q_apply]; fin_cases i <;> simp <;>
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2 - x 0),sq_nonneg (x 2-2*x 0)]

lemma projected (x : Point) : ‖horizontal x‖^2 ≤ q x := by
  have h : ‖horizontal x‖ ≤ Real.sqrt (q x) := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [q_apply]
    fin_cases i
    · change x 0 ^ 2 ≤ _; linarith [sq_nonneg (x 1),sq_nonneg (x 2-x 0)]
    · change x 1 ^ 2 ≤ _; linarith [sq_nonneg (x 0),sq_nonneg (x 2-x 0)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Real.sq_sqrt (q_nn x)).le

lemma sep_vertical (z : Twin) : vertical z ^ 2 ≤ 2 * sep z := by
  have ha := norm_le_pi_norm (z.1-z.2) 2
  rw [Real.norm_eq_abs] at ha
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hh
  exact hh.trans (q_lo _)

lemma sep_zero (z : Twin) (hz : sep z = 0) : z.1 = z.2 := by
  have hh := q_lo (z.1-z.2)
  change q (z.1-z.2) = 0 at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

lemma size_lo (z : Twin) : ‖z‖^2 ≤ 4 * sizeP z := by
  have h (x : Point) : ‖x‖^2 ≤ 2 + 4 * q (shifted x) := by
    have hn : ‖axis 2‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonempty]
      intro i; fin_cases i <;> simp [axis]
    have h1 := norm_add_le (shifted x) (axis 2)
    rw [shifted,sub_add_cancel] at h1
    have hs : ‖x‖ ≤ ‖shifted x‖ + 1 := by
      unfold shifted; linarith
    have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
    nlinarith [q_lo (shifted x),sq_nonneg (‖shifted x‖ - 1)]
  change max ‖z.1‖ ‖z.2‖ ^ 2 ≤ _
  unfold sizeP
  rcases le_total ‖z.1‖ ‖z.2‖ with hz | hz
  · rw [max_eq_right hz]; linarith [h z.2,q_nn (shifted z.1)]
  · rw [max_eq_left hz]; linarith [h z.1,q_nn (shifted z.2)]

def cost (a β : ℝ) (z : Twin) : ℝ := a * sep z + β * sizeP z - vertical z
def objective (u v : Point → ℝ) (a β : ℝ) (z : Twin) := gap u v z - cost a β z
def quadratic (a β : ℝ) : Bil Twin :=
  a • shear.bilinearComp (fstL-sndL) (fstL-sndL) +
  β • (shear.bilinearComp fstL fstL + shear.bilinearComp sndL sndL)
def linearP (a β : ℝ) (z : Twin) : Lin Twin :=
  a • (slope shear (z.1-z.2)).comp (fstL-sndL) +
  β • ((slope shear (shifted z.1)).comp fstL + (slope shear (shifted z.2)).comp sndL) -
  (proj 2).comp (fstL-sndL)

lemma quadratic_apply (a β : ℝ) (z : Twin) :
    quadratic a β z z = a * sep z + β * (q z.1 + q z.2) := rfl

lemma linearP_apply (a β : ℝ) (z w : Twin) :
    linearP a β z w = a * slope shear (z.1-z.2) (w.1-w.2) +
    β * (slope shear (shifted z.1) w.1 + slope shear (shifted z.2) w.2) - vertical w := rfl

lemma quadratic_lo {a β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ β) (z : Twin) :
    β/2 * ‖z‖^2 ≤ quadratic a β z z := by
  rw [quadratic_apply]
  have hh : ‖z‖^2 ≤ 2 * (q z.1 + q z.2) := by
    change max ‖z.1‖ ‖z.2‖ ^ 2 ≤ _
    rcases le_total ‖z.1‖ ‖z.2‖ with h|h
    · rw [max_eq_right h]; linarith [q_lo z.2,q_nn z.1]
    · rw [max_eq_left h]; linarith [q_lo z.1,q_nn z.2]
  linarith [mul_le_mul_of_nonneg_left hh hb,mul_nonneg ha (sep_nn z)]

lemma costExpansion (a β : ℝ) (z h : Twin) :
    cost a β (z+h) = cost a β z + linearP a β z h + quadratic a β h h := by
  rw [quadratic_apply,linearP_apply]
  simp only [cost,sep,sizeP,vertical,shifted,q,Prod.fst_add,Prod.snd_add,
    Pi.add_apply,show z.1+h.1-(z.2+h.2)=(z.1-z.2)+(h.1-h.2) by abel,
    show z.1+h.1-axis 2=(z.1-axis 2)+h.1 by abel,
    show z.2+h.2-axis 2=(z.2-axis 2)+h.2 by abel]
  rw [quadAdd shear,quadAdd shear,quadAdd shear]
  ring

lemma diagQuadratic (a β : ℝ) : diagTrace (quadratic a β) = 6 * β := by
  simp [diagTrace,quadratic_apply,sep,q_apply,axis]
  ring

lemma oblique {a β : ℝ} (ha : 0 ≤ a) (hb : 0 < β) {z : Twin} (hz : z ∈ domain) :
    accepts z (linearP a β z) := by
  have hl : z.1 0 ≤ z.1 2 := hz.1
  have hr : z.2 0 ≤ z.2 2 := hz.2
  constructor
  · rcases hl.eq_or_lt with he|he
    · right
      simp [linearP_apply,left,slope_apply,shear_apply,vertical,shifted,axis]
      rw [he]
      nlinarith
    · exact .inl he
  · rcases hr.eq_or_lt with he|he
    · right
      simp [linearP_apply,right,slope_apply,shear_apply,vertical,shifted,axis]
      rw [he]
      nlinarith
    · exact .inl he

lemma peakIneq {u v : Point → ℝ}
    {b : HorizontalPoint → HorizontalPoint} {L : HorizontalPoint → ℝ}
    (hu : IsSubsolution b L u) (hv : IsSupersolution b L v)
    (hb : Continuous b) (hL : Continuous L)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) {z : Twin} (hz : z ∈ domain)
    (hm : ∀ w ∈ domain, objective u v a β w ≤ objective u v a β z) :
    gap u v z ≤ drift b L z (linearP a β z) + 18*β := by
  let l := linearP a β z
  let F := fun w => gap u v w - gap u v z - l (w-z)
  have huF : UpperSemicontinuousOn F domain := by
    have ht : Continuous (fun w => -gap u v z - l (w-z)) := by fun_prop
    have he : F = fun w => gap u v w + (-gap u v z - l (w-z)) := by ext; unfold F; ring
    rw [he]
    exact (gap_usc hu.1 hv.1).add ht.continuousOn.upperSemicontinuousOn
  have hf : ∀ w ∈ domain, F w ≤ quadratic a β (w-z) (w-z) := by
    intro w hw
    have hh := hm w hw
    have he := costExpansion a β z (w-z)
    rw [add_sub_cancel] at he
    unfold objective at hh
    unfold F l
    linarith
  let d : Peak Twin := ⟨domain,domain_closed,z,hz,F,huF,by simp [F],
    quadratic a β, β/2, by positivity,quadratic_lo ha hβ.le,hf,wide,wide_lo⟩
  have hh := weakTrace d hu hv hb hL rfl rfl l (fun _ => rfl) (oblique ha hβ hz)
  change gap u v z ≤ drift b L z (linearP a β z) + 3 * diagTrace (quadratic a β) at hh
  rw [diagQuadratic] at hh
  linarith

lemma objective_usc {u v : Point → ℝ}
    (hu : UpperSemicontinuousOn u closedDomain) (hv : LowerSemicontinuousOn v closedDomain)
    (a β : ℝ) : UpperSemicontinuousOn (objective u v a β) domain := by
  have hc : Continuous (fun z => -cost a β z) := by
    unfold cost sep sizeP q shifted vertical; fun_prop
  exact (gap_usc hu hv).add hc.continuousOn.upperSemicontinuousOn

lemma objectiveBound {u v : Point → ℝ} {a β C : ℝ} (ha : 1 ≤ a)
    (_hb : 0 < β) {z : Twin} (hg : gap u v z ≤ C) :
    objective u v a β z + β * sizeP z ≤ C+1 := by
  unfold objective cost
  nlinarith [sep_vertical z,sep_nn z,sq_nonneg (vertical z-1)]

lemma levelBound {u v : Point → ℝ} {a β C t : ℝ} (ha : 1 ≤ a)
    (hb : 0 < β) {z : Twin} (hg : gap u v z ≤ C) (ht : t ≤ objective u v a β z) :
    ‖z‖ ≤ Real.sqrt (4 * (C+1-t)/β) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hb]
  linarith [objectiveBound ha hb hg,mul_le_mul_of_nonneg_left (size_lo z) hb.le]

lemma objectiveMax {u v : Point → ℝ}
    (hu : UpperSemicontinuousOn u closedDomain) (hv : LowerSemicontinuousOn v closedDomain)
    {a β C : ℝ} (ha : 1 ≤ a) (hb : 0 < β) (hg : ∀ z ∈ domain, gap u v z ≤ C) :
    ∃ z ∈ domain, ∀ w ∈ domain, objective u v a β w ≤ objective u v a β z :=
  uscMax domain_closed (objective_usc hu hv a β) 0
    (show (0 : Twin) ∈ domain by constructor <;> exact (le_refl (0 : ℝ)))
    (Real.sqrt (4 * (C+1-objective u v a β 0)/β))
    (fun z hz ht => levelBound ha hb (hg z hz) ht)

/-- At fixed localization parameter, an arbitrarily strong separation penalty
makes the maximum no larger than any strict upper bound on the diagonal. -/
lemma diagonalLimit {u v : Point → ℝ}
    (hu : UpperSemicontinuousOn u closedDomain) (hv : LowerSemicontinuousOn v closedDomain)
    {β C S : ℝ} (hb : 0 < β) (hg : ∀ z ∈ domain, gap u v z ≤ C)
    (hS : ∀ x ∈ closedDomain, gap u v (x,x) < S) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ z ∈ domain, objective u v a β z ≤ S := by
  let K := domain ∩ (objective u v 1 β) ⁻¹' Ici S
  have hc : IsCompact K := by
    obtain ⟨s,hs,hs'⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp
      (objective_usc hu hv 1 β) S
    have hk : IsClosed K := by unfold K; rw [hs']; exact domain_closed.inter hs
    rw [isCompact_iff_isClosed_bounded]
    exact ⟨hk, isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (4 * (C+1-S)/β),fun z hz => levelBound le_rfl hb (hg z hz.1) hz.2⟩⟩
  by_cases hn : K.Nonempty
  · obtain ⟨m,hm,hmin⟩ := hc.exists_isMinOn hn
      (show ContinuousOn sep K by unfold sep q; fun_prop)
    have hm' : 0 < sep m := by
      by_contra! hh
      have he := sep_zero m (le_antisymm hh (sep_nn m))
      have h₀ := hS m.1 hm.1.1
      rw [show (m.1,m.1) = m by exact Prod.ext rfl he] at h₀
      have h₁ : S ≤ objective u v 1 β m := hm.2
      unfold objective cost vertical at h₁
      rw [← he] at h₁
      nlinarith [sep_nn m,one_size m]
    obtain ⟨b,hb'⟩ := exists_gt (max 0 ((C+1-S)/sep m))
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb'
    refine ⟨1+b,by linarith,fun z hz => ?_⟩
    by_cases h : S ≤ objective u v 1 β z
    · have h₃ := mul_le_mul_of_nonneg_left (hmin (show z ∈ K from ⟨hz,h⟩)) h₁.le
      have h₄ := (div_lt_iff₀ hm').mp h₂
      have h₅ := objectiveBound le_rfl hb (hg z hz)
      change objective u v 1 β z + β * sizeP z ≤ C+1 at h₅
      unfold objective cost at *
      nlinarith [one_size z]
    · unfold objective cost at *
      nlinarith [mul_nonneg h₁.le (sep_nn z)]
  · refine ⟨1,le_rfl,fun z hz => le_of_not_ge (fun h => hn ⟨z,hz,h⟩)⟩

/-! ## Quantitative drift bounds -/

def wind (x : Point) (t : HorizontalPoint) : ℝ :=
    (2*x 0 - x 2)*t 0 + x 1*t 1

lemma expandDrift (b : HorizontalPoint → HorizontalPoint) (L : HorizontalPoint → ℝ)
    (z : Twin) (a β : ℝ) :
    drift b L z (linearP a β z) =
       2*a * wind (z.1-z.2) (b (horizontal z.1)-b (horizontal z.2)) +
       2*β * (wind (shifted z.1) (b (horizontal z.1)) +
              wind (shifted z.2) (b (horizontal z.2))) +
       (L (horizontal z.1)-L (horizontal z.2)) := by
  simp [drift,linearP_apply,slope_apply,shear_apply,left,right,axis,vertical,wind]
  ring

lemma wind_bound {x : Point} {t : HorizontalPoint} {R K : ℝ}
    (hK : 1 ≤ K) (hR : q x ≤ R) (ht : ‖t‖^2 ≤ 2*K*R) : wind x t ≤ 4*K*R := by
  have h0 (i : Fin 2) : (t i)^2 ≤ ‖t‖^2 := by
    have h := norm_le_pi_norm t i
    rw [Real.norm_eq_abs] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h1 : (2*x 0-x 2)^2 + (x 1)^2 ≤ 2 * q x := by
    rw [q_apply]; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 : R ≤ K*R := le_mul_of_one_le_left ((q_nn x).trans hR) hK
  unfold wind
  nlinarith [h0 0,h0 1,sq_nonneg (2*x 0-x 2-t 0),sq_nonneg (x 1-t 1),q_nn x]

lemma lipSq {E : Type} [NormedAddCommGroup E] {f : HorizontalPoint → E}
    {k : ℝ≥0} (hf : LipschitzWith k f) {K : ℝ} (hk : (k:ℝ)^2 ≤ K)
    (x y : Point) :
    ‖f (horizontal x) - f (horizontal y)‖^2 ≤ K * q (x-y) := by
  have h := hf.dist_le_mul (horizontal x) (horizontal y)
  rw [dist_eq_norm,dist_eq_norm] at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul hk (projected (x-y)) (sq_nonneg _) ((sq_nonneg _).trans hk))

lemma fieldSq {b : HorizontalPoint → HorizontalPoint} {k : ℝ≥0}
    (hb : LipschitzWith k b) {K : ℝ} (hk : (k:ℝ)^2 ≤ K)
    (hk' : ‖b 0‖^2 ≤ K) (x : Point) :
    ‖b (horizontal x)‖^2 ≤ 2*K*(1+q (shifted x)) := by
  have hh := lipSq hb hk (shifted x) 0
  have hs : horizontal (shifted x) = horizontal x := by
    ext i; fin_cases i <;> simp [horizontal,shifted,axis]
  rw [hs,show horizontal 0 = 0 by rfl,sub_zero] at hh
  have h := norm_add_le (b (horizontal x)-b 0) (b 0)
  rw [sub_add_cancel] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖b (horizontal x)-b 0‖ - ‖b 0‖)]

lemma boundDrift {b : HorizontalPoint → HorizontalPoint} {k : ℝ≥0}
    (hb : LipschitzWith k b) (L : HorizontalPoint → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (hk : (k:ℝ)^2 ≤ K) (hk' : ‖b 0‖^2 ≤ K)
    {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 ≤ β) (z : Twin) :
    drift b L z (linearP a β z) ≤ 8*K*(a*sep z) + 16*K*(β*sizeP z)
        + (L (horizontal z.1) - L (horizontal z.2)) := by
  have h₁ : wind (z.1-z.2) (b (horizontal z.1)-b (horizontal z.2)) ≤ 4*K*sep z :=
    wind_bound hK (le_refl (sep z)) (by
      have hd := lipSq hb hk z.1 z.2
      change _ ≤ K*sep z at hd
      nlinarith [sep_nn z])
  have h₂ (x : Point) : wind (shifted x) (b (horizontal x)) ≤ 4*K*(1+q (shifted x)) :=
    wind_bound hK (by linarith) (fieldSq hb hk hk' x)
  have h₃ : wind (shifted z.1) (b (horizontal z.1)) +
      wind (shifted z.2) (b (horizontal z.2)) ≤ 8*K * sizeP z := by
    unfold sizeP
    nlinarith [h₂ z.1,h₂ z.2,q_nn (shifted z.1),q_nn (shifted z.2)]
  rw [expandDrift]
  linarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₃ hβ]

/-- Quantitative form of the last two-parameter contradiction.  Doubling both
penalties bounds their total value; no choice of convergent maximizers is needed. -/
lemma contradictionAt {u v : Point → ℝ}
    {b : HorizontalPoint → HorizontalPoint} {L : HorizontalPoint → ℝ}
    {k l : ℝ≥0} (hb : LipschitzWith k b) (hL : LipschitzWith l L)
    (hu : IsSubsolution b L u) (hv : IsSupersolution b L v)
    {K : ℝ} (hK : 1 ≤ K) (hk : (k:ℝ)^2 ≤ K) (hl : (l:ℝ)^2 ≤ K) (hk' : ‖b 0‖^2 ≤ K)
    {a β S r : ℝ} (ha : 1 ≤ a) (hβ : 0 < β) (hS : 0 < S) (hr : 0 < r)
    (hr₁ : r * (1024*K) ≤ S) (hr₂ : r * (256*K) ≤ S^2)
    {z : Twin} (hz : z ∈ domain)
    (hm : ∀ w ∈ domain, objective u v (2*a) β w ≤ objective u v (2*a) β z)
    (h₁ : objective u v a (β/2) z ≤ S+r)
    (h₂ : S-2*r < objective u v (2*a) β z) : False := by
  have hK₀ : 0 ≤ K := by linarith
  have ha' : 0 ≤ 2*a := by linarith
  have hupp := peakIneq hu hv hb.continuous hL.continuous ha' hβ hz hm
  have hdr := boundDrift hb L hK hk hk' ha' hβ.le z
  unfold objective cost at h₁ h₂
  have htotal : 2*a*sep z + β*sizeP z ≤ 6*r := by linarith
  have hs : 0 ≤ 2*a*sep z := mul_nonneg ha' (sep_nn z)
  have ht : β ≤ β*sizeP z := le_mul_of_one_le_right hβ.le (one_size z)
  have hsep : sep z ≤ 3*r := by nlinarith [sep_nn z]
  have hsep' : 256*(K*sep z) ≤ 3*S^2 := by
    linarith [mul_le_mul_of_nonneg_left hsep hK₀]
  have hvert : vertical z ≤ S/4 := by
    have h : sep z ≤ K * sep z := le_mul_of_one_le_left (sep_nn z) hK
    nlinarith [sep_vertical z]
  have hdiff : L (horizontal z.1) - L (horizontal z.2) ≤ S/4 := by
    have h := lipSq hL hl z.1 z.2
    rw [Real.norm_eq_abs,sq_abs] at h
    change _ ≤ K * sep z at h
    nlinarith
  have ht₁ := mul_le_mul_of_nonneg_left htotal hK₀
  have ht₂ := mul_nonneg hK₀ hs
  have ht₃ : β ≤ K * (β * sizeP z) :=
    ht.trans (le_mul_of_one_le_left (hβ.le.trans ht) hK)
  have hr₃ : r ≤ r*K := le_mul_of_one_le_right hr.le hK
  linarith

lemma comparison {u v : Point → ℝ}
    {b : HorizontalPoint → HorizontalPoint} {L : HorizontalPoint → ℝ}
    {k l : ℝ≥0} (hb : LipschitzWith k b) (hL : LipschitzWith l L)
    {C : ℝ} (hC : ∀ z ∈ closedDomain, |u z| ≤ C ∧ |v z| ≤ C)
    (hu : IsSubsolution b L u) (hv : IsSupersolution b L v)
    (x : Point) (hx : x ∈ closedDomain) : u x ≤ v x := by
  by_contra! hbad
  let T := (fun w => gap u v (w,w)) '' closedDomain
  let S := sSup T
  have hg : ∀ z ∈ domain, gap u v z ≤ 2*C := by
    intro z hz
    unfold gap
    linarith [(abs_le.mp (hC z.1 hz.1).1).2,(abs_le.mp (hC z.2 hz.2).2).1]
  have hbdd : BddAbove T := by
    refine ⟨2*C,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hg (w,w) ⟨hw,hw⟩
  have hsup (w : Point) (hw : w ∈ closedDomain) : gap u v (w,w) ≤ S :=
    le_csSup hbdd (show gap u v (w,w) ∈ T from ⟨w,hw,rfl⟩)
  have hS : 0 < S := (sub_pos.mpr hbad).trans_le (hsup x hx)
  let K : ℝ := 1 + (k:ℝ)^2 + (l:ℝ)^2 + ‖b 0‖^2
  have hK : 1 ≤ K := by unfold K; nlinarith
  have hK' : 0 < K := by linarith
  let r := min (S/(1024*K)) (S^2/(256*K))
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r * (1024*K) ≤ S := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hr₂ : r * (256*K) ≤ S^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hne : T.Nonempty := ⟨gap u v (x,x),x,hx,rfl⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := exists_lt_of_lt_csSup hne (show S-r < S by linarith)
  let β := r / sizeP (w,w)
  have hsize : 0 < sizeP (w,w) := by linarith [one_size (w,w)]
  have hβ : 0 < β := by unfold β; positivity
  have hβ' : β * sizeP (w,w) = r := div_mul_cancel₀ _ hsize.ne'
  obtain ⟨a,ha,hh⟩ := diagonalLimit hu.1 hv.1 (half_pos hβ) hg
    (S:=S+r) (fun y hy => (hsup y hy).trans_lt (by linarith))
  obtain ⟨z,hz,hm⟩ := objectiveMax hu.1 hv.1 (show 1 ≤ 2*a by linarith) hβ hg
  have hlow : S - 2*r < objective u v (2*a) β z := by
    apply lt_of_lt_of_le _ (hm (w,w) ⟨hw,hw⟩)
    have he : sep (w,w) = 0 := by simp [sep,q]
    have he' : vertical (w,w) = 0 := sub_self _
    unfold objective cost
    rw [he,he',hβ']
    linarith
  exact contradictionAt hb hL hu hv hK (by unfold K; nlinarith) (by unfold K; nlinarith)
    (by unfold K; nlinarith) ha hβ hS hr hr₁ hr₂ hz hm (hh z hz) hlow

end Comparison480636

theorem OMA.solution : type_of% @OMA.S_mo_480636.main := by
  rintro b L u v ⟨k,hk⟩ ⟨l,hl⟩ ⟨C,hC⟩ hu hv x hx
  exact Comparison480636.comparison hk hl hC hu hv x hx
