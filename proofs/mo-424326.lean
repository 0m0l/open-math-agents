import OMAStatements.S_mo_424326
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_424326
open Set Filter
open scoped Topology

noncomputable section

private abbrev Plane := Space 1

private def point (a b : ℝ) : Plane := (fun _ => a, b)

private def gauge (p : Plane) : ℝ := |p.1 0| + |p.2|

private def diamond : Set Plane := {p | gauge p < 1}

private lemma gauge_continuous : Continuous gauge := by
  unfold gauge
  fun_prop

private lemma diamond_open : IsOpen diamond :=
  isOpen_lt gauge_continuous continuous_const

private lemma gauge_frontier {p : Plane} (hp : p ∈ frontier diamond) : gauge p = 1 := by
  rw [diamond_open.frontier_eq] at hp
  have h₁ : gauge p ≤ 1 :=
    closure_minimal (fun _ hq => le_of_lt hq)
      (isClosed_le gauge_continuous continuous_const) hp.1
  exact le_antisymm h₁ (le_of_not_gt hp.2)

private lemma diamond_convex : Convex ℝ diamond := by
  intro p hp q hq a b ha hb hab
  change gauge p < 1 at hp
  change gauge q < 1 at hq
  change |a * p.1 0 + b * q.1 0| + |a * p.2 + b * q.2| < 1
  calc
    _ ≤ a * gauge p + b * gauge q := by
      have h₁ := abs_add_le (a * p.1 0) (b * q.1 0)
      have h₂ := abs_add_le (a * p.2) (b * q.2)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h₁ h₂
      unfold gauge
      linarith
    _ = 1 - (a * (1 - gauge p) + b * (1 - gauge q)) := by linarith
    _ < 1 := by
      have hpos : 0 < a ∨ 0 < b := by
        by_contra! h
        linarith [h.1, h.2]
      rcases hpos with h | h
      · linarith [mul_pos h (sub_pos.mpr hp), mul_nonneg hb (sub_nonneg.mpr hq.le)]
      · linarith [mul_nonneg ha (sub_nonneg.mpr hp.le), mul_pos h (sub_pos.mpr hq)]

private lemma diamond_bounded : Bornology.IsBounded diamond := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  intro p hp
  change |p.1 0| + |p.2| < 1 at hp
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, Real.norm_eq_abs]
    linarith [abs_nonneg p.2]
  · rw [Real.norm_eq_abs]
    linarith [abs_nonneg (p.1 0)]

private def swapAxesLinear : Plane ≃ₗ[ℝ] Plane :=
  let e : Plane ≃ₗ[ℝ] ℝ × ℝ :=
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr (LinearEquiv.refl ℝ ℝ)
  e.trans ((LinearEquiv.prodComm ℝ ℝ ℝ).trans e.symm)

private def swapAxes : Plane ≃L[ℝ] Plane where
  toLinearEquiv := swapAxesLinear
  continuous_toFun := by
    change Continuous (fun p : Plane => point p.2 (p.1 0))
    unfold point
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : Plane => point p.2 (p.1 0))
    unfold point
    fun_prop

private def flipVertical : Plane ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.refl ℝ (Fin 1 → ℝ)).prodCongr
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv

private lemma swap_first (p : Plane) : (swapAxes p).1 0 = p.2 := rfl

private lemma swap_second (p : Plane) : (swapAxes p).2 = p.1 0 := rfl

private lemma flip_first (p : Plane) : (flipVertical p).1 0 = p.1 0 := rfl

private lemma flip_second (p : Plane) : (flipVertical p).2 = -p.2 := rfl

private lemma gauge_swap (p : Plane) : gauge (swapAxes p) = gauge p := by
  simp [gauge, swap_first, swap_second, add_comm]

private lemma gauge_flip (p : Plane) : gauge (flipVertical p) = gauge p := by
  simp [gauge, flip_first, flip_second]

private lemma orient_chart {p : Plane} (hp : gauge p = 1) :
    ∃ e : Plane ≃L[ℝ] Plane, (∀ q, gauge (e q) = gauge q) ∧ 0 < (e p).2 := by
  rcases lt_trichotomy 0 p.2 with h | h | h
  · exact ⟨ContinuousLinearEquiv.refl ℝ Plane, fun _ => rfl, h⟩
  · have hnone : p.1 0 ≠ 0 := by
      intro hzero
      simp [gauge, ← h, hzero] at hp
    rcases lt_or_gt_of_ne hnone with hneg | hpos
    · refine ⟨swapAxes.trans flipVertical, fun q => ?_, ?_⟩
      · change gauge (flipVertical (swapAxes q)) = _
        rw [gauge_flip, gauge_swap]
      · change 0 < (flipVertical (swapAxes p)).2
        rw [flip_second, swap_second]
        linarith
    · exact ⟨swapAxes, gauge_swap, by simpa only [swap_second] using hpos⟩
  · exact ⟨flipVertical, gauge_flip, by rw [flip_second]; linarith⟩

private def roof (a : Fin 1 → ℝ) : ℝ := 1 - |a 0|

private lemma roof_lipschitz : LipschitzWith 1 roof := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simp only [NNReal.coe_one, one_mul]
  rw [Real.dist_eq]
  have h : (1 - |a 0|) - (1 - |b 0|) = -(|a 0| - |b 0|) := by ring
  rw [roof, roof, h, abs_neg]
  calc
    _ ≤ |a 0 - b 0| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ dist a b := by
      rw [dist_eq_norm]
      exact norm_le_pi_norm (a - b) 0

private lemma diamond_lipschitz : IsBoundedLipschitzDomain diamond := by
  refine ⟨diamond_open, ⟨⟨point 0 0, by norm_num [diamond, gauge, point]⟩,
    diamond_convex.isPreconnected⟩, diamond_bounded, ?_⟩
  intro p hp
  have hg := gauge_frontier hp
  obtain ⟨e, he, hepos⟩ := orient_chart hg
  refine ⟨e, {q | 0 < (e q).2}, univ, roof, 1,
    ⟨isOpen_lt continuous_const (continuous_snd.comp e.continuous), hepos, isOpen_univ,
      fun _ _ => mem_univ _, ?_, ?_⟩, roof_lipschitz.lipschitzOnWith⟩
  · have h := he p
    rw [hg, gauge, abs_of_pos hepos] at h
    change (e p).2 = 1 - |(e p).1 0|
    linarith
  · intro q hq
    change 0 < (e q).2 at hq
    change gauge q < 1 ↔ (e q).2 < 1 - |(e q).1 0|
    rw [← he q, gauge, abs_of_pos hq]
    constructor <;> intro h <;> linarith

private def quadrant : Set Plane := {p | 0 < p.1 0 ∧ 0 < p.2}

private def patch : Set Plane := frontier diamond ∩ quadrant

private def normal (_ : Plane) : Plane := point 1 1

private lemma quadrant_open : IsOpen quadrant :=
  (isOpen_lt continuous_const (by fun_prop : Continuous fun p : Plane => p.1 0)).inter
    (isOpen_lt continuous_const continuous_snd)

private lemma patch_nonempty : patch.Nonempty := by
  let p := point (1 / 2) (1 / 2)
  have hp : gauge p = 1 := by norm_num [p, point, gauge, abs_of_nonneg]
  refine ⟨p, ?_, by norm_num [p, point, quadrant]⟩
  rw [diamond_open.frontier_eq]
  refine ⟨?_, show ¬ gauge p < 1 by rw [hp]; exact lt_irrefl _⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 4)
  have hd : 0 < δ := lt_min (by linarith) (by norm_num)
  have hd₁ : δ ≤ ε / 2 := min_le_left _ _
  have hd₂ : δ ≤ 1 / 4 := min_le_right _ _
  refine ⟨point (1 / 2 - δ) (1 / 2), ?_, ?_⟩
  · change |1 / 2 - δ| + |(1 / 2 : ℝ)| < 1
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 / 2 - δ),
      abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith
  · rw [dist_eq_norm, Prod.norm_def, max_lt_iff]
    constructor
    · have h := (pi_norm_le_iff_of_nonneg (show 0 ≤ δ from hd.le)).mpr
        (fun i : Fin 1 => show ‖(1 / 2 : ℝ) - (1 / 2 - δ)‖ ≤ δ by
          rw [Real.norm_eq_abs, show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hd])
      exact lt_of_le_of_lt h (by linarith)
    · simpa [p, point] using hε

private lemma patch_smooth : IsC2BoundaryPatch diamond patch normal := by
  refine ⟨patch_nonempty, ⟨quadrant, quadrant_open, rfl⟩, ?_⟩
  intro p hp
  have hpg := gauge_frontier hp.1
  have hpq := hp.2
  change 0 < p.1 0 ∧ 0 < p.2 at hpq
  refine ⟨ContinuousLinearEquiv.refl ℝ Plane, quadrant, univ, fun a => 1 - a 0,
    ⟨quadrant_open, hp.2, isOpen_univ, fun _ _ => mem_univ _, ?_, ?_⟩, ?_, ?_, ?_⟩
  · change p.2 = 1 - p.1 0
    rw [gauge, abs_of_pos hpq.1, abs_of_pos hpq.2] at hpg
    linarith
  · intro q hq
    change 0 < q.1 0 ∧ 0 < q.2 at hq
    change gauge q < 1 ↔ q.2 < 1 - q.1 0
    rw [gauge, abs_of_pos hq.1, abs_of_pos hq.2]
    constructor <;> intro h <;> linarith
  · exact (show ContDiff ℝ 2 (fun a : Fin 1 → ℝ => 1 - a 0) by fun_prop).contDiffOn
  · intro v
    let eval : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have h : HasFDerivAt (fun a : Fin 1 → ℝ => 1 - a 0) (-eval) p.1 :=
      (eval.hasFDerivAt (x := p.1)).const_sub 1
    change dot (normal p) (v, (fderiv ℝ (fun a : Fin 1 → ℝ => 1 - a 0) p.1) v) = 0
    rw [h.fderiv]
    simp [dot, normal, point, eval]
  · change 0 < dot (point 1 1) (0, 1)
    norm_num [dot, point, Fin.sum_univ_one]

/-- The flat extension of exp(-1/s)/s through s = 0. -/
private def glued (s : ℝ) : ℝ := s⁻¹ * expNegInvGlue s

private lemma glued_smooth {m : ℕ∞} : ContDiff ℝ m glued := by
  change ContDiff ℝ m (fun x : ℝ => x⁻¹ * expNegInvGlue x)
  simpa only [Polynomial.eval_X] using
    (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := m) (Polynomial.X : Polynomial ℝ))

private lemma glued_hasDerivAt_zero {s : ℝ} (hs : s ≤ 0) : HasDerivAt glued 0 s := by
  change HasDerivAt (fun x : ℝ => x⁻¹ * expNegInvGlue x) 0 s
  simpa only [Polynomial.eval_X, expNegInvGlue.zero_of_nonpos hs, mul_zero] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X : Polynomial ℝ) s

private def profile (A s : ℝ) : ℝ := glued (s / A) / A

private lemma profile_zero {A s : ℝ} (hA : 0 < A) (hs : s ≤ 0) : profile A s = 0 := by
  simp [profile, glued, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hA.le)]

private lemma profile_eq {A s : ℝ} (hA : 0 < A) (hs : 0 < s) :
    profile A s = s⁻¹ * Real.exp (-A * s⁻¹) := by
  unfold profile glued
  rw [expNegInvGlue, if_neg (not_le.mpr (div_pos hs hA)), inv_div]
  rw [show -(A / s) = -A * s⁻¹ by ring]
  field_simp [hA.ne', hs.ne']

/-- A globally positive smooth function equal to one quarter of the squared distance
to the exterior source (3, 0) on the half-plane containing the closed domain. -/
private def radius (p : Plane) : ℝ :=
  ((p.1 0 - 3)^2 + p.2^2) / 4 + expNegInvGlue (p.1 0 - 2)

private lemma radius_pos (p : Plane) : 0 < radius p := by
  unfold radius
  by_cases h : p.1 0 = 3
  · rw [h]
    exact add_pos_of_nonneg_of_pos (by positivity) (expNegInvGlue.pos_of_pos (by norm_num))
  · exact add_pos_of_pos_of_nonneg
      (div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _))
        (by norm_num)) (expNegInvGlue.nonneg _)

/-- The planar heat kernel started at time 3, extended by zero at earlier times. -/
private def heated (p : Plane) (t : ℝ) : ℝ := profile (radius p) (t - 3)

private lemma heated_smooth {m : ℕ∞} :
    ContDiff ℝ m (Function.uncurry heated) := by
  have hRad : ContDiff ℝ m (fun z : Plane × ℝ => radius z.1) := by
    unfold radius
    fun_prop
  have hTime : ContDiff ℝ m (fun z : Plane × ℝ => z.2 - 3) := by fun_prop
  have hne (z : Plane × ℝ) : radius z.1 ≠ 0 := (radius_pos _).ne'
  exact (glued_smooth.comp (hTime.div hRad hne)).div hRad hne

private lemma heated_zero (p : Plane) {t : ℝ} (ht : t ≤ 3) : heated p t = 0 :=
  profile_zero (radius_pos p) (sub_nonpos.mpr ht)

private lemma heated_time_zero (p : Plane) {t : ℝ} (ht : t ≤ 3) :
    deriv (heated p) t = 0 := by
  have hg := glued_hasDerivAt_zero
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (radius_pos p).le)
  have hcomp := hg.comp t (((hasDerivAt_id t).sub_const 3).div_const (radius p))
  have h := (hcomp.div_const (radius p)).deriv
  change deriv (fun x : ℝ => glued ((x - 3) / radius p) / radius p) t = 0
  simpa only [Function.comp_def, id_eq, zero_mul, zero_div] using h

private def gaussian (a b s : ℝ) : ℝ :=
  s⁻¹ * Real.exp (-((a^2 + b^2) / 4) * s⁻¹)

private lemma gaussian_swap (a b s : ℝ) : gaussian a b s = gaussian b a s := by
  simp [gaussian, add_comm]

private lemma heated_eq_gaussian {p : Plane} {t : ℝ} (hp : p.1 0 < 2) (ht : 3 < t) :
    heated p t = gaussian (p.1 0 - 3) p.2 (t - 3) := by
  rw [heated, profile_eq (radius_pos p) (sub_pos.mpr ht)]
  simp only [radius, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hp.le), add_zero, gaussian]

private lemma gaussian_hasDerivAt_time (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (gaussian a b)
      (((a^2 + b^2) / (4 * s^2) - s⁻¹) * gaussian a b s) s := by
  have hi := hasDerivAt_inv hs.ne'
  have h := hi.mul ((hi.const_mul (-((a^2 + b^2) / 4))).exp)
  refine h.congr_deriv ?_
  unfold gaussian
  field_simp [hs.ne']
  ring

private lemma gaussian_hasDerivAt_space (a b s r : ℝ) (hs : 0 < s) :
    HasDerivAt (fun y => gaussian (a + y) b s)
      (-(a + r) / (2 * s) * gaussian (a + r) b s) r := by
  have h₁ := (((hasDerivAt_id r).const_add a).pow 2).add_const (b^2)
  have h := ((((h₁.div_const 4).neg.mul_const s⁻¹).exp).const_mul s⁻¹)
  refine h.congr_deriv ?_
  simp only [gaussian, id_eq, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_one]
  field_simp [hs.ne']
  ring

private lemma gaussian_second_space (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    iteratedDeriv 2 (fun r => gaussian (a + r) b s) 0 =
      (a^2 / (4 * s^2) - 1 / (2 * s)) * gaussian a b s := by
  change iteratedDeriv (1 + 1) (fun r => gaussian (a + r) b s) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv (fun r => gaussian (a + r) b s) =
      (fun r => -(a + r) / (2 * s) * gaussian (a + r) b s) :=
    funext fun r => (gaussian_hasDerivAt_space a b s r hs).deriv
  rw [heq]
  have hc := (((hasDerivAt_id (0 : ℝ)).const_add a).neg).div_const (2 * s)
  have hd : HasDerivAt (fun r : ℝ => -(a + r) / (2 * s) * gaussian (a + r) b s) _ 0 :=
    hc.mul (gaussian_hasDerivAt_space a b s 0 hs)
  rw [hd.deriv]
  simp only [add_zero, Pi.neg_apply, id_eq]
  field_simp [hs.ne']
  ring

private lemma heat_equation {p : Plane} (hp : p ∈ diamond) (t : ℝ) :
    deriv (heated p) t = laplacian heated p t := by
  rw [laplacian, Fin.sum_univ_one]
  by_cases ht : t ≤ 3
  · rw [heated_time_zero p ht]
    simp only [heated_zero _ ht, iteratedDeriv_fun_const_zero, add_zero]
  have ht' : 3 < t := lt_of_not_ge ht
  have hs : 0 < t - 3 := sub_pos.mpr ht'
  have hpx : p.1 0 < 2 := by
    change |p.1 0| + |p.2| < 1 at hp
    linarith [le_abs_self (p.1 0), abs_nonneg p.2]
  let a := p.1 0 - 3
  let b := p.2
  let s := t - 3
  have htimeEq : (heated p) =ᶠ[𝓝 t] (fun r => gaussian a b (r - 3)) := by
    filter_upwards [lt_mem_nhds ht'] with r hr
    exact heated_eq_gaussian hpx hr
  have htime := ((gaussian_hasDerivAt_time a b hs).comp t
    ((hasDerivAt_id t).sub_const 3)).congr_of_eventuallyEq htimeEq
  have htime' : deriv (heated p) t =
      (((a^2 + b^2) / (4 * s^2) - s⁻¹) * gaussian a b s) := by
    simpa [s] using htime.deriv
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, p.1 0 + r < 2 := by
    have hcont : ContinuousAt (fun r : ℝ => p.1 0 + r) 0 := by fun_prop
    exact hcont.eventually (gt_mem_nhds (by simpa using hpx))
  have hxEq : (fun r : ℝ => heated (p.1 + r • Pi.single (0 : Fin 1) 1, p.2) t) =ᶠ[𝓝 0]
      (fun r => gaussian (a + r) b s) := by
    filter_upwards [hnear] with r hr
    have hr' : ((p.1 + r • Pi.single (0 : Fin 1) 1, p.2) : Plane).1 0 < 2 := by
      simpa using hr
    rw [heated_eq_gaussian hr' ht']
    congr 1
    simp [a]
    ring
  have hyEq : (fun r : ℝ => heated (p.1, p.2 + r) t) =ᶠ[𝓝 0]
      (fun r => gaussian (b + r) a s) := by
    filter_upwards with r
    exact (heated_eq_gaussian (p := (p.1, p.2 + r)) hpx ht').trans
      (gaussian_swap _ _ _)
  rw [htime', hxEq.iteratedDeriv_eq 2, hyEq.iteratedDeriv_eq 2,
    gaussian_second_space a b hs, gaussian_second_space b a hs, gaussian_swap b a s, ← add_mul]
  have hcoeff (z : ℝ) (hz : 0 < z) :
      (a^2 + b^2) / (4 * z^2) - z⁻¹ =
        (a^2 / (4 * z^2) - 1 / (2 * z)) + (b^2 / (4 * z^2) - 1 / (2 * z)) := by
    field_simp [hz.ne']
    ring
  rw [hcoeff s hs]

private lemma heated_classical : IsClassicalHeatSolution diamond 4 heated := by
  have hFirst : ContDiff ℝ 2 (fun z : Plane × ℝ => spatialDerivative heated z.1 z.2) := by
    have h : ContDiff ℝ 3
        (Function.uncurry (fun (z : Plane × ℝ) (p : Plane) => heated p z.2)) :=
      heated_smooth.comp (by fun_prop :
        ContDiff ℝ 3 (fun w : (Plane × ℝ) × Plane => (w.2, w.1.2)))
    exact h.fderiv_succ contDiff_fst
  have hSecond : ContDiff ℝ 1 (fun z : Plane × ℝ =>
      fderiv ℝ (fun y => spatialDerivative heated y z.2) z.1) := by
    have h : ContDiff ℝ 2 (Function.uncurry
        (fun (z : Plane × ℝ) (p : Plane) => spatialDerivative heated p z.2)) :=
      hFirst.comp (by fun_prop :
        ContDiff ℝ 2 (fun w : (Plane × ℝ) × Plane => (w.2, w.1.2)))
    exact h.fderiv_succ contDiff_fst
  refine ⟨(heated_smooth (m := 1)).continuous.continuousOn,
    (heated_smooth (m := 1)).contDiffOn, hSecond.continuous.continuousOn, ?_⟩
  intro x hx t _
  refine ⟨?_, heat_equation hx t⟩
  exact (hFirst.comp (by fun_prop : ContDiff ℝ 2 (fun y : Plane => (y, t)))).differentiable
    (by norm_num) x

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424326.main) := by
  intro h
  have hboundary (x : Plane) (_ : x ∈ patch) (t : ℝ) (ht : t ∈ Icc 1 2) :
      heated x t = 0 ∧
        HasDerivWithinAt (fun r : ℝ => heated (x - r • normal x) t) 0 (Ici 0) 0 := by
    have ht' : t ≤ 3 := ht.2.trans (by norm_num)
    exact ⟨heated_zero x ht', by simpa only [heated_zero _ ht'] using
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Ici 0)⟩
  have hz := h 1 diamond patch normal 4 1 2 heated diamond_lipschitz patch_smooth
    (by norm_num) (by norm_num) (by norm_num) heated_classical hboundary
  have h0 : point 0 0 ∈ diamond := by norm_num [diamond, gauge, point]
  have ht : (7 / 2 : ℝ) ∈ Icc 0 4 := by norm_num
  have hpos : 0 < heated (point 0 0) (7 / 2) := by
    rw [heated_eq_gaussian (p := point 0 0) (t := 7 / 2) (by norm_num [point]) (by norm_num)]
    exact mul_pos (inv_pos.mpr (by norm_num)) (Real.exp_pos _)
  exact hpos.ne' (hz (point 0 0) h0 (7 / 2) ht)
