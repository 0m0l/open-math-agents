import OMAStatements.S_mo_495119
import Mathlib

namespace OMA.W3011.mo495119

open Filter Set OMA.S_mo_495119

noncomputable def circ (r : ℝ) : Curve := fun t => (r * Real.cos t, r * Real.sin t)

noncomputable def Lt (t : ℝ) : Plane :=
  (Real.sin t ^ 2 - Real.cos t ^ 2, 2 * (-Real.sin t) * Real.cos t)

theorem d1 (r : ℝ) : deriv (fun s => (circ r s).1) = fun t => -(r * Real.sin t) := by
  funext t
  have := ((Real.hasDerivAt_cos t).const_mul r)
  simp only [circ]
  rw [this.deriv]; ring

theorem d2 (r : ℝ) : deriv (fun s => (circ r s).2) = fun t => r * Real.cos t := by
  funext t
  have := ((Real.hasDerivAt_sin t).const_mul r)
  simp only [circ]
  rw [this.deriv]

theorem dd1 (r : ℝ) : iteratedDeriv 2 (fun s => (circ r s).1) = fun t => -(r * Real.cos t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
  funext t
  have : HasDerivAt (fun s => -(r * Real.sin s)) (-(r * Real.cos t)) t :=
    ((Real.hasDerivAt_sin t).const_mul r).neg
  rw [this.deriv]

theorem dd2 (r : ℝ) : iteratedDeriv 2 (fun s => (circ r s).2) = fun t => -(r * Real.sin t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, d2]
  funext t
  have := ((Real.hasDerivAt_cos t).const_mul r)
  rw [this.deriv]; ring

theorem speed_circ (r : ℝ) (hr : 0 < r) (t : ℝ) : speed (circ r) t = r := by
  unfold speed
  rw [d1, d2]
  have : (-(r * Real.sin t)) ^ 2 + (r * Real.cos t) ^ 2 = r ^ 2 := by
    have := Real.sin_sq_add_cos_sq t
    linear_combination r ^ 2 * this
  simp only [this]
  exact Real.sqrt_sq hr.le

theorem line_circ (r : ℝ) (hr : 0 < r) (t : ℝ) : line (circ r) t = Lt t := by
  unfold line Lt
  simp only [d1, d2, speed_circ r hr]
  have hr2 : r ^ 2 ≠ 0 := by positivity
  ext
  · field_simp
  · field_simp

theorem curv_circ (r : ℝ) (hr : 0 < r) : curvature (circ r) = fun _ => 1 / r := by
  funext t
  unfold curvature
  rw [d1, d2, dd1, dd2, speed_circ r hr]
  have := Real.sin_sq_add_cos_sq t
  field_simp
  linear_combination this

theorem arcDeriv_circ (r : ℝ) (hr : 0 < r) (t : ℝ) : arcDerivCurvature (circ r) t = 0 := by
  unfold arcDerivCurvature
  rw [curv_circ r hr]
  simp

theorem length_circ (r : ℝ) (hr : 0 < r) : length (circ r) = 2 * Real.pi * r := by
  unfold length
  simp only [speed_circ r hr, intervalIntegral.integral_const, smul_eq_mul, startAngle, endAngle]
  ring

theorem project_cont : Continuous project := by
  unfold project
  exact ((AddCircle.continuous_mk' (2 : ℝ)).comp continuous_fst).prodMk continuous_snd

theorem induced_circ (r : ℝ) (hr : 0 < r) (φ : C(Bundle, ℝ)) :
    induced (circ r) φ = ∫ t in startAngle..endAngle, φ (project (circ r t), Lt t) * r := by
  unfold induced OMA.S_mo_495119.curveIntegral
  apply intervalIntegral.integral_congr
  intro t _
  simp only [line_circ r hr, speed_circ r hr]

theorem embedded_circ (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : EmbeddedCurve (circ r) := by
  refine ⟨?_, fun t => by rw [speed_circ r hr0 t]; exact hr0, ?_, ?_⟩
  · exact (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)
  · intro t
    simp [circ, Function.comp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s t h
    have hF : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩
    simp only [project, circ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hmem : ∀ u, r * Real.cos u ∈ Ico (-1 : ℝ) (-1 + 2) := by
      intro u
      have hc := Real.abs_cos_le_one u
      rw [abs_le] at hc
      constructor <;> nlinarith
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s) (hmem t)] at h1
    have hc : Real.cos s = Real.cos t := mul_left_cancel₀ hr0.ne' h1
    have hs : Real.sin s = Real.sin t := mul_left_cancel₀ hr0.ne' h2
    exact Real.Angle.cos_sin_inj hc hs

theorem arcDist_nonneg (q : Curve) (s t : ℝ) : 0 ≤ arcDist q s t := by
  unfold arcDist
  apply Real.sInf_nonneg
  rintro x ⟨k, rfl⟩
  exact abs_nonneg _

theorem bound_circ (r : ℝ) (h1 : 1 / 2 < r) (hr1 : r < 1) :
    CurvatureBound (circ r) (1 / 2) (1 / 2) 3 3 := by
  have hr0 : 0 < r := by linarith
  have hinv1 : 1 < 1 / r := by rw [lt_div_iff₀ hr0]; linarith
  have hinv2 : 1 / r < 2 := by rw [div_lt_iff₀ hr0]; linarith
  refine ⟨fun t => ?_, fun s t => ?_⟩
  · rw [curv_circ r hr0, arcDeriv_circ r hr0]
    refine ⟨by linarith, by linarith, ?_, by norm_num⟩
    rw [abs_of_pos (by linarith)]; linarith
  · rw [arcDeriv_circ r hr0, arcDeriv_circ r hr0, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (arcDist_nonneg _ _ _) _)

noncomputable def rad (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1) / 3

theorem rad_bounds (n : ℕ) : 1 / 2 < rad n ∧ rad n < 1 := by
  unfold rad
  have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  constructor <;> linarith

theorem rad_tendsto : Tendsto rad atTop (nhds 1) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (3 : ℝ))
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub this
  rw [zero_div, sub_zero] at h2
  exact h2

noncomputable def Ycurves : ℕ → Curve := fun n => circ (rad n)

noncomputable def V0 : Varifold := induced (circ 1)

theorem integrand_cont (φ : C(Bundle, ℝ)) :
    Continuous (Function.uncurry fun (r t : ℝ) => φ (project (circ r t), Lt t) * r) := by
  have hc : Continuous fun p : ℝ × ℝ => circ p.1 p.2 := by
    unfold circ
    exact (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hL : Continuous Lt := by
    unfold Lt
    fun_prop
  exact (φ.continuous.comp ((project_cont.comp hc).prodMk (hL.comp continuous_snd))).mul
    continuous_fst

theorem weak : WeakLimit Ycurves V0 := by
  intro φ _
  let G : ℝ → ℝ := fun r => ∫ t in startAngle..endAngle, φ (project (circ r t), Lt t) * r
  have hG : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (integrand_cont φ) _ _
  have e1 : (fun n => induced (Ycurves n) φ) = G ∘ rad := by
    funext n
    have := (rad_bounds n).1
    exact induced_circ (rad n) (by linarith) φ
  have e2 : V0 φ = G 1 := induced_circ 1 one_pos φ
  rw [e1, e2]
  exact (hG.tendsto 1).comp rad_tendsto

theorem pos_integral {h : ℝ → ℝ} (hc : Continuous h) (hnn : ∀ x, 0 ≤ h x) {a b s0 : ℝ}
    (ha : a < s0) (hb : s0 < b) (hpos : 0 < h s0) : 0 < ∫ x in a..b, h x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (h s0 / 2) (by linarith)
  set δ' := min δ (min (s0 - a) (b - s0)) / 2 with hδ'def
  have hm1 : min δ (min (s0 - a) (b - s0)) ≤ δ := min_le_left _ _
  have hm2 : min δ (min (s0 - a) (b - s0)) ≤ s0 - a :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min δ (min (s0 - a) (b - s0)) ≤ b - s0 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmpos : 0 < min δ (min (s0 - a) (b - s0)) :=
    lt_min hδ (lt_min (by linarith) (by linarith))
  have hδ' : 0 < δ' := by rw [hδ'def]; linarith
  have hsub : ∀ x ∈ Ioo (s0 - δ') (s0 + δ'), 0 < h x := by
    intro x hx
    have hd : dist x s0 < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have := hball hd
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  have h1 : 0 < ∫ x in (s0 - δ')..(s0 + δ'), h x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) hsub
      (by linarith)
  have h2 : ∫ x in (s0 - δ')..(s0 + δ'), h x ≤ ∫ x in a..b, h x :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall hnn) (hc.intervalIntegrable _ _)
  linarith

theorem norm_Lt (t : ℝ) : ‖Lt t‖ ≤ 1 := by
  have h := Real.sin_sq_add_cos_sq t
  unfold Lt
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (Real.sin t - Real.cos t)]
  · nlinarith [sq_nonneg (Real.sin t + Real.cos t)]

theorem support_circ (s0 : ℝ) (hs0 : s0 ∈ Ioo (-Real.pi / 2) (3 * Real.pi / 2)) :
    circ 1 s0 ∈ liftedSupport V0 := by
  intro ε hε
  unfold V0
  rw [induced_circ 1 one_pos]
  let h : ℝ → ℝ := fun t => tent (project (circ 1 s0)) ε (project (circ 1 t), Lt t) * 1
  have hc : Continuous h := by
    have hcc : Continuous (circ 1) := by
      unfold circ
      exact (continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin)
    have hL : Continuous Lt := by
      unfold Lt
      fun_prop
    exact ((tent (project (circ 1 s0)) ε).continuous.comp
      ((project_cont.comp hcc).prodMk hL)).mul continuous_const
  have hnn : ∀ t, 0 ≤ h t := by
    intro t
    simp only [h, tent, ContinuousMap.coe_mk, mul_one]
    exact mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < h s0 := by
    simp only [h, tent, ContinuousMap.coe_mk, mul_one, dist_self, sub_zero]
    have := norm_Lt s0
    apply mul_pos
    · exact lt_max_of_lt_right hε
    · exact lt_max_of_lt_right (by linarith)
  exact pos_integral hc hnn hs0.1 hs0.2 hpos

theorem mem_support_of_project {q q' : Plane} (h : project q = project q')
    (hq' : q' ∈ liftedSupport V0) : q ∈ liftedSupport V0 := by
  intro ε hε; rw [h]; exact hq' ε hε

theorem C1_mem (s : ℝ) (hs : |s| < 1) : circ 1 s ∈ liftedSupport V0 := by
  apply support_circ
  have := abs_lt.mp hs
  constructor <;> linarith [Real.pi_gt_three]

theorem C2_mem (s : ℝ) (hs : |s| < 1) :
    ((2 - Real.cos s, Real.sin s) : Plane) ∈ liftedSupport V0 := by
  apply mem_support_of_project (q' := circ 1 (Real.pi - s))
  · simp only [project, circ, one_mul, Real.cos_pi_sub, Real.sin_pi_sub, Prod.mk.injEq, and_true]
    rw [show (2 - Real.cos s) = -Real.cos s + 2 by ring, AddCircle.coe_add_period]
  · apply support_circ
    have := abs_lt.mp hs
    constructor <;> linarith [Real.pi_gt_three]

theorem circ_bound (s : ℝ) (hs : |s| ≤ 1) :
    |Real.cos s - 1| + |Real.sin s| ≤ 2 * |s| := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 := Real.cos_le_one s
  have h3 := Real.abs_sin_le_abs (x := s)
  have h4 : s ^ 2 ≤ |s| := by
    have : s ^ 2 = |s| * |s| := by rw [← sq_abs, sq]
    rw [this]
    exact mul_le_of_le_one_left (abs_nonneg s) hs
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem not_graphical : ¬ GraphicalLimit Ycurves V0 := by
  intro hGL
  have hp : circ 1 0 ∈ liftedSupport V0 := C1_mem 0 (by simp)
  obtain ⟨a, b, δ, η, g, hab, hδ, hη, -, -, -, hgraph, -⟩ := hGL _ hp
  have hG := hgraph.2.2
  set p := circ 1 0 with hpdef
  have hp1 : p.1 = 1 := by simp [hpdef, circ]
  have hp2 : p.2 = 0 := by simp [hpdef, circ]
  let T : Plane → ℝ := fun q => a * (q.1 - p.1) + b * (q.2 - p.2)
  let Z : Plane → ℝ := fun q => -b * (q.1 - p.1) + a * (q.2 - p.2)
  have recon : ∀ q, chart p a b (T q) (Z q) = q := by
    intro q
    simp only [chart, T, Z]
    ext
    · simp only
      linear_combination (q.1 - p.1) * hab
    · simp only
      linear_combination (q.2 - p.2) * hab
  have ha1 : |a| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 1), sq_nonneg (a - 1)]
  have hb1 : |b| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 1), sq_nonneg (b - 1)]
  have bnd : ∀ (c d : ℝ), |c| ≤ 1 → |d| ≤ 1 → ∀ x y : ℝ, |c * x + d * y| ≤ |x| + |y| := by
    intro c d hc hd x y
    calc |c * x + d * y| ≤ |c * x| + |d * y| := abs_add_le _ _
      _ = |c| * |x| + |d| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |x| + 1 * |y| := by gcongr
      _ = |x| + |y| := by ring
  have uniq : ∀ q q' : Plane, q ∈ liftedSupport V0 → q' ∈ liftedSupport V0 →
      |q.1 - p.1| + |q.2 - p.2| < min δ η → |q'.1 - p.1| + |q'.2 - p.2| < min δ η →
      T q = T q' → q = q' := by
    intro q q' hq hq' hb hb' hT
    have hmd := min_le_left δ η
    have hme := min_le_right δ η
    have bT : ∀ x : Plane, |T x| ≤ |x.1 - p.1| + |x.2 - p.2| := fun x => bnd a b ha1 hb1 _ _
    have bZ : ∀ x : Plane, |Z x| ≤ |x.1 - p.1| + |x.2 - p.2| :=
      fun x => bnd (-b) a (by rw [abs_neg]; exact hb1) ha1 _ _
    have hTq : T q ∈ Ioo (-δ) δ := abs_lt.mp (by linarith [bT q])
    have hTq' : T q' ∈ Ioo (-δ) δ := abs_lt.mp (by linarith [bT q'])
    have hZq : Z q ∈ Ioo (-η) η := abs_lt.mp (by linarith [bZ q])
    have hZq' : Z q' ∈ Ioo (-η) η := abs_lt.mp (by linarith [bZ q'])
    have e1 : Z q = g (T q) := (hG (T q) hTq (Z q) hZq).mp (by rw [recon]; exact hq)
    have e2 : Z q' = g (T q') := (hG (T q') hTq' (Z q') hZq').mp (by rw [recon]; exact hq')
    have hZ : Z q = Z q' := by rw [e1, e2, hT]
    calc q = chart p a b (T q) (Z q) := (recon q).symm
      _ = chart p a b (T q') (Z q') := by rw [hT, hZ]
      _ = q' := recon q'
  have hTc : ∀ s, T (circ 1 s) = a * (Real.cos s - 1) + b * Real.sin s := by
    intro s; simp only [T, circ, one_mul, hp1, hp2, sub_zero]
  have bc : ∀ s, |s| ≤ 1 → |(circ 1 s).1 - p.1| + |(circ 1 s).2 - p.2| ≤ 2 * |s| := by
    intro s hs
    simp only [circ, one_mul, hp1, hp2, sub_zero]
    exact circ_bound s hs
  have hmin : 0 < min δ η := lt_min hδ hη
  by_cases hb0 : b = 0
  · set σ := min (min δ η / 4) (1 / 2) with hσ
    have hσpos : 0 < σ := lt_min (by linarith) (by norm_num)
    have hσ1 : σ ≤ 1 / 2 := min_le_right _ _
    have hσ2 : σ ≤ min δ η / 4 := min_le_left _ _
    have habs : |σ| = σ := abs_of_pos hσpos
    have habs' : |-σ| = σ := by rw [abs_neg, habs]
    have heq := uniq (circ 1 σ) (circ 1 (-σ)) (C1_mem σ (by linarith)) (C1_mem (-σ) (by linarith))
      (by linarith [bc σ (by linarith)]) (by linarith [bc (-σ) (by linarith)])
      (by rw [hTc, hTc, hb0, Real.cos_neg]; ring)
    have h2 := congrArg Prod.snd heq
    simp only [circ, one_mul, Real.sin_neg] at h2
    have hsin : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσpos (by linarith [Real.pi_gt_three])
    linarith
  · set σ := min (min (min δ η / 4) (1 / 2)) (|b| / 2) with hσ
    have hbpos : 0 < |b| := abs_pos.mpr hb0
    have hσ1 : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hσ2 : σ ≤ min δ η / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hσ3 : σ ≤ |b| / 2 := min_le_right _ _
    have hσpos : 0 < σ := lt_min (lt_min (by linarith) (by norm_num)) (by linarith)
    have hsin := Real.sin_gt_sub_cube hσpos
    have hcos := Real.one_sub_sq_div_two_le_cos (x := σ)
    have hcos1 := Real.cos_le_one σ
    set m := |b| * Real.sin σ - (1 - Real.cos σ) with hm
    have hσcube : σ ^ 3 / 6 ≤ σ / 2 := by nlinarith
    have hmpos : 0 < m := by
      have : σ / 2 < Real.sin σ := by linarith
      have h5 : |b| * (σ / 2) ≤ |b| * Real.sin σ := by nlinarith
      nlinarith
    have hacos : |a * (Real.cos σ - 1)| ≤ 1 - Real.cos σ := by
      rw [abs_mul, abs_of_nonpos (by linarith : Real.cos σ - 1 ≤ 0)]
      nlinarith [abs_nonneg a]
    have hacos' := abs_le.mp hacos
    have hcont : ContinuousOn (fun s => T (circ 1 s)) (Icc (-σ) σ) := by
      apply Continuous.continuousOn
      simp only [hTc]
      fun_prop
    have hivt : ∀ y ∈ Icc (-m) m, ∃ s ∈ Icc (-σ) σ, T (circ 1 s) = y := by
      intro y hy
      rcases lt_or_gt_of_ne hb0 with hneg | hposb
      · have hbabs : |b| = -b := abs_of_neg hneg
        have hA : T (circ 1 σ) ≤ -m := by rw [hTc, hm, hbabs]; linarith
        have hB : m ≤ T (circ 1 (-σ)) := by
          rw [hTc, hm, hbabs, Real.cos_neg, Real.sin_neg]; linarith
        have := intermediate_value_Icc' (by linarith : -σ ≤ σ) hcont
          ⟨by show T (circ 1 σ) ≤ y; linarith [hy.1], by show y ≤ T (circ 1 (-σ)); linarith [hy.2]⟩
        obtain ⟨s, hs, hs'⟩ := this
        exact ⟨s, hs, hs'⟩
      · have hbabs : |b| = b := abs_of_pos hposb
        have hA : m ≤ T (circ 1 σ) := by rw [hTc, hm, hbabs]; linarith
        have hB : T (circ 1 (-σ)) ≤ -m := by
          rw [hTc, hm, hbabs, Real.cos_neg, Real.sin_neg]; linarith
        have := intermediate_value_Icc (by linarith : -σ ≤ σ) hcont
          ⟨by show T (circ 1 (-σ)) ≤ y; linarith [hy.1], by show y ≤ T (circ 1 σ); linarith [hy.2]⟩
        obtain ⟨s, hs, hs'⟩ := this
        exact ⟨s, hs, hs'⟩
    obtain ⟨s1, hs1, hT1⟩ := hivt (m / 2) ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hT2⟩ := hivt (-(m / 2)) ⟨by linarith, by linarith⟩
    have hs1abs : |s1| ≤ σ := abs_le.mpr hs1
    have hsabs : |s| ≤ σ := abs_le.mpr hs
    have hnsabs : |-s| ≤ σ := by rw [abs_neg]; exact hsabs
    let q2 : Plane := (2 - Real.cos (-s), Real.sin (-s))
    have hq2T : T q2 = m / 2 := by
      have : T q2 = -(T (circ 1 s)) := by
        rw [hTc]
        simp only [T, q2, hp1, hp2, sub_zero, Real.cos_neg, Real.sin_neg]
        ring
      rw [this, hT2, neg_neg]
    have hq2b : |q2.1 - p.1| + |q2.2 - p.2| ≤ 2 * |-s| := by
      simp only [q2, hp1, hp2, sub_zero]
      have := circ_bound (-s) (by linarith)
      rw [show 2 - Real.cos (-s) - 1 = -(Real.cos (-s) - 1) by ring, abs_neg]
      exact this
    have heq := uniq (circ 1 s1) q2 (C1_mem s1 (by linarith)) (C2_mem (-s) (by linarith))
      (by linarith [bc s1 (by linarith)]) (by linarith) (by rw [hT1, hq2T])
    have h1 := congrArg Prod.fst heq
    simp only [circ, one_mul, q2, Real.cos_neg] at h1
    have hc1 := Real.cos_le_one s1
    have hc2 := Real.cos_le_one s
    have hcs1 : Real.cos s1 = 1 := by linarith
    have hss1 : Real.sin s1 = 0 := by
      have := Real.sin_sq_add_cos_sq s1
      rw [hcs1] at this
      have h0 : Real.sin s1 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
    rw [hTc, hcs1, hss1] at hT1
    linarith

end OMA.W3011.mo495119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495119.main) := by
  intro h
  apply OMA.W3011.mo495119.not_graphical
  refine h OMA.W3011.mo495119.Ycurves OMA.W3011.mo495119.V0 (1 / 2) (1 / 2) 3 3
    (2 * Real.pi) (by norm_num) (by norm_num) (by norm_num) (fun n => ?_)
    OMA.W3011.mo495119.weak
  obtain ⟨h1, h2⟩ := OMA.W3011.mo495119.rad_bounds n
  refine ⟨OMA.W3011.mo495119.embedded_circ _ (by linarith) h2,
    OMA.W3011.mo495119.bound_circ _ h1 h2, ?_⟩
  show OMA.S_mo_495119.length (OMA.W3011.mo495119.circ (OMA.W3011.mo495119.rad n)) ≤ 2 * Real.pi
  rw [OMA.W3011.mo495119.length_circ _ (by linarith)]
  have := Real.pi_pos
  nlinarith
