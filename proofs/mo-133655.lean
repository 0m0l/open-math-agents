import OMAStatements.S_mo_133655

open OMA.S_mo_133655
open scoped NNReal
open Set

namespace OMA.P_mo_133655

lemma primitive (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ v : ℝ → ℝ, ContDiff ℝ n v ∧ iteratedDeriv n v = g := by
  induction n with
  | zero => exact ⟨g, contDiff_zero.mpr hg, iteratedDeriv_zero⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    let v : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, w t
    have hd (x : ℝ) : HasDerivAt v (w x) x :=
      intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
        hw.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuous.continuousAt
    have he : deriv v = w := funext fun x => (hd x).deriv
    refine ⟨v, ?_, by rw [iteratedDeriv_succ', he, hw']⟩
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, he]
    exact ⟨fun x => (hd x).differentiableAt, by simp, hw⟩

lemma sqrt_bound (a b : ℝ) :
    abs (Real.sqrt (abs a) - Real.sqrt (abs b)) ≤ Real.sqrt (abs (a-b)) := by
  have h := abs_abs_sub_abs_le_abs_sub a b
  have ha := Real.sq_sqrt (abs_nonneg a)
  have hb := Real.sq_sqrt (abs_nonneg b)
  have h₁ := Real.sqrt_nonneg |a|
  have h₂ := Real.sqrt_nonneg |b|
  apply Real.abs_le_sqrt
  rw [abs_le] at h
  by_cases he : Real.sqrt |a| ≤ Real.sqrt |b|
  · nlinarith [mul_nonneg h₁ (sub_nonneg.mpr he)]
  · nlinarith [mul_nonneg h₂ (sub_nonneg.mpr (le_of_lt (lt_of_not_ge he)))]

lemma holder_of_real {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {C r : NNReal}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) :
    HolderOnWith C r f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

lemma calcD (v : ℝ → ℝ) (hv : ContDiff ℝ 4 v) (x : Plane) (m : Fin 4 → Plane) :
    iteratedFDeriv ℝ 4 (v ∘ EuclideanSpace.proj 0) x m =
      (∏ i, m i 0) * iteratedDeriv 4 v (x 0) := by
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hv x (by norm_num)]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

lemma calcP (v : ℝ → ℝ) (hv : ContDiff ℝ 4 v) (x : Plane) :
    pureDerivative 4 (v ∘ EuclideanSpace.proj 0) x 0 = iteratedDeriv 4 v (x 0) ∧
    pureDerivative 4 (v ∘ EuclideanSpace.proj 0) x 1 = 0 := by
  constructor <;> unfold pureDerivative <;> rw [calcD v hv] <;> simp [PiLp.single_apply]

end OMA.P_mo_133655

open OMA.P_mo_133655

theorem OMA.solution : type_of% @OMA.S_mo_133655.main := by
  constructor
  · intro x
    have hx := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_two] at hx
    nlinarith [sq_nonneg (x 0 ^ 2 - x 1 ^ 2), congrArg (fun a : ℝ => a ^ 2) hx]
  let g : ℝ → ℝ := fun t => 3 + Real.sqrt |t|
  obtain ⟨v, hv, hd⟩ := primitive 4 g (by fun_prop)
  let N : ℝ × ℝ × ℝ → ℝ := fun z => 3 - z.2.2
  refine ⟨v, N, fun _ => 3, ?_⟩
  dsimp only
  have hD (x : Plane) (m : Fin 4 → Plane) :
      iteratedFDeriv ℝ 4 (v ∘ EuclideanSpace.proj 0) x m =
        (∏ i, m i 0) * g (x 0) := by rw [calcD v hv, hd]
  have hL : ellipticOperator (v ∘ EuclideanSpace.proj 0) = fun x => g (x 0) := by
    funext x
    rw [ellipticOperator, (calcP v hv x).1, (calcP v hv x).2, add_zero, hd]
  have hN : jetNonlinearity N (v ∘ EuclideanSpace.proj 0) = fun x => -Real.sqrt |x 0| := by
    funext x
    change 3 - pureDerivative 4 (v ∘ EuclideanSpace.proj 0) x 0 = _
    rw [(calcP v hv x).1, hd]
    dsimp [g]
    ring
  have hcoord (x y : Plane) : |x 0 - y 0| ≤ dist x y := by
    simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) (0 : Fin 2)
  have hgdist (x y : Plane) : |g (x 0) - g (y 0)| ≤ Real.sqrt (dist x y) := by
    simp only [g, add_sub_add_left_eq_sub]
    exact (sqrt_bound _ _).trans (Real.sqrt_le_sqrt (hcoord x y))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (1/2 : ℝ) < 3/4
    norm_num
  · change (3/4 : ℝ) < 1
    norm_num
  · intro z
    refine ⟨1/2, by norm_num, 1, holder_of_real ?_⟩
    intro x hx y hy
    have hxy : dist x y ≤ 1 := by
      have h := dist_triangle x z y
      rw [Metric.mem_ball] at hx hy
      rw [dist_comm z y] at h
      linarith
    have hh : dist (N x) (N y) ≤ dist x y := by
      simp only [N, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      rw [show 3 - x.2.2 - (3 - y.2.2) = -(x.2.2 - y.2.2) by ring, abs_neg]
      exact (le_max_right _ _).trans (le_max_right _ _)
    change dist (N x) (N y) ≤ (1:ℝ) * dist x y ^ (3/4:ℝ)
    rw [one_mul]
    exact hh.trans (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num : (3:ℝ)/4 ≤ 1))
  · exact ⟨0, by intro x hx y hy; simp⟩
  · have hU : ContDiff ℝ 4 (v ∘ EuclideanSpace.proj (0 : Fin 2)) :=
      hv.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    refine ⟨hU.contDiffOn, 1, holder_of_real ?_⟩
    intro x hx y hy
    change _ ≤ (1 : ℝ) * dist x y ^ (1/2 : ℝ)
    simp only [dist_eq_norm, one_mul, ← Real.sqrt_eq_rpow]
    apply ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _)
    intro m
    rw [ContinuousMultilinearMap.sub_apply, hD, hD, ← mul_sub, norm_mul, norm_prod]
    calc
      _ ≤ (∏ i, ‖m i‖) * Real.sqrt ‖x-y‖ := by
        gcongr
        · exact PiLp.norm_apply_le _ _
        · simpa [dist_eq_norm, Real.norm_eq_abs] using hgdist x y
      _ = _ := mul_comm _ _
  · intro x hx
    rw [hL, hN]
    dsimp [g]
    ring
  · change holderNorm (1/2 : ℝ) _ _ < holderNorm (1/2 : ℝ) _ _
    rw [holderNorm, holderNorm, hL, hN]
    have he : {r : ℝ | ∃ x ∈ Metric.ball (0 : Plane) 1, ∃ y ∈ Metric.ball (0 : Plane) 1,
        r = ‖-Real.sqrt |x 0| - -Real.sqrt |y 0|‖ / dist x y ^ (1/2 : ℝ)} =
      {r : ℝ | ∃ x ∈ Metric.ball (0 : Plane) 1, ∃ y ∈ Metric.ball (0 : Plane) 1,
        r = ‖g (x 0) - g (y 0)‖ / dist x y ^ (1/2 : ℝ)} := by
      simp only [g, add_sub_add_left_eq_sub, neg_sub_neg, norm_sub_rev]
    rw [he]
    apply add_lt_add_left
    have hb (x : Plane) (hx : x ∈ Metric.ball (0 : Plane) 1) : |x 0| ≤ 1 := by
      have h := hcoord x 0
      simp [dist_eq_norm] at h
      exact h.trans (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le)
    have h0 : (0 : Plane) ∈ Metric.ball (0 : Plane) 1 := by simp
    have h1 : sSup {r : ℝ | ∃ x ∈ Metric.ball (0 : Plane) 1, r = ‖-Real.sqrt |x 0|‖} ≤ 1 := by
      apply csSup_le
      · exact ⟨0, 0, h0, by simp⟩
      · rintro r ⟨x, hx, rfl⟩
        simpa only [Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)] using Real.sqrt_le_one.mpr (hb x hx)
    have h2 : (3 : ℝ) ≤ sSup {r : ℝ | ∃ x ∈ Metric.ball (0 : Plane) 1, r = ‖g (x 0)‖} := by
      apply le_csSup
      · refine ⟨4, ?_⟩
        rintro r ⟨x, hx, rfl⟩
        change ‖3 + Real.sqrt |x 0|‖ ≤ 4
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        linarith [Real.sqrt_le_one.mpr (hb x hx)]
      · exact ⟨0, h0, by norm_num [g]⟩
    linarith
  · rintro ⟨_, C, hC⟩
    let t : ℝ := 1 / (2 * (C + 1))
    have ht : 0 < t := by dsimp [t]; positivity
    have ht' : t ≤ 1/2 := by dsimp [t]; apply div_le_iff₀ (by positivity) |>.2; nlinarith [C.coe_nonneg]
    let x : Plane := EuclideanSpace.single 0 (t^4)
    have hx : x ∈ Metric.ball (0 : Plane) (1/2) := by
      simp [x, Metric.mem_ball, dist_eq_norm, PiLp.norm_single, abs_of_pos ht]
      nlinarith [pow_le_pow_left₀ ht.le ht' 4]
    have h := hC.dist_le hx (by simp : (0 : Plane) ∈ Metric.ball (0 : Plane) (1/2))
    let m : Fin 4 → Plane := fun _ => EuclideanSpace.single 0 1
    have he := (iteratedFDeriv ℝ 4 (v ∘ EuclideanSpace.proj 0) x -
      iteratedFDeriv ℝ 4 (v ∘ EuclideanSpace.proj 0) 0).le_opNorm m
    rw [ContinuousMultilinearMap.sub_apply, hD, hD] at he
    simp [m, x, PiLp.single_apply, PiLp.norm_single, g, add_sub_cancel_left, abs_of_pos ht, abs_of_nonneg (Real.sqrt_nonneg _)] at he
    have hs : Real.sqrt (t^4) = t^2 := by
      rw [show t^4 = (t^2)^2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg t)]
    rw [hs] at he
    simp [dist_eq_norm, x, PiLp.norm_single, abs_of_pos ht] at h
    have hp : (t^4) ^ (3/4 : ℝ) = t^3 := by
      rw [← Real.rpow_natCast_mul ht.le 4 (3/4 : ℝ)]
      norm_num [Real.rpow_natCast]
    change _ ≤ (C : ℝ) * (t^4) ^ (3/4 : ℝ) at h
    rw [hp] at h
    have hh : t^2 ≤ (C : ℝ) * t^3 := by linarith
    have hc : (C : ℝ) * t < 1 := by dsimp [t]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith [C.coe_nonneg]
    nlinarith [mul_lt_mul_of_pos_right hc (sq_pos_of_pos ht)]
