import OMAStatements.S_mo_321556
import Mathlib

-- Problem: Isoperimetric inequality for closed curves in $\mathbb{R}^n$
-- Upstream: formal-conjectures statements/mo-321556.lean:0 (declaration OMA.S_mo_321556.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)

/-!
# Proof outline

Part 1 (closed Lipschitz curves, `curve_part`): pass to arclength, prove the sharp Wirtinger inequality
for each coordinate on two arcs of half the length, and combine by the arithmetic-geometric mean
inequality. Skewness of `J` is not needed, only `‖J‖ ≤ 1`.

Part 2 (projected sphere maps, `Asm.sphere_part`), with `G = p ∘ f` and `m = k + 2`:
* `stokes`: the Piola identity and the divergence theorem turn integrals of `(div X)(G) det DG` over the
  unit ball into integrals over the sphere;
* `degree`: an integrable, almost everywhere integer-valued multiplicity function `w` represents
  `φ ↦ ∫ φ(G) det DG` over the ball, so the projected volume is `∫ w`;
* `jac_bound`: the boundary density in direction `X` is at most `‖X‖` times the area density of `f`, so
  every mollification of `w` has total gradient at most the area of `f`;
* `sobolev`: the sharp `L¹` Sobolev inequality, from the Brunn-Minkowski inequality with a ball;
* Fatou's lemma, and `|w| ≤ |w| ^ (m / (m - 1))` because `w` is integer-valued.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal Pointwise InnerProductSpace ContDiff

namespace M321556

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace CurveA

lemma deriv_sq_int {C : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith C f) (p q : ℝ) :
    IntervalIntegrable (fun x => deriv f x ^ 2) volume p q := by
  refine (intervalIntegrable_const (c := (C : ℝ) ^ 2)).mono_fun
    ((measurable_deriv f).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h : ‖deriv f x‖ ≤ C := norm_deriv_le_of_lipschitz hf
  change ‖deriv f x ^ 2‖ ≤ ‖(C : ℝ) ^ 2‖
  rw [norm_pow, norm_pow, Real.norm_of_nonneg C.coe_nonneg]
  gcongr

/-- Weighted Wirtinger inequality on an interval, with boundary terms. -/
lemma wirt_interval {C : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith C f) {p q k m : ℝ} (hpq : p ≤ q)
    (hm : ∀ x ∈ Icc p q, |k * (x - m)| < Real.pi / 2) :
    k ^ 2 * ∫ x in p..q, f x ^ 2 ≤ (∫ x in p..q, deriv f x ^ 2) +
      (k * Real.tan (k * (q - m)) * f q ^ 2 - k * Real.tan (k * (p - m)) * f p ^ 2) := by
  have hcos : ∀ x ∈ Icc p q, Real.cos (k * (x - m)) ≠ 0 := fun x hx =>
    (Real.cos_pos_of_mem_Ioo (abs_lt.1 (hm x hx))).ne'
  have hT : AbsolutelyContinuousOnInterval (fun x => k * Real.tan (k * (x - m))) p q := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hpq]
    intro x hx
    have h1 : ContDiffAt ℝ 1 Real.tan (k * (x - m)) := Real.contDiffAt_tan.2 (hcos x hx)
    have h2 : ContDiffAt ℝ 1 (fun x : ℝ => k * (x - m)) x := by fun_prop
    exact (contDiffAt_const.mul (h1.comp x h2)).contDiffWithinAt
  have hfa : AbsolutelyContinuousOnInterval f p q :=
    (hf.lipschitzOnWith (s := uIcc p q)).absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval
      (fun x => k * Real.tan (k * (x - m)) * f x ^ 2) p q := by
    simpa only [pow_two] using hT.fun_mul (hfa.fun_mul hfa)
  rw [← hF.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (deriv_sq_int hf p q) hF.intervalIntegrable_deriv]
  apply intervalIntegral.integral_mono_ae_restrict hpq
  · exact (continuous_const.mul (hf.continuous.pow 2)).intervalIntegrable _ _
  · exact (deriv_sq_int hf p q).add hF.intervalIntegrable_deriv
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hf.ae_differentiableAt_real] with x hx hxI
    have h1 : HasDerivAt (fun x => k * Real.tan (k * (x - m)))
        (k * (1 / Real.cos (k * (x - m)) ^ 2 * k)) x := by
      have h2 : HasDerivAt (fun x => k * (x - m)) k x := by
        simpa using ((hasDerivAt_id x).sub_const m).const_mul k
      exact ((Real.hasDerivAt_tan (hcos x hxI)).comp x h2).const_mul k
    have h3 := h1.mul (hx.hasDerivAt.pow 2)
    have h4 : deriv (fun x => k * Real.tan (k * (x - m)) * f x ^ 2) x = _ := h3.deriv
    have h5 : 1 / Real.cos (k * (x - m)) ^ 2 = 1 + Real.tan (k * (x - m)) ^ 2 := by
      have := hcos x hxI
      rw [Real.tan_eq_sin_div_cos]
      field_simp
      linarith [Real.sin_sq_add_cos_sq (k * (x - m))]
    rw [h5] at h4
    simp only [h4, Pi.pow_apply]
    have h6 := sq_nonneg (deriv f x + k * Real.tan (k * (x - m)) * f x)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    nlinarith [h6]

/-- Wirtinger inequality for closed scalar Lipschitz functions (constant at antipodal points). -/
lemma wirt_scalar {C : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith C f) {L : ℝ} (hL : 0 < L)
    (h0 : f L = f 0) :
    ∃ c, (2 * Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, (f x - c) ^ 2 ≤
      ∫ x in (0 : ℝ)..L, deriv f x ^ 2 := by
  obtain ⟨a, ha, hac⟩ : ∃ a ∈ Icc 0 (L / 2), f (a + L / 2) = f a := by
    have hcf := hf.continuous
    have hcont : ContinuousOn (fun x => f (x + L / 2) - f x) (uIcc 0 (L / 2)) := by fun_prop
    have h00 : (0 : ℝ) ∈ uIcc (f (0 + L / 2) - f 0) (f (L / 2 + L / 2) - f (L / 2)) := by
      have e : f (L / 2 + L / 2) - f (L / 2) = -(f (0 + L / 2) - f 0) := by
        rw [add_halves, h0, zero_add]; ring
      rw [e, mem_uIcc]
      rcases le_total 0 (f (0 + L / 2) - f 0) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    obtain ⟨a, ha, hh⟩ := intermediate_value_uIcc hcont h00
    rw [uIcc_of_le (by positivity)] at ha
    exact ⟨a, ha, sub_eq_zero.1 hh⟩
  refine ⟨f a, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => f x - f a := ⟨_, rfl⟩
  have hgl : LipschitzWith C g := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hg] using hf.dist_le_mul x y
  have hd : ∀ x, deriv f x = deriv g x := fun x => by rw [hg, deriv_sub_const]
  have hgx : ∀ x, f x - f a = g x := fun x => by rw [hg]
  simp only [hd, hgx]
  have hcg := hgl.continuous
  have key : ∀ k ∈ Ioo 0 (2 * Real.pi / L), k ^ 2 * ∫ x in (0 : ℝ)..L, g x ^ 2 ≤
      ∫ x in (0 : ℝ)..L, deriv g x ^ 2 := by
    rintro k ⟨hk0, hk⟩
    have hkL : k * (L / 4) < Real.pi / 2 := by
      rw [lt_div_iff₀ hL] at hk; linarith
    have bd : ∀ y, |y| ≤ L / 4 → |k * y| < Real.pi / 2 := fun y hy => by
      rw [abs_mul, abs_of_pos hk0]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy hk0.le) hkL
    have I1 := wirt_interval hgl (p := a) (q := a + L / 2) (k := k) (m := a + L / 4) (by linarith)
      (fun x hx => bd _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]))
    have I2 := wirt_interval hgl (p := a + L / 2) (q := L) (k := k) (m := a + 3 * L / 4)
      (by linarith [ha.2])
      (fun x hx => bd _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ha.1]))
    have I3 := wirt_interval hgl (p := 0) (q := a) (k := k) (m := a - L / 4) ha.1
      (fun x hx => bd _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, ha.2]))
    have g1 : g a = 0 := by simp [hg]
    have g2 : g (a + L / 2) = 0 := by simp [hg, hac]
    have g3 : g L = g 0 := by simp [hg, h0]
    have e1 : k * (L - (a + 3 * L / 4)) = k * (0 - (a - L / 4)) := by ring
    rw [g1, g2] at I1
    rw [g2, g3, e1] at I2
    rw [g1] at I3
    have s1 : ∀ p q, IntervalIntegrable (fun x => g x ^ 2) volume p q := fun p q =>
      (hcg.pow 2).intervalIntegrable _ _
    have s2 := deriv_sq_int hgl
    rw [← intervalIntegral.integral_add_adjacent_intervals (s1 0 a) (s1 a L),
      ← intervalIntegral.integral_add_adjacent_intervals (s1 a (a + L / 2)) (s1 (a + L / 2) L),
      ← intervalIntegral.integral_add_adjacent_intervals (s2 0 a) (s2 a L),
      ← intervalIntegral.integral_add_adjacent_intervals (s2 a (a + L / 2)) (s2 (a + L / 2) L)]
    nlinarith [I1, I2, I3]
  have hlim : Tendsto (fun k : ℝ => k ^ 2 * ∫ x in (0 : ℝ)..L, g x ^ 2) (𝓝[<] (2 * Real.pi / L))
      (𝓝 ((2 * Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, g x ^ 2)) :=
    (((continuous_pow 2).mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (by positivity : (0 : ℝ) < 2 * Real.pi / L)] with k hk
  exact key k hk

lemma wirt_vec {d : ℕ} {U : ℝ → E d} (hU : LipschitzWith 1 U) {L : ℝ} (hL : 0 < L)
    (h0 : U L = U 0) :
    ∃ c : E d, (2 * Real.pi / L) ^ 2 * ∫ x in (0 : ℝ)..L, ‖U x - c‖ ^ 2 ≤ L := by
  have hi : ∀ i, LipschitzWith 1 (fun x => U x i) := fun i =>
    LipschitzWith.of_dist_le_mul fun x y => by
      refine le_trans ?_ (hU.dist_le_mul x y)
      rw [dist_eq_norm, dist_eq_norm]
      exact PiLp.norm_apply_le (U x - U y) i
  have hex := fun i => wirt_scalar (hi i) hL (by simp only [h0])
  choose c hc using hex
  refine ⟨WithLp.toLp 2 c, ?_⟩
  have e : ∀ x, ‖U x - WithLp.toLp 2 c‖ ^ 2 = ∑ i, (U x i - c i) ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  simp only [e]
  have hsum : ∀ i, IntervalIntegrable (fun x => (U x i - c i) ^ 2) volume 0 L := fun i =>
    (((hi i).continuous.sub continuous_const).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun i _ => hsum i, Finset.mul_sum]
  calc _ ≤ ∑ i, ∫ x in (0 : ℝ)..L, deriv (fun x => U x i) x ^ 2 :=
        Finset.sum_le_sum fun i _ => hc i
    _ = ∫ x in (0 : ℝ)..L, ∑ i, deriv (fun x => U x i) x ^ 2 :=
        (intervalIntegral.integral_finsetSum fun i _ => deriv_sq_int (hi i) _ _).symm
    _ ≤ ∫ x in (0 : ℝ)..L, (1 : ℝ) := by
        apply intervalIntegral.integral_mono_ae hL.le
        · simpa only [Finset.sum_fn] using
            IntervalIntegrable.sum Finset.univ fun i _ => deriv_sq_int (hi i) 0 L
        · exact intervalIntegrable_const
        · filter_upwards [hU.ae_differentiableAt_real] with x hx
          have h1 : ∀ i, deriv (fun x => U x i) x = deriv U x i := fun i =>
            ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
              hx.hasDerivAt).deriv
          simp only [h1]
          rw [← EuclideanSpace.real_norm_sq_eq]
          have h2 : ‖deriv U x‖ ≤ 1 := by
            simpa using norm_deriv_le_of_lipschitz (x₀ := x) hU
          exact pow_le_one₀ (norm_nonneg _) h2
    _ = L := by simp

section
variable {d : ℕ} {γ : ℝ → E d} {K : ℝ≥0}

lemma ae_diff (hγ : LipschitzOnWith K γ (Icc 0 1)) :
    ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ K := by
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hγ.ae_differentiableWithinAt_of_mem_real, h1] with t ht h1 hI
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds hI.1 (lt_of_le_of_ne hI.2 h1)
  exact ⟨(ht ⟨hI.1.le, hI.2⟩).differentiableAt hn, norm_deriv_le_of_lipschitzOn hn hγ⟩

lemma int_of_bound {g : ℝ → ℝ} {M : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)))
    (hb : ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) 1 → ‖g t‖ ≤ M) : IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact Integrable.of_bound hm M ((ae_restrict_iff' measurableSet_Ioc).2 hb)

lemma int_w (hγ : LipschitzOnWith K γ (Icc 0 1)) :
    IntervalIntegrable (fun t => ‖deriv γ t‖) volume 0 1 := by
  refine int_of_bound (M := K) (measurable_deriv γ).norm.aestronglyMeasurable ?_
  filter_upwards [ae_diff hγ] with t ht hI
  simpa using (ht hI).2

lemma int_inner (hγ : LipschitzOnWith K γ (Icc 0 1)) {v : ℝ → E d}
    (hv : ContinuousOn v (Icc 0 1)) :
    IntervalIntegrable (fun t => ⟪v t, deriv γ t⟫_ℝ) volume 0 1 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine int_of_bound (M := M * K) ?_ ?_
  · exact ((hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).inner
      (measurable_deriv γ).aestronglyMeasurable
  · filter_upwards [ae_diff hγ] with t ht hI
    have h1 := hM t (Ioc_subset_Icc_self hI)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul h1 (ht hI).2 (norm_nonneg _) ((norm_nonneg _).trans h1))

lemma ftc_inner (hγ : LipschitzOnWith K γ (Icc 0 1)) (e : E d) {r t : ℝ} (hr : 0 ≤ r)
    (hrt : r ≤ t) (ht : t ≤ 1) :
    ∫ x in r..t, ⟪e, deriv γ x⟫_ℝ = ⟪e, γ t - γ r⟫_ℝ := by
  have hsub : uIcc r t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hrt]; exact Icc_subset_Icc hr ht
  have hAC : AbsolutelyContinuousOnInterval (fun x => ⟪e, γ x⟫_ℝ) r t :=
    ((innerSL ℝ e).lipschitz.comp_lipschitzOnWith (hγ.mono hsub)).absolutelyContinuousOnInterval
  rw [inner_sub_right, ← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_diff hγ] with x hx hxI
  rw [uIoc_of_le hrt] at hxI
  have h1 := (hx ⟨lt_of_le_of_lt hr hxI.1, hxI.2.trans ht⟩).1.hasDerivAt
  exact (((innerSL ℝ e).hasFDerivAt.comp_hasDerivAt x h1).deriv).symm

end

end CurveA

open CurveA in
theorem curve_part {d : ℕ} (J : E d →L[ℝ] E d) (γ : ℝ → E d) (K : NNReal)
    (hJ : J.adjoint = -J) (hJ1 : ‖J‖ ≤ 1) (hγ : LipschitzOnWith K γ (Icc 0 1)) (hc : γ 0 = γ 1) :
    4 * Real.pi * |(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ| ≤
      (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun t => ‖deriv γ t‖ := ⟨_, rfl⟩
  have hwi : IntervalIntegrable w volume 0 1 := hw ▸ int_w hγ
  have hw0 : ∀ t, 0 ≤ w t := fun t => by rw [hw]; exact norm_nonneg _
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun t => ∫ x in (0 : ℝ)..t, w x := ⟨_, rfl⟩
  have hsub : ∀ r t, r ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → IntervalIntegrable w volume r t := by
    intro r t hr ht
    refine hwi.mono_set ?_
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc hr ht
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsd : ∀ r t, r ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s t - s r = ∫ x in r..t, w x := by
    intro r t hr ht
    rw [hs]
    exact intervalIntegral.integral_interval_sub_left (hsub 0 t h0I ht) (hsub 0 r h0I hr)
  have hs0 : s 0 = 0 := by rw [hs]; simp
  have hsL : (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) = s 1 := by rw [hs, hw]
  -- the curve is `1`-Lipschitz with respect to `s`
  have hle : ∀ r t, r ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → r ≤ t → ‖γ t - γ r‖ ≤ s t - s r := by
    intro r t hr ht hrt
    have h1 := ftc_inner hγ (γ t - γ r) hr.1 hrt ht.2
    have h2 : ∫ x in r..t, ⟪γ t - γ r, deriv γ x⟫_ℝ ≤ ∫ x in r..t, ‖γ t - γ r‖ * w x := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hrt
        (Eventually.of_forall fun x _ => ?_) ((hsub r t hr ht).const_mul _)
      rw [hw]
      exact norm_inner_le_norm _ _
    rw [h1, real_inner_self_eq_norm_sq, intervalIntegral.integral_const_mul,
      ← hsd r t hr ht] at h2
    rcases (norm_nonneg (γ t - γ r)).eq_or_lt with h | h
    · rw [← h, hsd r t hr ht]
      exact intervalIntegral.integral_nonneg hrt fun x _ => hw0 x
    · rw [pow_two] at h2
      exact le_of_mul_le_mul_left h2 h
  have hle' : ∀ r t, r ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → dist (γ t) (γ r) ≤ |s t - s r| := by
    intro r t hr ht
    rcases le_total r t with h | h
    · rw [dist_eq_norm]
      exact (hle r t hr ht h).trans (le_abs_self _)
    · rw [dist_comm, dist_eq_norm, abs_sub_comm]
      exact (hle t r ht hr h).trans (le_abs_self _)
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc 0 (s 1) := by
    intro t ht
    constructor
    · have := hsd 0 t h0I ht
      rw [hs0, sub_zero] at this
      rw [this]
      exact intervalIntegral.integral_nonneg ht.1 fun x _ => hw0 x
    · have := hsd t 1 ht h1I
      have h2 : 0 ≤ ∫ x in t..1, w x := intervalIntegral.integral_nonneg ht.2 fun x _ => hw0 x
      linarith
  -- reduction to the unsigned bound around any centre
  have hbound : ∀ c : E d, |∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ| ≤
      ∫ t in (0 : ℝ)..1, ‖γ t - c‖ * w t := by
    intro c
    have hcg : ContinuousOn γ (Icc 0 1) := hγ.continuousOn
    have i1 := int_inner hγ (v := fun t => J (γ t - c))
      (J.continuous.comp_continuousOn (hcg.sub continuousOn_const))
    have i2 := int_inner hγ (v := fun _ => J c) continuousOn_const
    have e1 : ∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪J (γ t - c), deriv γ t⟫_ℝ := by
      have h1 := ftc_inner hγ (J c) le_rfl zero_le_one le_rfl
      rw [← hc, sub_self, inner_zero_right] at h1
      have h2 := intervalIntegral.integral_add i1 i2
      rw [h1, add_zero] at h2
      rw [← h2]
      congr 1
      ext t
      rw [← inner_add_left, ← map_add, sub_add_cancel]
    rw [e1]
    have hci : IntervalIntegrable (fun t => ‖γ t - c‖ * w t) volume 0 1 := by
      refine hwi.continuousOn_mul ?_
      rw [uIcc_of_le zero_le_one]
      exact (hcg.sub continuousOn_const).norm
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t _ => ?_) hci
    rw [hw]
    refine (norm_inner_le_norm _ _).trans ?_
    gcongr
    calc ‖J (γ t - c)‖ ≤ ‖J‖ * ‖γ t - c‖ := J.le_opNorm _
      _ ≤ 1 * ‖γ t - c‖ := by gcongr
      _ = ‖γ t - c‖ := one_mul _
  rw [hsL]
  rcases (hmono 1 h1I).1.eq_or_lt with hL0 | hL
  · -- constant curve
    have h1 := hbound (γ 0)
    have h2 : ∫ t in (0 : ℝ)..1, ‖γ t - γ 0‖ * w t = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      have h3 := hle 0 t h0I ht' ht'.1
      have h4 := (hmono t ht').2
      have h5 : ‖γ t - γ 0‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      rw [h5, zero_mul]
    rw [h2] at h1
    have h3 := le_antisymm h1 (abs_nonneg _)
    rw [abs_mul, h3]
    simp [← hL0]
  -- arclength parametrisation
  have hsLip : LipschitzOnWith K s (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht r hr => ?_
    rw [Real.dist_eq, Real.dist_eq, hsd r t hr ht]
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [ae_diff hγ] with x hx hxI
    have hxI' : x ∈ Ioc (0 : ℝ) 1 := by
      rcases le_total r t with h | h
      · rw [uIoc_of_le h] at hxI
        exact ⟨lt_of_le_of_lt hr.1 hxI.1, hxI.2.trans ht.2⟩
      · rw [uIoc_of_ge h] at hxI
        exact ⟨lt_of_le_of_lt ht.1 hxI.1, hxI.2.trans hr.2⟩
    rw [hw]
    simpa using (hx hxI').2
  have hex : ∀ σ : ℝ, ∃ t ∈ Icc (0 : ℝ) 1, s t = (projIcc 0 (s 1) hL.le σ : ℝ) := by
    intro σ
    have h1 := intermediate_value_Icc zero_le_one hsLip.continuousOn
    rw [hs0] at h1
    exact h1 (projIcc 0 (s 1) hL.le σ).2
  choose ψ hψ hsψ using hex
  have hUl : LipschitzWith 1 (fun σ => γ (ψ σ)) := LipschitzWith.of_dist_le_mul fun σ τ => by
    refine (hle' _ _ (hψ τ) (hψ σ)).trans ?_
    rw [hsψ, hsψ, NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_projIcc_sub_projIcc _
  have hUs : ∀ t ∈ Icc (0 : ℝ) 1, γ (ψ (s t)) = γ t := by
    intro t ht
    have h1 := hle' _ _ ht (hψ (s t))
    rw [hsψ, projIcc_of_mem _ (hmono t ht), sub_self, abs_zero] at h1
    exact dist_le_zero.1 h1
  obtain ⟨c, hcW⟩ := wirt_vec hUl hL (by
    have h1 := hUs 1 h1I
    have h2 := hUs 0 h0I
    rw [hs0] at h2
    simp only [h1, h2, hc])
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun σ => ‖γ (ψ σ) - c‖ := ⟨_, rfl⟩
  have hgc : Continuous g := by rw [hg]; exact (hUl.continuous.sub continuous_const).norm
  -- change of variables
  have hcv : ∫ t in (0 : ℝ)..1, ‖γ t - c‖ * w t = ∫ σ in (0 : ℝ)..(s 1), g σ := by
    have hΦ : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, g y) (g x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
        hgc.stronglyMeasurable.stronglyMeasurableAtFilter hgc.continuousAt
    have hΦc : ContDiff ℝ 1 (fun x => ∫ y in (0 : ℝ)..x, g y) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x => (hΦ x).differentiableAt, ?_⟩
      have : deriv (fun x => ∫ y in (0 : ℝ)..x, g y) = g := funext fun x => (hΦ x).deriv
      rw [this]
      exact hgc
    obtain ⟨M, hM⟩ := (hΦc.contDiffOn (s := Icc 0 (s 1))).exists_lipschitzOnWith (by simp)
      (convex_Icc _ _) isCompact_Icc
    have hF : AbsolutelyContinuousOnInterval (fun t => ∫ y in (0 : ℝ)..(s t), g y) 0 1 := by
      have h1 : LipschitzOnWith (M * K) (fun t => ∫ y in (0 : ℝ)..(s t), g y) (Icc 0 1) :=
        hM.comp hsLip fun t ht => hmono t ht
      rw [← uIcc_of_le zero_le_one] at h1
      exact h1.absolutelyContinuousOnInterval
    have h2 := hF.integral_deriv_eq_sub
    rw [hs0, intervalIntegral.integral_same, sub_zero] at h2
    rw [← h2]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hwi.ae_hasDerivAt_integral] with t ht htI
    have htI' := uIoc_subset_uIcc htI
    have h3 := ht htI' 0 left_mem_uIcc
    rw [uIcc_of_le zero_le_one] at htI'
    have h4 : HasDerivAt s (w t) t := by rw [hs]; exact h3
    have h5 := (hΦ (s t)).comp t h4
    have h6 : deriv (fun t => ∫ y in (0 : ℝ)..(s t), g y) t = _ := h5.deriv
    rw [h6, hg]
    simp only [hUs t htI']
  have hfin := hbound c
  rw [hcv] at hfin
  have hpi := Real.pi_pos
  have hyoung : ∫ σ in (0 : ℝ)..(s 1), g σ ≤
      ∫ σ in (0 : ℝ)..(s 1), (Real.pi / s 1 * g σ ^ 2 + s 1 / (4 * Real.pi)) := by
    apply intervalIntegral.integral_mono_on hL.le (hgc.intervalIntegrable _ _)
    · exact ((continuous_const.mul (hgc.pow 2)).add continuous_const).intervalIntegrable _ _
    · intro x _
      have h1 : 0 ≤ (2 * Real.pi * g x - s 1) ^ 2 / (4 * Real.pi * s 1) := by positivity
      have h2 : Real.pi / s 1 * g x ^ 2 + s 1 / (4 * Real.pi) - g x =
          (2 * Real.pi * g x - s 1) ^ 2 / (4 * Real.pi * s 1) := by
        field_simp
        ring
      linarith
  have hgi : IntervalIntegrable (fun σ => Real.pi / s 1 * g σ ^ 2) volume 0 (s 1) :=
    (continuous_const.mul (hgc.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hgi intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hyoung
  have hcW' : (2 * Real.pi / s 1) ^ 2 * ∫ σ in (0 : ℝ)..(s 1), g σ ^ 2 ≤ s 1 := by
    rw [hg]; exact hcW
  have h7 : Real.pi / s 1 * ∫ σ in (0 : ℝ)..(s 1), g σ ^ 2 ≤ s 1 ^ 2 / (4 * Real.pi) := by
    have h8 : Real.pi / s 1 * ∫ σ in (0 : ℝ)..(s 1), g σ ^ 2 =
        s 1 / (4 * Real.pi) * ((2 * Real.pi / s 1) ^ 2 * ∫ σ in (0 : ℝ)..(s 1), g σ ^ 2) := by
      field_simp
      ring
    rw [h8]
    calc _ ≤ s 1 / (4 * Real.pi) * s 1 := by gcongr
      _ = s 1 ^ 2 / (4 * Real.pi) := by ring
  have h9 : |∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ| ≤ s 1 ^ 2 / (2 * Real.pi) := by
    have : s 1 ^ 2 / (4 * Real.pi) + s 1 * (s 1 / (4 * Real.pi)) = s 1 ^ 2 / (2 * Real.pi) := by
      field_simp
      ring
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 4 * Real.pi * (1 / 2 * |∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ|)
      ≤ 4 * Real.pi * (1 / 2 * (s 1 ^ 2 / (2 * Real.pi))) := by gcongr
    _ = s 1 ^ 2 := by field_simp; ring

namespace IsoK
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-294882.lean

/-- One-dimensional Brunn-Minkowski inequality for compact sets. -/
lemma bm_one_compact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (nA : A.Nonempty) (nB : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  have ha : sSup A ∈ A := hA.sSup_mem nA
  have hb : sInf B ∈ B := hB.sInf_mem nB
  set a := sSup A
  set b := sInf B
  have h1 : volume ((fun x => x + b) '' A) = volume A := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have h2 : volume ((fun x => x + a) '' B) = volume B := by
    rw [Set.image_add_right]; exact measure_preimage_add_right _ _ _
  have hdisj : AEDisjoint volume ((fun x => x + b) '' A) ((fun x => x + a) '' B) := by
    have hsub : ((fun x => x + b) '' A) ∩ ((fun x => x + a) '' B) ⊆ {a + b} := by
      rintro x ⟨⟨u, hu, rfl⟩, ⟨w, hw, hwx⟩⟩
      have h3 : u ≤ a := le_csSup hA.bddAbove hu
      have h4 : b ≤ w := csInf_le hB.bddBelow hw
      simp only [mem_singleton_iff]
      simp only at hwx
      linarith
    exact measure_mono_null hsub (by simp)
  have hm : NullMeasurableSet ((fun x => x + a) '' B) volume :=
    ((hB.image (by fun_prop)).measurableSet).nullMeasurableSet
  calc volume A + volume B = volume ((fun x => x + b) '' A) + volume ((fun x => x + a) '' B) := by
        rw [h1, h2]
    _ = volume (((fun x => x + b) '' A) ∪ ((fun x => x + a) '' B)) := (measure_union₀ hm hdisj).symm
    _ ≤ volume (A + B) := by
        apply measure_mono
        rintro x (⟨u, hu, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact Set.add_mem_add hu hb
        · exact ⟨a, ha, w, hw, add_comm a w⟩

/-- The one-dimensional inequality for measurable sets, in the form used for level sets. -/
lemma bm_one {S T W : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (nS : S.Nonempty) (nT : T.Nonempty) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (h : ∀ x ∈ S, ∀ y ∈ T, l * x + (1 - l) * y ∈ W) :
    ENNReal.ofReal l * volume S + ENNReal.ofReal (1 - l) * volume T ≤ volume W := by
  obtain ⟨x0, hx0⟩ := nS
  obtain ⟨y0, hy0⟩ := nT
  have key : ∀ C D : Set ℝ, C ⊆ S → IsCompact C → D ⊆ T → IsCompact D →
      ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D ≤ volume W := by
    intro C D hCS hC hDT hD
    have hC' : IsCompact (insert x0 C) := hC.insert x0
    have hD' : IsCompact (insert y0 D) := hD.insert y0
    have e1 : volume (l • insert x0 C) = ENNReal.ofReal l * volume (insert x0 C) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos hl0]
    have e2 : volume ((1 - l) • insert y0 D) = ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
      rw [Measure.addHaar_smul]; simp [abs_of_pos (sub_pos.2 hl1)]
    calc ENNReal.ofReal l * volume C + ENNReal.ofReal (1 - l) * volume D
        ≤ ENNReal.ofReal l * volume (insert x0 C) + ENNReal.ofReal (1 - l) * volume (insert y0 D) := by
          gcongr <;> exact subset_insert _ _
      _ = volume (l • insert x0 C) + volume ((1 - l) • insert y0 D) := by rw [e1, e2]
      _ ≤ volume (l • insert x0 C + (1 - l) • insert y0 D) :=
          bm_one_compact (hC'.smul l) (hD'.smul (1 - l))
            ((insert_nonempty _ _).smul_set) ((insert_nonempty _ _).smul_set)
      _ ≤ volume W := by
          apply measure_mono
          rintro z ⟨u, ⟨x, hx, rfl⟩, w, ⟨y, hy, rfl⟩, rfl⟩
          have hx' : x ∈ S := by
            rcases hx with rfl | hx
            · exact hx0
            · exact hCS hx
          have hy' : y ∈ T := by
            rcases hy with rfl | hy
            · exact hy0
            · exact hDT hy
          exact h x hx' y hy'
  have eS : ∀ S : Set ℝ, MeasurableSet S →
      volume S = ⨆ K : {K : Set ℝ // K ⊆ S ∧ IsCompact K}, volume (K : Set ℝ) := by
    intro S hS
    rw [hS.measure_eq_iSup_isCompact, iSup_subtype]
    simp only [iSup_and]
  have n1 : Nonempty {K : Set ℝ // K ⊆ S ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  have n2 : Nonempty {K : Set ℝ // K ⊆ T ∧ IsCompact K} := ⟨⟨∅, empty_subset _, isCompact_empty⟩⟩
  rw [eS S hS, eS T hT, ENNReal.mul_iSup, ENNReal.mul_iSup]
  exact ENNReal.iSup_add_iSup_le fun i j => key i j i.2.1 i.2.2 j.2.1 j.2.2

/-- Normalized one-dimensional Prekopa-Leindler inequality (arithmetic form). -/
lemma pl_one_norm {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) (h0 : ∀ x, 0 ≤ h x)
    (f1 : ∀ x, f x ≤ 1) (g1 : ∀ x, g x ≤ 1)
    (fs : ∀ t < 1, ∃ x, t < f x) (gs : ∀ t < 1, ∃ x, t < g x)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ t : ℝ, 0 < t → ∀ x y, t < f x → t < g y → t < h (l * x + (1 - l) * y)) :
    ENNReal.ofReal l * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal (1 - l) * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall f0) hf.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall g0) hg.aemeasurable,
    lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall h0) hh.aemeasurable]
  have mf : Measurable fun t : ℝ => volume {x | t < f x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  have mg : Measurable fun t : ℝ => volume {x | t < g x} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => lt_of_le_of_lt hst hx
  rw [← lintegral_const_mul _ mf, ← lintegral_const_mul _ mg,
    ← lintegral_add_left (mf.const_mul _)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine bm_one (measurableSet_lt measurable_const hf) (measurableSet_lt measurable_const hg)
      (fs t ht1) (gs t ht1) hl0 hl1 ?_
    intro x hx y hy
    exact H t ht0 x y hx hy
  · have ef : {x | t < f x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (f1 x).trans ht1
    have eg : {x | t < g x} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; exact (g1 x).trans ht1
    simp [ef, eg]

lemma rpow_mul_pair (p q x y : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    (p * x) ^ l * (q * y) ^ (1 - l) = (p ^ l * q ^ (1 - l)) * (x ^ l * y ^ (1 - l)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ (sub_pos.2 hl1).le]
  exact mul_mul_mul_comm _ _ _ _

lemma amgm (a b : ℝ≥0∞) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    a ^ l * b ^ (1 - l) ≤ ENNReal.ofReal l * a + ENNReal.ofReal (1 - l) * b := by
  have p1 : ENNReal.ofReal l ≠ 0 := by simpa using hl0
  have p2 : ENNReal.ofReal (1 - l) ≠ 0 := by simpa using hl1
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.mul_top p1, top_add]; exact le_top
  rcases eq_or_ne b ⊤ with rfl | hb
  · rw [ENNReal.mul_top p2, add_top]; exact le_top
  lift a to NNReal using ha
  lift b to NNReal using hb
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  have hw : l.toNNReal + (1 - l).toNNReal = 1 := by
    rw [← Real.toNNReal_add hl0.le hl1'.le]; simp
  have h := NNReal.geom_mean_le_arith_mean2_weighted l.toNNReal (1 - l).toNNReal a b hw
  rw [Real.coe_toNNReal _ hl0.le, Real.coe_toNNReal _ hl1'.le] at h
  change (a : ℝ≥0∞) ^ l * (b : ℝ≥0∞) ^ (1 - l) ≤
    (l.toNNReal : ℝ≥0∞) * a + ((1 - l).toNNReal : ℝ≥0∞) * b
  rw [← ENNReal.coe_rpow_of_nonneg _ hl0.le, ← ENNReal.coe_rpow_of_nonneg _ hl1'.le]
  exact_mod_cast h

/-- One-dimensional Prekopa-Leindler inequality for bounded functions. -/
lemma pl_one {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {Cf Cg : ℝ≥0∞} (hCf : Cf ≠ ⊤) (hCg : Cg ≠ ⊤) (bf : ∀ x, f x ≤ Cf) (bg : ∀ x, g x ≤ Cg)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (H : ∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l * x + (1 - l) * y)) :
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  have hl1' : 0 < 1 - l := sub_pos.2 hl1
  obtain ⟨a, ea⟩ : ∃ a, a = ⨆ x, f x := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = ⨆ x, g x := ⟨_, rfl⟩
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hCf (ea ▸ iSup_le bf)
  have hb : b ≠ ⊤ := ne_top_of_le_ne_top hCg (eb ▸ iSup_le bg)
  have fa : ∀ x, f x ≤ a := fun x => ea ▸ le_iSup f x
  have gb : ∀ x, g x ≤ b := fun x => eb ▸ le_iSup g x
  rcases eq_or_ne a 0 with a0 | a0
  · have : ∀ x, f x = 0 := fun x => le_antisymm (a0 ▸ fa x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl0]
  rcases eq_or_ne b 0 with b0 | b0
  · have : ∀ x, g x = 0 := fun x => le_antisymm (b0 ▸ gb x) zero_le
    simp [this, ENNReal.zero_rpow_of_pos hl1']
  -- normalisation
  obtain ⟨c, ec⟩ : ∃ c, c = a ^ l * b ^ (1 - l) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by
    rw [ec]
    exact mul_ne_zero (by simp [ENNReal.rpow_eq_zero_iff, a0, ha]) (by
      simp [ENNReal.rpow_eq_zero_iff, b0, hb])
  have ct : c ≠ ⊤ := by
    rw [ec]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hl0.le ha)
      (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb)
  have cinv : c⁻¹ = (a⁻¹) ^ l * (b⁻¹) ^ (1 - l) := by
    rw [ENNReal.inv_rpow, ENNReal.inv_rpow, ec]
    exact ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hl1'.le hb))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg hl0.le ha))
  have ua : ∀ x, a⁻¹ * f x ≤ 1 := fun x => by
    calc a⁻¹ * f x ≤ a⁻¹ * a := by gcongr; exact fa x
      _ = 1 := ENNReal.inv_mul_cancel a0 ha
  have ub : ∀ x, b⁻¹ * g x ≤ 1 := fun x => by
    calc b⁻¹ * g x ≤ b⁻¹ * b := by gcongr; exact gb x
      _ = 1 := ENNReal.inv_mul_cancel b0 hb
  have ta : ∀ x, a⁻¹ * f x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ua x)
  have tb : ∀ x, b⁻¹ * g x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (ub x)
  have tc : ∀ x, min (c⁻¹ * h x) 1 ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have key := pl_one_norm (f := fun x => (a⁻¹ * f x).toReal) (g := fun x => (b⁻¹ * g x).toReal)
    (h := fun x => (min (c⁻¹ * h x) 1).toReal)
    (hf.const_mul _).ennreal_toReal (hg.const_mul _).ennreal_toReal
    ((hh.const_mul _).min measurable_const).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ua x))
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using ub x))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : a ≤ a * ENNReal.ofReal t := by
        conv_lhs => rw [ea]
        refine iSup_le fun x => ?_
        have h2 : a⁻¹ * f x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (ta x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc f x = a * (a⁻¹ * f x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel a0 ha, one_mul]
          _ ≤ a * ENNReal.ofReal t := by gcongr
      have h3 : a * ENNReal.ofReal t < a * 1 :=
        ENNReal.mul_lt_mul_right a0 ha (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    (by
      intro t ht
      by_contra hcon
      push Not at hcon
      have h1 : b ≤ b * ENNReal.ofReal t := by
        conv_lhs => rw [eb]
        refine iSup_le fun x => ?_
        have h2 : b⁻¹ * g x ≤ ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_toReal (tb x)]
          exact ENNReal.ofReal_le_ofReal (hcon x)
        calc g x = b * (b⁻¹ * g x) := by rw [← mul_assoc, ENNReal.mul_inv_cancel b0 hb, one_mul]
          _ ≤ b * ENNReal.ofReal t := by gcongr
      have h3 : b * ENNReal.ofReal t < b * 1 :=
        ENNReal.mul_lt_mul_right b0 hb (by simpa using ht)
      rw [mul_one] at h3
      exact absurd h1 (not_le.2 h3))
    hl0 hl1
    (by
      intro t ht x y hx hy
      have hx' : ENNReal.ofReal t < a⁻¹ * f x := by
        rw [← ENNReal.ofReal_toReal (ta x)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).2 hx
      have hy' : ENNReal.ofReal t < b⁻¹ * g y := by
        rw [← ENNReal.ofReal_toReal (tb y)]
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans hy)).2 hy
      have e0 : ENNReal.ofReal t = ENNReal.ofReal t ^ l * ENNReal.ofReal t ^ (1 - l) := by
        rw [← ENNReal.rpow_add _ _ (by simpa using ht) ENNReal.ofReal_ne_top]
        simp
      have h1 : ENNReal.ofReal t < (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) := by
        conv_lhs => rw [e0]
        exact ENNReal.mul_lt_mul (ENNReal.rpow_lt_rpow hx' hl0) (ENNReal.rpow_lt_rpow hy' hl1')
      have h2 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ c⁻¹ * h (l * x + (1 - l) * y) := by
        rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
        gcongr
        exact H x y
      have h3 : (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 := by
        calc (a⁻¹ * f x) ^ l * (b⁻¹ * g y) ^ (1 - l) ≤ 1 ^ l * 1 ^ (1 - l) := by
              gcongr
              · exact ua x
              · exact ub y
          _ = 1 := by simp
      have h4 : ENNReal.ofReal t < min (c⁻¹ * h (l * x + (1 - l) * y)) 1 :=
        h1.trans_le (le_min h2 h3)
      rw [← ENNReal.ofReal_toReal (tc _)] at h4
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).1 h4)
  simp only [ENNReal.ofReal_toReal (ta _), ENNReal.ofReal_toReal (tb _),
    ENNReal.ofReal_toReal (tc _)] at key
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg] at key
  have k2 : c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)) ≤ c⁻¹ * ∫⁻ x, h x := by
    calc c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))
        = (a⁻¹ * ∫⁻ x, f x) ^ l * (b⁻¹ * ∫⁻ x, g x) ^ (1 - l) := by
          rw [rpow_mul_pair _ _ _ _ hl0 hl1, ← cinv]
      _ ≤ _ := amgm _ _ hl0 hl1
      _ ≤ ∫⁻ x, min (c⁻¹ * h x) 1 := key
      _ ≤ ∫⁻ x, c⁻¹ * h x := lintegral_mono fun x => min_le_left _ _
      _ = c⁻¹ * ∫⁻ x, h x := lintegral_const_mul _ hh
  calc (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l)
      = c * (c⁻¹ * ((∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]
    _ ≤ c * (c⁻¹ * ∫⁻ x, h x) := by gcongr
    _ = ∫⁻ x, h x := by rw [← mul_assoc, ENNReal.mul_inv_cancel c0 ct, one_mul]

/-- Measurable, bounded, with bounded support. -/
def Nice {n : ℕ} (f : (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  Measurable f ∧ (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x, f x ≤ C) ∧
    ∃ R : ℝ, ∀ x, f x ≠ 0 → ∀ i, x i ∈ Icc (-R) R

/-- The Prekopa-Leindler inequality, by induction on the dimension. -/
lemma pl_n {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) : ∀ (n : ℕ) (f g h : (Fin n → ℝ) → ℝ≥0∞),
    Nice f → Nice g → Measurable h →
    (∀ x y, f x ^ l * g y ^ (1 - l) ≤ h (l • x + (1 - l) • y)) →
    (∫⁻ x, f x) ^ l * (∫⁻ x, g x) ^ (1 - l) ≤ ∫⁻ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h _ _ _ H
    have hv : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by simp [volume_pi]
    have hI : ∀ F : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, F x = F 0 := by
      intro F
      rw [lintegral_unique, hv, mul_one]
      exact congrArg F (Subsingleton.elim _ _)
    rw [hI, hI, hI]
    simpa using H 0 0
  | succ n ih =>
    intro f g h hf hg hh H
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have e0 : ∀ (s : ℝ) (y : Fin n → ℝ), e.symm (s, y) 0 = s := fun s y =>
      congrArg Prod.fst (e.apply_symm_apply (s, y))
    have e1 : ∀ (s : ℝ) (y : Fin n → ℝ) (i : Fin n), e.symm (s, y) i.succ = y i := fun s y i =>
      congrFun (congrArg Prod.snd (e.apply_symm_apply (s, y))) i
    have red : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        ∫⁻ x, F x = ∫⁻ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := by
      intro F hF
      rw [← (he.symm e).lintegral_comp hF, Measure.volume_eq_prod]
      exact lintegral_prod (fun z => F (e.symm z)) (hF.comp e.symm.measurable).aemeasurable
    have meas : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Measurable F →
        Measurable fun s : ℝ => ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) := fun F hF =>
      (hF.comp e.symm.measurable).lintegral_prod_right'
    have slice : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∀ s : ℝ,
        Nice fun y : Fin n → ℝ => F (e.symm (s, y)) := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩ s
      refine ⟨m.comp (e.symm.measurable.comp measurable_prodMk_left), ⟨C, hC, fun y => bC _⟩,
        R, fun y hy i => ?_⟩
      have := hR _ hy i.succ
      rwa [e1] at this
    have bound : ∀ F : (Fin (n + 1) → ℝ) → ℝ≥0∞, Nice F → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        ∀ s : ℝ, ∫⁻ y : Fin n → ℝ, F (e.symm (s, y)) ≤ C := by
      rintro F ⟨m, ⟨C, hC, bC⟩, R, hR⟩
      refine ⟨C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)),
        ENNReal.mul_ne_top hC isCompact_Icc.measure_lt_top.ne, fun s => ?_⟩
      calc ∫⁻ y : Fin n → ℝ, F (e.symm (s, y))
          ≤ ∫⁻ y : Fin n → ℝ, (Icc (fun _ : Fin n => -R) (fun _ => R)).indicator (fun _ => C) y := by
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ Icc (fun _ : Fin n => -R) (fun _ => R)
            · rw [indicator_of_mem hy]; exact bC _
            · rw [indicator_of_notMem hy]
              by_contra hne
              apply hy
              have h2 := hR _ (fun h0 => hne (h0 ▸ le_refl _))
              refine ⟨fun i => ?_, fun i => ?_⟩
              · have := (h2 i.succ).1; rwa [e1] at this
              · have := (h2 i.succ).2; rwa [e1] at this
        _ = C * volume (Icc (fun _ : Fin n => -R) (fun _ => R)) :=
            lintegral_indicator_const measurableSet_Icc _
    obtain ⟨Cf, hCf, bf⟩ := bound f hf
    obtain ⟨Cg, hCg, bg⟩ := bound g hg
    rw [red f hf.1, red g hg.1, red h hh]
    refine pl_one (meas f hf.1) (meas g hg.1) (meas h hh) hCf hCg bf bg hl0 hl1 ?_
    intro s r
    refine ih _ _ _ (slice f hf s) (slice g hg r)
      (hh.comp (e.symm.measurable.comp measurable_prodMk_left)) ?_
    intro x y
    have lin : e.symm (l * s + (1 - l) * r, l • x + (1 - l) • y) =
        l • e.symm (s, x) + (1 - l) • e.symm (r, y) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1]
    rw [lin]
    exact H _ _

/-- Multiplicative Brunn-Minkowski inequality for compact sets. -/
lemma bm_mul_pi {n : ℕ} {A B : Set (Fin n → ℝ)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have nice : ∀ A : Set (Fin n → ℝ), IsCompact A → Nice (A.indicator (fun _ => (1 : ℝ≥0∞))) := by
    intro A hA
    obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
    refine ⟨measurable_const.indicator hA.measurableSet, ⟨1, ENNReal.one_ne_top, fun x => ?_⟩,
      R, fun x hx i => ?_⟩
    · exact indicator_le_self' (fun _ _ => zero_le) x
    · have hxA : x ∈ A := by
        by_contra hn
        exact hx (indicator_of_notMem hn _)
      have h1 := (norm_le_pi_norm x i).trans (hR x hxA)
      exact abs_le.1 h1
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  have key := pl_n hl0 hl1 n _ _ ((l • A + (1 - l) • B).indicator (fun _ => (1 : ℝ≥0∞)))
    (nice A hA) (nice B hB) (measurable_const.indicator hS.measurableSet) (by
      intro x y
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem
            (Set.add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))]
          simp
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (sub_pos.2 hl1), mul_zero]
          exact zero_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hl0, zero_mul]
        exact zero_le)
  simpa [lintegral_indicator_const, hA.measurableSet, hB.measurableSet, hS.measurableSet] using key


lemma vol_ofLp {n : ℕ} {A : Set (E n)} (hA : MeasurableSet A) :
    volume ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = volume A := by
  have h : ((WithLp.ofLp : E n → (Fin n → ℝ)) '' A) = (WithLp.toLp 2 : (Fin n → ℝ) → E n) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  rw [h]
  exact (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hA.nullMeasurableSet

/-- Multiplicative Brunn-Minkowski inequality in Euclidean space. -/
lemma bm_mul {n : ℕ} {A B : Set (E n)} (hA : IsCompact A) (hB : IsCompact B)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B) := by
  have hc : Continuous (WithLp.ofLp : E n → (Fin n → ℝ)) := PiLp.continuous_ofLp 2 _
  have hS : IsCompact (l • A + (1 - l) • B) := (hA.smul l).add (hB.smul (1 - l))
  rw [← vol_ofLp hA.measurableSet, ← vol_ofLp hB.measurableSet, ← vol_ofLp hS.measurableSet]
  refine (bm_mul_pi (hA.image hc) (hB.image hc) hl0 hl1).trans (measure_mono ?_)
  rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, _, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  exact ⟨l • a + (1 - l) • b,
    Set.add_mem_add (smul_mem_smul_set ha) (smul_mem_smul_set hb), rfl⟩

/-- Brunn-Minkowski inequality for the sum of a compact set and a ball, in differentiated form. -/
lemma bm_ball {n : ℕ} (hn : n ≠ 0) {A : Set (E n)} (hA : IsCompact A) (h0 : volume A ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    volume A + ENNReal.ofReal ((n : ℝ) * r *
        (volume (Metric.closedBall (0 : E n) 1)).toReal ^ ((n : ℝ)⁻¹) *
        (volume A).toReal ^ (((n : ℝ) - 1) / n)) ≤
      volume (A + Metric.closedBall (0 : E n) r) := by
  have hAt : volume A ≠ ⊤ := hA.measure_lt_top.ne
  have hBt : volume (Metric.closedBall (0 : E n) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hB0 : volume (Metric.closedBall (0 : E n) 1) ≠ 0 :=
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  obtain ⟨a, ha⟩ : ∃ a, a = (volume A).toReal := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (volume (Metric.closedBall (0 : E n) 1)).toReal := ⟨_, rfl⟩
  have a0 : 0 < a := ha ▸ ENNReal.toReal_pos h0 hAt
  have w0 : 0 < w := hw ▸ ENNReal.toReal_pos hB0 hBt
  have eA : volume A = ENNReal.ofReal a := by rw [ha, ENNReal.ofReal_toReal hAt]
  have eB : volume (Metric.closedBall (0 : E n) 1) = ENNReal.ofReal w := by
    rw [hw, ENNReal.ofReal_toReal hBt]
  rw [← ha, ← hw]
  obtain ⟨α, hα⟩ : ∃ α, α = a ^ ((n : ℝ)⁻¹) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = r * w ^ ((n : ℝ)⁻¹) := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ Real.rpow_pos_of_pos a0 _
  have β0 : 0 < β := hβ ▸ mul_pos hr (Real.rpow_pos_of_pos w0 _)
  have αn : α ^ n = a := by rw [hα]; exact Real.rpow_inv_natCast_pow a0.le hn
  have βn : β ^ n = r ^ n * w := by
    rw [hβ, mul_pow, Real.rpow_inv_natCast_pow w0.le hn]
  have s0 : 0 < α + β := add_pos α0 β0
  have hsm : ∀ (c : ℝ) (S : Set (E n)), 0 < c →
      volume (c • S) = ENNReal.ofReal (c ^ n) * volume S := by
    intro c S hc
    rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hc n)]
  have v1 : volume (α⁻¹ • A) = 1 := by
    rw [hsm _ _ (inv_pos.2 α0), eA, ← ENNReal.ofReal_mul (by positivity), inv_pow, αn,
      inv_mul_cancel₀ a0.ne', ENNReal.ofReal_one]
  have v2 : volume (β⁻¹ • Metric.closedBall (0 : E n) r) = 1 := by
    rw [hsm _ _ (inv_pos.2 β0), Measure.addHaar_closedBall' _ _ hr.le, finrank_euclideanSpace_fin,
      eB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_pow, βn,
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have l0 : 0 < α / (α + β) := div_pos α0 s0
  have l1 : α / (α + β) < 1 := (div_lt_one s0).2 (by linarith)
  have hBc : IsCompact (Metric.closedBall (0 : E n) r) := isCompact_closedBall _ _
  have key := bm_mul (hA.smul α⁻¹) (hBc.smul β⁻¹) l0 l1
  rw [v1, v2, ENNReal.one_rpow, ENNReal.one_rpow, one_mul] at key
  have hsub : ((α / (α + β)) • (α⁻¹ • A) + (1 - α / (α + β)) • (β⁻¹ • Metric.closedBall (0 : E n) r)) ⊆
      (α + β)⁻¹ • (A + Metric.closedBall (0 : E n) r) := by
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x + y, Set.add_mem_add hx hy, ?_⟩
    have e1 : α / (α + β) * α⁻¹ = (α + β)⁻¹ := by field_simp
    have e2 : (1 - α / (α + β)) * β⁻¹ = (α + β)⁻¹ := by field_simp; ring
    simp only [smul_smul, e1, e2, smul_add]
  have k2 : 1 ≤ ENNReal.ofReal (((α + β)⁻¹) ^ n) * volume (A + Metric.closedBall (0 : E n) r) := by
    rw [← hsm _ _ (inv_pos.2 s0)]
    exact key.trans (measure_mono hsub)
  have k3 : ENNReal.ofReal ((α + β) ^ n) ≤ volume (A + Metric.closedBall (0 : E n) r) := by
    calc ENNReal.ofReal ((α + β) ^ n) = ENNReal.ofReal ((α + β) ^ n) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal ((α + β) ^ n) *
          (ENNReal.ofReal (((α + β)⁻¹) ^ n) * volume (A + Metric.closedBall (0 : E n) r)) := by gcongr
      _ = volume (A + Metric.closedBall (0 : E n) r) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_pow,
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  refine le_trans ?_ k3
  rw [eA, ← ENNReal.ofReal_add a0.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have b1 : 1 + (n : ℝ) * (β / α) ≤ (1 + β / α) ^ n :=
    one_add_mul_le_pow (by have := div_pos β0 α0; linarith) n
  have b2 : (α + β) ^ n = α ^ n * (1 + β / α) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  have b3 : α ^ n * (1 + (n : ℝ) * (β / α)) ≤ (α + β) ^ n := by
    rw [b2]; gcongr
  refine le_trans (le_of_eq ?_) b3
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have b4 : a ^ ((((m.succ : ℕ) : ℝ) - 1) / ((m.succ : ℕ) : ℝ)) = α ^ m := by
    rw [hα, ← Real.rpow_natCast, ← Real.rpow_mul a0.le]
    congr 1
    push_cast
    field_simp
    ring
  rw [b4, mul_add, mul_one, αn, hβ]
  have e5 : a * (((m.succ : ℕ) : ℝ) * (r * w ^ (((m.succ : ℕ) : ℝ))⁻¹ / α)) =
      ((m.succ : ℕ) : ℝ) * r * w ^ (((m.succ : ℕ) : ℝ))⁻¹ * α ^ m := by
    rw [← αn, pow_succ]
    field_simp
  rw [e5]

/-- First order expansion, uniform in the base point. -/
lemma pointwise {m : ℕ} {u : E m → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) {ε : ℝ}
    (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ z y : E m, ‖y‖ ≤ r → |u (z + y)| ≤ |u z| + r * (‖fderiv ℝ u z‖ + ε) := by
  have hcont : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have huc : UniformContinuous (fderiv ℝ u) := (hc.fderiv ℝ).uniformContinuous_of_continuous hcont
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 huc ε hε
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun z y hy => ?_⟩
  have hyδ : ‖y‖ < δ := lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have h1 := (convex_ball z δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := u)
    (φ := fderiv ℝ u z) (C := ε) (x := z) (y := z + y) (fun x _ => hd x)
    (fun x hx => by
      have h := H (mem_ball.1 hx)
      rw [dist_eq_norm] at h
      exact h.le) (mem_ball_self hδ) (by simpa [mem_ball, dist_eq_norm] using hyδ)
  rw [add_sub_cancel_left] at h1
  have h2 : ‖fderiv ℝ u z y‖ ≤ ‖fderiv ℝ u z‖ * ‖y‖ := (fderiv ℝ u z).le_opNorm y
  have h3 : |u (z + y)| ≤ |u z| + ‖fderiv ℝ u z y‖ + ‖u (z + y) - u z - fderiv ℝ u z y‖ := by
    have e : u (z + y) = u z + fderiv ℝ u z y + (u (z + y) - u z - fderiv ℝ u z y) := by ring
    calc |u (z + y)| = ‖u z + fderiv ℝ u z y + (u (z + y) - u z - fderiv ℝ u z y)‖ := by
          rw [← e]; rfl
      _ ≤ _ := norm_add₃_le
  have h4 : (‖fderiv ℝ u z‖ + ε) * ‖y‖ ≤ (‖fderiv ℝ u z‖ + ε) * min (δ / 2) 1 := by gcongr
  nlinarith

/-- Integrated Brunn-Minkowski inequality over the superlevel sets. -/
lemma level {m : ℕ} (hm : 2 ≤ m) {u : E m → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ENNReal.ofReal ((m : ℝ) * (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹)) *
      ∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m) ≤
        ∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖ := by
  set c : ℝ := (m : ℝ) * (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹) with hcdef
  have c0 : 0 ≤ c := by positivity
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have p0 : 0 < ((m : ℝ) - 1) / m := by apply div_pos <;> linarith
  have huc : Continuous u := hu.continuous
  have hcdf : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  obtain ⟨K, hKdef⟩ : ∃ K, K = cthickening 1 (tsupport u) := ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ IsCompact.cthickening hc
  have hKv : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hsupp : ∀ s : ℝ, 0 < s → ∀ x, s ≤ |u x| → x ∈ tsupport u := fun s hs x hx =>
    subset_tsupport u fun h0 => by
      rw [h0, abs_zero] at hx; linarith
  have hAc : ∀ s : ℝ, 0 < s → IsCompact {x | s ≤ |u x|} := fun s hs =>
    IsCompact.of_isClosed_subset hc (isClosed_le continuous_const huc.abs) (hsupp s hs)
  have hfin : ∫⁻ x, ENNReal.ofReal |u x| ≠ ⊤ :=
    (huc.abs.integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => |t|) abs_zero)).lintegral_lt_top.ne
  have mA : Measurable fun s : ℝ => volume {x | s ≤ |u x|} :=
    Antitone.measurable fun s t hst => measure_mono fun x hx => le_trans hst hx
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal c *
      (∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m)) ≤
      (∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖) + ENNReal.ofReal ε * volume K := by
    intro ε hε
    obtain ⟨r, r0, r1, hr⟩ := pointwise hu hc hε
    obtain ⟨W, hW⟩ : ∃ W : E m → ℝ, W = K.indicator (fun z => r * (‖fderiv ℝ u z‖ + ε)) := ⟨_, rfl⟩
    have W0 : ∀ z, 0 ≤ W z := fun z => hW ▸ indicator_nonneg (fun z _ => by positivity) z
    have Wm : Measurable W := by
      rw [hW]
      exact (Continuous.measurable (by fun_prop)).indicator hK.measurableSet
    have hlev : ∀ s ∈ Ioi (0 : ℝ), volume {x | s ≤ |u x|} +
        ENNReal.ofReal (r * c) * volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m) ≤
        volume {x | s ≤ |u x| + W x} := by
      intro s hs
      by_cases h0 : volume {x | s ≤ |u x|} = 0
      · simp [h0, ENNReal.zero_rpow_of_pos p0]
      · have hb := bm_ball (by omega : m ≠ 0) (hAc s hs) h0 r0
        have hAt : volume {x | s ≤ |u x|} ≠ ⊤ := (hAc s hs).measure_lt_top.ne
        have e : ENNReal.ofReal ((m : ℝ) * r *
            (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹) *
            (volume {x | s ≤ |u x|}).toReal ^ (((m : ℝ) - 1) / m)) =
            ENNReal.ofReal (r * c) * volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m) := by
          rw [show (m : ℝ) * r * (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹) *
              (volume {x | s ≤ |u x|}).toReal ^ (((m : ℝ) - 1) / m) =
              (r * c) * (volume {x | s ≤ |u x|}).toReal ^ (((m : ℝ) - 1) / m) by rw [hcdef]; ring,
            ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg p0.le, ENNReal.ofReal_toReal hAt]
        rw [← e]
        refine hb.trans (measure_mono ?_)
        rintro _ ⟨a, ha, b, hb', rfl⟩
        have hb1 : ‖b‖ ≤ r := mem_closedBall_zero_iff.1 hb'
        have h1 := hr (a + b) (-b) (by rwa [norm_neg])
        rw [add_neg_cancel_right] at h1
        have haK : a + b ∈ K := by
          rw [hKdef]
          refine mem_cthickening_of_dist_le _ a _ _ (hsupp s hs a ha) ?_
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hb1.trans r1
        change s ≤ |u (a + b)| + W (a + b)
        rw [hW, indicator_of_mem haK]
        exact le_trans ha h1
    have L1 : ∫⁻ x, ENNReal.ofReal |u x| = ∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} :=
      lintegral_eq_lintegral_meas_le volume (Eventually.of_forall fun x => abs_nonneg _)
        huc.abs.aemeasurable
    have L2 : ∫⁻ x, ENNReal.ofReal (|u x| + W x) =
        ∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x| + W x} :=
      lintegral_eq_lintegral_meas_le volume
        (Eventually.of_forall fun x => add_nonneg (abs_nonneg _) (W0 x))
        (huc.abs.measurable.add Wm).aemeasurable
    have L3 : (∫⁻ x, ENNReal.ofReal |u x|) + ENNReal.ofReal (r * c) *
        (∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m)) ≤
        (∫⁻ x, ENNReal.ofReal |u x|) + ∫⁻ x, ENNReal.ofReal (W x) := by
      calc _ = ∫⁻ s in Ioi (0 : ℝ), (volume {x | s ≤ |u x|} +
              ENNReal.ofReal (r * c) * volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m)) := by
            rw [lintegral_add_left mA, lintegral_const_mul _ (mA.pow_const _), L1]
        _ ≤ ∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x| + W x} :=
            setLIntegral_mono' measurableSet_Ioi hlev
        _ = ∫⁻ x, ENNReal.ofReal (|u x| + W x) := L2.symm
        _ = _ := by
            rw [← lintegral_add_left huc.abs.measurable.ennreal_ofReal]
            exact lintegral_congr fun x => ENNReal.ofReal_add (abs_nonneg _) (W0 x)
    have L4 := (ENNReal.add_le_add_iff_left hfin).1 L3
    have L5 : ∫⁻ x, ENNReal.ofReal (W x) ≤ ENNReal.ofReal r *
        ((∫⁻ x, ENNReal.ofReal ‖fderiv ℝ u x‖) + ENNReal.ofReal ε * volume K) := by
      calc ∫⁻ x, ENNReal.ofReal (W x) ≤ ∫⁻ x, ENNReal.ofReal r *
              (ENNReal.ofReal ‖fderiv ℝ u x‖ + K.indicator (fun _ => ENNReal.ofReal ε) x) := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ K
            · rw [hW, indicator_of_mem hx, indicator_of_mem hx, ENNReal.ofReal_mul r0.le,
                ENNReal.ofReal_add (norm_nonneg _) hε.le]
            · rw [hW, indicator_of_notMem hx, ENNReal.ofReal_zero]
              exact zero_le
        _ = _ := by
            have hmd : Measurable fun x => ENNReal.ofReal ‖fderiv ℝ u x‖ :=
              hcdf.norm.measurable.ennreal_ofReal
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmd, lintegral_indicator_const hK.measurableSet]
    rw [ENNReal.ofReal_mul r0.le, mul_assoc] at L4
    exact (ENNReal.mul_le_mul_iff_right (by simpa using r0) ENNReal.ofReal_ne_top).1 (L4.trans L5)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  have hδ' : (0 : ℝ) < δ := hδ
  have hV : 0 < (volume K).toReal + 1 := by positivity
  refine (key (δ / ((volume K).toReal + 1)) (by positivity)).trans ?_
  gcongr
  calc ENNReal.ofReal (δ / ((volume K).toReal + 1)) * volume K
      = ENNReal.ofReal (δ / ((volume K).toReal + 1) * (volume K).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKv]
    _ ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_mul_eq_mul_div, div_le_iff₀ hV]
        nlinarith
    _ = δ := ENNReal.ofReal_coe_nnreal

/-- `‖u‖_q ≤ ∫ vol {s ≤ |u|}^{1/q} ds`, by Tonelli and Hölder. -/
lemma layer {m : ℕ} (hm : 2 ≤ m) {u : E m → ℝ} (huc : Continuous u) (hc : HasCompactSupport u) :
    ∫⁻ x, ENNReal.ofReal |u x| ^ ((m : ℝ) / ((m : ℝ) - 1)) ≤
      (∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m)) ^
        ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmp : (0 : ℝ) < m := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (m : ℝ) / ((m : ℝ) - 1) := ⟨_, rfl⟩
  have hqi : ((m : ℝ) - 1) / m = 1 / q := by rw [hq, one_div_div]
  have hq1 : q - 1 = 1 / ((m : ℝ) - 1) := by rw [hq]; field_simp; ring
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : 0 ≤ q - 1 := by rw [hq1]; positivity
  rw [hqi, ← hq]
  obtain ⟨v, hv⟩ : ∃ v : E m → ℝ≥0∞, v = fun x => ENNReal.ofReal |u x| := ⟨_, rfl⟩
  have hvx : ∀ x, ENNReal.ofReal |u x| = v x := fun x => by rw [hv]
  have vm : Measurable v := hv ▸ huc.abs.measurable.ennreal_ofReal
  simp only [hvx]
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ x, v x ^ q := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (1 / q) := ⟨_, rfl⟩
  rw [← hI, ← hL]
  have Ifin : I ≠ ⊤ := by
    have h1 : ∀ x, v x ^ q = ENNReal.ofReal (|u x| ^ q) := fun x => by
      rw [hv]; exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) q0.le
    simp only [hI, h1]
    exact ((huc.abs.rpow_const fun x => Or.inr q0.le).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => |t| ^ q) (by simp [Real.zero_rpow q0.ne']))).lintegral_lt_top.ne
  rcases eq_or_ne I 0 with h0 | h0
  · rw [h0]; exact zero_le
  have conj : (m : ℝ).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    rw [hq]; field_simp; ring
  obtain ⟨S, hS⟩ : ∃ S : Set (E m × ℝ), S = {p | p.2 ≤ |u p.1|} := ⟨_, rfl⟩
  have Sm : MeasurableSet S :=
    hS ▸ measurableSet_le measurable_snd (huc.abs.measurable.comp measurable_fst)
  have e1 : ∀ x, v x ^ q = ∫⁻ s in Ioi (0 : ℝ), v x ^ (q - 1) * S.indicator 1 (x, s) := by
    intro x
    have h1 : ∀ s : ℝ, S.indicator (1 : E m × ℝ → ℝ≥0∞) (x, s) = (Iic |u x|).indicator 1 s := by
      intro s; simp [hS, indicator]
    simp only [h1]
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iic),
      lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero, hvx]
    calc v x ^ q = v x ^ ((q - 1) + 1) := by rw [sub_add_cancel]
      _ = v x ^ (q - 1) * v x ^ (1 : ℝ) := ENNReal.rpow_add_of_nonneg _ _ q1 zero_le_one
      _ = _ := by rw [ENNReal.rpow_one]
  have main : I ≤ I ^ (1 / (m : ℝ)) * L := by
    calc I = ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), v x ^ (q - 1) * S.indicator 1 (x, s) := by
          rw [hI]; exact lintegral_congr e1
      _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x, v x ^ (q - 1) * S.indicator 1 (x, s) := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact ((vm.comp measurable_fst).pow_const _).mul (measurable_one.indicator Sm)
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), I ^ (1 / (m : ℝ)) * volume {x | s ≤ |u x|} ^ (1 / q) := by
          refine lintegral_mono fun s => ?_
          have As : MeasurableSet {x | s ≤ |u x|} := measurableSet_le measurable_const huc.abs.measurable
          have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume conj
            (f := fun x => v x ^ (q - 1)) (g := {x | s ≤ |u x|}.indicator 1)
            (vm.pow_const _).aemeasurable (measurable_one.indicator As).aemeasurable
          have h3 : ∀ x, (v x ^ (q - 1)) ^ (m : ℝ) = v x ^ q := fun x => by
            rw [← ENNReal.rpow_mul, hq1, hq, one_div_mul_eq_div]
          have h4 : ∀ x, ({x | s ≤ |u x|}.indicator (1 : E m → ℝ≥0∞) x) ^ q =
              {x | s ≤ |u x|}.indicator 1 x := fun x => by
            by_cases hx : x ∈ {x | s ≤ |u x|}
            · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.one_rpow]
            · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos q0]
          simp only [h3, h4, lintegral_indicator_one As, ← hI] at h2
          refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h2
          simp [hS, indicator]
      _ = _ := by
          have mA : Measurable fun s : ℝ => volume {x | s ≤ |u x|} :=
            Antitone.measurable fun s t hst => measure_mono fun x hx => le_trans hst hx
          rw [hL, lintegral_const_mul _ (mA.pow_const _)]
  have h5 : I ^ (1 - 1 / (m : ℝ)) ≤ L := by
    rw [ENNReal.rpow_sub _ _ h0 Ifin, ENNReal.rpow_one]
    exact ENNReal.div_le_of_le_mul' main
  calc I = (I ^ (1 - 1 / (m : ℝ))) ^ q := by
        rw [← ENNReal.rpow_mul, show (1 - 1 / (m : ℝ)) * q = 1 by rw [hq]; field_simp,
          ENNReal.rpow_one]
    _ ≤ L ^ q := by gcongr

end IsoK

theorem sobolev {m : ℕ} (hm : 2 ≤ m) (u : E m → ℝ) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫⁻ x, ENNReal.ofReal |u x| ^ ((m : ℝ) / ((m : ℝ) - 1))) ≤
      (ENNReal.ofReal (((m : ℝ) * (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹))⁻¹ *
        ∫ x, ‖fderiv ℝ u x‖)) ^ ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hm1 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hw : 0 < (volume (closedBall (0 : E m) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
  have h := IsoK.level hm hu hc
  have hq0 : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
  refine (IsoK.layer hm hu.continuous hc).trans (ENNReal.rpow_le_rpow ?_ hq0)
  have c0 : 0 < (m : ℝ) * (volume (closedBall (0 : E m) 1)).toReal ^ ((m : ℝ)⁻¹) := by positivity
  have hint : Integrable fun x => ‖fderiv ℝ u x‖ :=
    ((hu.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)).norm
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => norm_nonneg _),
    ENNReal.ofReal_inv_of_pos c0]
  calc _ = _ := by
        rw [← one_mul (∫⁻ s in Ioi (0 : ℝ), volume {x | s ≤ |u x|} ^ (((m : ℝ) - 1) / m)),
          ← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top, mul_assoc]
    _ ≤ _ := by gcongr

namespace DetC
-- Source: https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Matrix/PosSemidef/Determinant.lean
-- (with Spectrum.lean and Sqrt.lean from the same library)
section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem one_le_det_one_add {B : Matrix ι ι ℝ} (hB : B.PosSemidef) : 1 ≤ (1 + B).det := by
  have key : 1 + B = conjStarAlgAut ℝ _ hB.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun j => 1 + hB.isHermitian.eigenvalues j) := by
    have h : (Matrix.diagonal fun j => 1 + hB.isHermitian.eigenvalues j) =
        1 + Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h, map_add, map_one, ← hB.isHermitian.spectral_theorem]
  rw [key, conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul,
    mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.property, det_one, one_mul, det_diagonal]
  calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun i _ =>
        le_add_of_nonneg_right (hB.eigenvalues_nonneg i)

theorem det_le_det_add {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ≤ (A + B).det := by
  by_cases hdet : A.det = 0
  · rw [hdet]
    exact (hA.add hB).det_nonneg
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  let N := CFC.sqrt B * A⁻¹ * CFC.sqrt B
  have hroot : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [hroot.eq] using hA.inv.mul_mul_conjTranspose_same (CFC.sqrt B)
  have hpencil : (1 + N).det = (1 + A⁻¹ * B).det := by
    rw [det_one_add_mul_comm, ← Matrix.mul_assoc, hsq, det_one_add_mul_comm]
  have hfactor : A + B = A * (1 + A⁻¹ * B) := by
    simp [mul_add, ← Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]
  calc
    A.det = A.det * 1 := (mul_one _).symm
    _ ≤ A.det * (1 + N).det :=
      mul_le_mul_of_nonneg_left (one_le_det_one_add hN) hA.det_nonneg
    _ = (A + B).det := by rw [hpencil, hfactor, det_mul]

end

lemma inner_sum {m : ℕ} (u v : E m) : ⟪u, v⟫_ℝ = ∑ k, u k * v k := by
  simp [PiLp.inner_apply, mul_comm]

end DetC

open DetC in
theorem jac_bound {m n : ℕ} (x : E m) (hx : ‖x‖ = 1) (T : E m →L[ℝ] E n) (p : E n →L[ℝ] E m)
    (hp : ‖p‖ ≤ 1) (X : E m) :
    |Matrix.det (fun i j : Fin m =>
        (p (T (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - x j • x)) + x j • X) i)| ≤
      ‖X‖ * Real.sqrt (Matrix.det (fun i j : Fin m =>
        ⟪T (WithLp.toLp 2 (Pi.single i (1 : ℝ)) - x i • x),
          T (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - x j • x)⟫_ℝ + x i * x j)) := by
  classical
  let t : Fin m → E n := fun j => T (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - x j • x)
  let A : E m →ₗ[ℝ] E m :=
    (p.comp (T.comp (ContinuousLinearMap.id ℝ (E m) - (innerSL ℝ x).smulRight x))).toLinearMap
  have hAx : A x = 0 := by
    simp [A, hx]
  have hAe : ∀ j, A (WithLp.toLp 2 (Pi.single j (1 : ℝ))) = p (t j) := by
    intro j
    have h1 : ⟪x, WithLp.toLp 2 (Pi.single j (1 : ℝ))⟫_ℝ = x j := by
      rw [inner_sum]; simp [Pi.single_apply]
    have h2 : A (WithLp.toLp 2 (Pi.single j (1 : ℝ))) =
        p (T (WithLp.toLp 2 (Pi.single j (1 : ℝ)) -
          ⟪x, WithLp.toLp 2 (Pi.single j (1 : ℝ))⟫_ℝ • x)) := rfl
    rw [h2, h1]
  obtain ⟨ν, hν1, hν⟩ : ∃ ν : E m, ‖ν‖ = 1 ∧ ∀ v, ⟪ν, A v⟫_ℝ = 0 := by
    have hx0 : x ≠ 0 := by
      intro h; simp [h] at hx
    have hnsurj : LinearMap.range A ≠ ⊤ := by
      intro h
      have hinj := LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 h)
      exact hx0 (hinj (by rw [hAx, map_zero]))
    have h3 : (LinearMap.range A)ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
    refine ⟨‖u‖⁻¹ • u, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hu0, fun v => ?_⟩
    rw [inner_smul_left, (Submodule.mem_orthogonal' _ _).1 hu (A v) (LinearMap.mem_range_self A v),
      mul_zero]
  have hνt : ∀ j, ⟪ν, p (t j)⟫_ℝ = 0 := fun j => by rw [← hAe]; exact hν _
  have hνν : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν1]; norm_num
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => (p (t j) + x j • ν) i
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ⟪t i, t j⟫_ℝ + x i * x j
  have hfac : (Matrix.of fun i j : Fin m => (p (t j) + x j • X) i) =
      (1 + Matrix.replicateCol Unit (fun i => (X - ν) i) *
        Matrix.replicateRow Unit (fun i => ν i)) * M := by
    ext i j
    have h4 : ∑ k, ν k * M k j = x j := by
      have h5 : ∑ k, ν k * M k j = ⟪ν, p (t j) + x j • ν⟫_ℝ := by rw [inner_sum]; rfl
      rw [h5, inner_add_right, hνt, inner_smul_right, hνν]; ring
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.mul_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.replicateCol_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.replicateRow_apply]
    rw [h4]
    simp [M]
    ring
  have hdet1 : Matrix.det (Matrix.of fun i j : Fin m => (p (t j) + x j • X) i) =
      ⟪ν, X⟫_ℝ * M.det := by
    rw [hfac, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
    congr 1
    have h6 : (fun i => ν i) ⬝ᵥ (fun i => (X - ν) i) = ⟪ν, X - ν⟫_ℝ := by rw [inner_sum]; rfl
    rw [h6, inner_sub_right, hνν]; ring
  have hsq : M.det ^ 2 ≤ G.det := by
    have h1 : (M.transpose * M).det = M.det ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hPSD : (M.transpose * M).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self M
    have hent : ∀ i j, (G - M.transpose * M) i j = ⟪t i, t j⟫_ℝ - ⟪p (t i), p (t j)⟫_ℝ := by
      intro i j
      have h7 : (M.transpose * M) i j = ⟪p (t i) + x i • ν, p (t j) + x j • ν⟫_ℝ := by
        rw [inner_sum]; rfl
      rw [Matrix.sub_apply, h7]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hνt, hνν,
        real_inner_comm ν (p (t i))]
      simp only [G, Matrix.of_apply, conj_trivial, mul_zero, add_zero, zero_add, mul_one]
      ring
    have hdiff : (G - M.transpose * M).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
      · ext i j
        simp only [Matrix.conjTranspose_apply, star_trivial, hent]
        rw [real_inner_comm, real_inner_comm (p (t i))]
      · have h8 : star c ⬝ᵥ (G - M.transpose * M).mulVec c =
            ‖∑ i, c i • t i‖ ^ 2 - ‖p (∑ i, c i • t i)‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, map_sum]
          simp only [map_smul, _root_.sum_inner, _root_.inner_sum, inner_smul_left, inner_smul_right,
            ← Finset.sum_sub_distrib, dotProduct, Matrix.mulVec, hent, Finset.mul_sum, star_trivial,
            Pi.star_apply, conj_trivial]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_comm (t i) (t j), real_inner_comm (p (t i)) (p (t j))]
          ring
        rw [h8, sub_nonneg]
        have h9 : ‖p (∑ i, c i • t i)‖ ≤ ‖∑ i, c i • t i‖ :=
          (p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
        gcongr
    rw [← h1]
    have := det_le_det_add hPSD hdiff
    rwa [add_sub_cancel] at this
  have hgoal : |⟪ν, X⟫_ℝ * M.det| ≤ ‖X‖ * Real.sqrt G.det := by
    rw [abs_mul]
    refine mul_le_mul ?_ (Real.abs_le_sqrt hsq) (abs_nonneg _) (norm_nonneg _)
    calc |⟪ν, X⟫_ℝ| ≤ ‖ν‖ * ‖X‖ := abs_real_inner_le_norm _ _
      _ = ‖X‖ := by rw [hν1, one_mul]
  rw [← hdet1] at hgoal
  exact hgoal

namespace StokesD

noncomputable section BallDiv
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-437410.lean

/-- Divergence of a vector field in an orthonormal basis. -/
def divergence {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (basis : OrthonormalBasis ι ℝ E) (F : E → E) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ


def psi (s : ℝ) : ℝ := Real.smoothTransition (1 - s)

lemma psi_contDiff : ContDiff ℝ 1 psi := by
  unfold psi
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma psi_one {s : ℝ} (h : s ≤ 0) : psi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma psi_zero {s : ℝ} (h : 1 ≤ s) : psi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma psi_nonneg (s : ℝ) : 0 ≤ psi s := Real.smoothTransition.nonneg _

lemma psi_le_one (s : ℝ) : psi s ≤ 1 := Real.smoothTransition.le_one _

lemma psi_antitone : Antitone psi := fun a b h =>
  Real.smoothTransition.monotone (by linarith)

lemma dpsi_nonpos (s : ℝ) : deriv psi s ≤ 0 := psi_antitone.deriv_nonpos

lemma dpsi_cont : Continuous (deriv psi) := psi_contDiff.continuous_deriv le_rfl

lemma dpsi_zero_of_neg {s : ℝ} (h : s < 0) : deriv psi s = 0 := by
  have : psi =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds h] with t ht using psi_one (le_of_lt ht)
  rw [this.deriv_eq]; simp

lemma dpsi_zero_of_gt {s : ℝ} (h : 1 < s) : deriv psi s = 0 := by
  have : psi =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with t ht using psi_zero (le_of_lt ht)
  rw [this.deriv_eq]; simp

lemma dpsi_ne {s : ℝ} (h : deriv psi s ≠ 0) : 0 ≤ s ∧ s ≤ 1 := by
  constructor
  · by_contra hc; exact h (dpsi_zero_of_neg (not_le.1 hc))
  · by_contra hc; exact h (dpsi_zero_of_gt (not_le.1 hc))

/-- radial profile of the weight -/
def kap (ε t : ℝ) : ℝ := -(deriv psi ((t ^ 2 - 1) / ε)) * (2 / ε)

lemma kap_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ kap ε t := by
  unfold kap
  have := dpsi_nonpos ((t ^ 2 - 1) / ε)
  have h2 : 0 < 2 / ε := by positivity
  nlinarith

lemma kap_ne {ε t : ℝ} (hε : 0 < ε) (h : kap ε t ≠ 0) : 1 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 + ε := by
  unfold kap at h
  have h1 : deriv psi ((t ^ 2 - 1) / ε) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  obtain ⟨ha, hb⟩ := dpsi_ne h1
  rw [le_div_iff₀ hε] at ha
  rw [div_le_iff₀ hε] at hb
  constructor <;> linarith

lemma kap_cont (ε : ℝ) : Continuous (kap ε) := by
  unfold kap
  have := dpsi_cont
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phi (ε : ℝ) (x : E) : ℝ := psi ((‖x‖ ^ 2 - 1) / ε)

lemma phi_cont (ε : ℝ) : Continuous (phi (E := E) ε) := by
  unfold phi
  have := psi_contDiff.continuous
  fun_prop

lemma phi_hasFDerivAt (ε : ℝ) (x : E) :
    HasFDerivAt (phi (E := E) ε) ((deriv psi ((‖x‖ ^ 2 - 1) / ε) * (2 / ε)) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (‖y‖ ^ 2 - 1) / ε) ((1 / ε) • (2 • innerSL ℝ x)) x := by
    have := (h1.sub_const 1).const_mul (1 / ε)
    convert this using 1
    all_goals first | rfl | (ext y; field_simp)
  have h3 : HasDerivAt psi (deriv psi ((‖x‖ ^ 2 - 1) / ε)) ((‖x‖ ^ 2 - 1) / ε) :=
    (psi_contDiff.differentiable (by simp) _).hasDerivAt
  have := h3.comp_hasFDerivAt x h2
  have h4 : HasFDerivAt (phi (E := E) ε)
      (deriv psi ((‖x‖ ^ 2 - 1) / ε) • ((1 / ε) • (2 • innerSL ℝ x))) x := this
  refine h4.congr_fderiv ?_
  ext v
  simp
  ring

lemma phi_fderiv (ε : ℝ) (x v : E) :
    fderiv ℝ (phi (E := E) ε) x v = -(kap ε ‖x‖ * ⟪x, v⟫_ℝ) := by
  rw [(phi_hasFDerivAt ε x).fderiv]
  simp [kap]

lemma phi_eq_zero {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) {x : E} (hx : 2 ≤ ‖x‖) : phi ε x = 0 := by
  apply psi_zero
  rw [le_div_iff₀ hε]
  nlinarith

lemma kap_eq_zero {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) {x : E} (hx : 2 ≤ ‖x‖) : kap ε ‖x‖ = 0 := by
  by_contra h
  have := (kap_ne hε h).2
  nlinarith

lemma phi_compact [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) :
    HasCompactSupport (phi (E := E) ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  apply phi_eq_zero hε hε3
  simp at hx; linarith

lemma kap_compact [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1) :
    HasCompactSupport (fun x : E => kap ε ‖x‖) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  apply kap_eq_zero hε hε3
  simp at hx; linarith

variable {ι : Type*} [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

lemma int_mul_phi {G : E → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x => G x * phi ε x) μ :=
  (hG.mul (phi_cont ε)).integrable_of_hasCompactSupport ((phi_compact hε hε1).mul_left)

lemma int_kap_mul {G : E → ℝ} (hG : Continuous G) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x => kap ε ‖x‖ * G x) μ :=
  (((kap_cont ε).comp continuous_norm).mul hG).integrable_of_hasCompactSupport
    ((kap_compact hε hε1).mul_right)

lemma div_cont (basis : OrthonormalBasis ι ℝ E) {F : E → E} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence basis F) := by
  have hcF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  unfold divergence
  fun_prop

lemma ibp (basis : OrthonormalBasis ι ℝ E) {F : E → E} (hF : ContDiff ℝ 1 F) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x, divergence basis F x * phi ε x ∂μ = ∫ x, kap ε ‖x‖ * ⟪F x, x⟫_ℝ ∂μ := by
  have hcF' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hcF : Continuous F := hF.continuous
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have key : ∀ i, ∫ x, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ
      = ∫ x, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ := by
    intro i
    have hd : ∀ x, fderiv ℝ (fun y => ⟪F y, basis i⟫_ℝ) x (basis i)
        = ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ := by
      intro x
      rw [fderiv_inner_apply ℝ (hdF x) (differentiableAt_const _)]
      simp
    have i1 : Integrable (fun x => ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x) μ :=
      int_mul_phi μ (by fun_prop) hε hε1
    have i2 : Integrable (fun x => ⟪F x, basis i⟫_ℝ * -(kap ε ‖x‖ * ⟪x, basis i⟫_ℝ)) μ := by
      have := (int_kap_mul μ (G := fun x => ⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) (by fun_prop)
        hε hε1).neg
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.neg_apply]; ring
    have i3 : Integrable (fun x => ⟪F x, basis i⟫_ℝ * phi ε x) μ :=
      int_mul_phi μ (by fun_prop) hε hε1
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (f := fun y => ⟪F y, basis i⟫_ℝ) (g := phi ε) (v := basis i)
      (by simpa only [hd] using i1) (by simpa only [phi_fderiv] using i2) i3
      (fun x _ => (hdF x).inner ℝ (differentiableAt_const _)) (fun x _ => (phi_hasFDerivAt ε x).differentiableAt)
    simp only [hd, phi_fderiv] at h
    have e1 : (fun x => ⟪F x, basis i⟫_ℝ * -(kap ε ‖x‖ * ⟪x, basis i⟫_ℝ))
        = fun x => -(kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ)) := by
      ext x; ring
    rw [e1, integral_neg] at h
    linarith
  calc ∫ x, divergence basis F x * phi ε x ∂μ
      = ∫ x, ∑ i, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ := by
        congr 1; ext x; simp only [divergence, Finset.sum_mul]
    _ = ∑ i, ∫ x, ⟪fderiv ℝ F x (basis i), basis i⟫_ℝ * phi ε x ∂μ :=
        integral_finsetSum _ (fun i _ => int_mul_phi μ (by fun_prop) hε hε1)
    _ = ∑ i, ∫ x, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ := by
        simp only [key]
    _ = ∫ x, ∑ i, kap ε ‖x‖ * (⟪F x, basis i⟫_ℝ * ⟪x, basis i⟫_ℝ) ∂μ :=
        (integral_finsetSum _ (fun i _ => int_kap_mul μ (by fun_prop) hε hε1)).symm
    _ = ∫ x, kap ε ‖x‖ * ⟪F x, x⟫_ℝ ∂μ := by
        congr 1; ext x
        rw [← Finset.mul_sum, ← basis.sum_inner_mul_inner (F x) x]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_comm x (basis i)]

def eps (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

lemma eps_le (m : ℕ) : eps m ≤ 1 := by
  unfold eps
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma eps_small {d : ℝ} (hd : 0 < d) : ∀ᶠ m : ℕ in atTop, eps m < d :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hd)

lemma lhs_lim {G : E → ℝ} (hG : Continuous G) :
    Tendsto (fun m : ℕ => ∫ x, G x * phi (eps m) x ∂μ) atTop
      (𝓝 (∫ x in closedBall (0 : E) 1, G x ∂μ)) := by
  rw [← integral_indicator measurableSet_closedBall]
  apply tendsto_integral_of_dominated_convergence
    (fun x => (closedBall (0 : E) 2).indicator (fun x => ‖G x‖) x)
  · intro m; exact (hG.mul (phi_cont _)).aestronglyMeasurable
  · exact (hG.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  · intro m; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E) 2
    · rw [indicator_of_mem hx, norm_mul]
      have h1 : ‖phi (eps m) x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by have := psi_nonneg ((‖x‖ ^ 2 - 1) / eps m); unfold phi; linarith, psi_le_one _⟩
      nlinarith [norm_nonneg (G x), norm_nonneg (phi (eps m) x)]
    · rw [indicator_of_notMem hx]
      have : 2 ≤ ‖x‖ := by simp at hx; linarith
      simp [phi_eq_zero (eps_pos m) (eps_le m) this]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : E) 1
    · rw [indicator_of_mem hx]
      have h1 : ∀ m, phi (eps m) x = 1 := by
        intro m
        apply psi_one
        apply div_nonpos_of_nonpos_of_nonneg _ (eps_pos m).le
        have : ‖x‖ ≤ 1 := by simpa using hx
        nlinarith [norm_nonneg x]
      simp only [h1, mul_one]
      exact tendsto_const_nhds
    · rw [indicator_of_notMem hx]
      have hx1 : 1 < ‖x‖ := by simpa using hx
      have hd : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eps_small hd] with m hm
      have : phi (eps m) x = 0 := by
        apply psi_zero
        rw [le_div_iff₀ (eps_pos m)]
        linarith
      simp [this]

lemma polar [Nontrivial E] (H : E → ℝ) (a : ℝ → ℝ) :
    ∫ x, H (‖x‖⁻¹ • x) * a ‖x‖ ∂μ =
      (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) *
        ∫ t : Ioi (0 : ℝ), a t ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
  calc ∫ x, H (‖x‖⁻¹ • x) * a ‖x‖ ∂μ
      = ∫ x : ({(0)}ᶜ : Set E), H (‖x.1‖⁻¹ • x.1) * a ‖x.1‖ ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl
          fun x ↦ H (‖x‖⁻¹ • x) * a ‖x‖, restrict_compl_singleton]
    _ = ∫ z, H z.1 * a z.2 ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        simpa using μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => H z.1 * a z.2)
    _ = _ := integral_prod_mul (fun θ : sphere (0 : E) 1 => H θ) (fun t : Ioi (0 : ℝ) => a t)

lemma shell_eq {ε : ℝ} (hε : 0 < ε) (H : E → ℝ) (x : E) :
    kap ε ‖x‖ * (‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) = H (‖x‖⁻¹ • x) * (kap ε ‖x‖ * ‖x‖ ^ 2) := by
  by_cases h : kap ε ‖x‖ = 0
  · simp [h]
  · have h1 := (kap_ne hε h).1
    have : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    rw [max_eq_left this]; ring

def cc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) : ℝ :=
  ∫ t : Ioi (0 : ℝ), kap (eps m) t * (t : ℝ) ^ 2
    ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1))

lemma polar_kap [Nontrivial E] (m : ℕ) (H : E → ℝ) :
    ∫ x, kap (eps m) ‖x‖ * (‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) ∂μ =
      (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) * cc E m := by
  unfold cc
  rw [← polar μ H (fun t => kap (eps m) t * t ^ 2)]
  congr 1; ext x; exact shell_eq (eps_pos m) H x

lemma mass_eq [Nontrivial E] (m : ℕ) :
    μ.toSphere.real univ * cc E m = ∫ x, kap (eps m) ‖x‖ * ‖x‖ ^ 2 ∂μ := by
  have := polar_kap μ m (fun _ : E => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul] at this
  rw [this]

lemma mass_nonneg [Nontrivial E] (m : ℕ) : 0 ≤ μ.toSphere.real univ * cc E m := by
  rw [mass_eq]
  exact integral_nonneg fun x => mul_nonneg (kap_nonneg (eps_pos m) _) (by positivity)

lemma mass [Nontrivial E] (basis : OrthonormalBasis ι ℝ E) :
    Tendsto (fun m => μ.toSphere.real univ * cc E m) atTop (𝓝 (μ.toSphere.real univ)) := by
  have hid : ContDiff ℝ 1 (fun x : E => x) := contDiff_id
  have hdiv : ∀ x : E, divergence basis (fun x : E => x) x = (Fintype.card ι : ℝ) := by
    intro x
    simp [divergence]
  have h1 : ∀ m, μ.toSphere.real univ * cc E m = ∫ x, (Fintype.card ι : ℝ) * phi (eps m) x ∂μ := by
    intro m
    rw [mass_eq]
    have := ibp μ basis hid (eps_pos m) (eps_le m)
    simp only [hdiv, real_inner_self_eq_norm_sq] at this
    rw [this]
  have h2 := lhs_lim μ (G := fun _ : E => (Fintype.card ι : ℝ)) continuous_const
  have h3 : ∫ x in closedBall (0 : E) 1, (Fintype.card ι : ℝ) ∂μ = μ.toSphere.real univ := by
    rw [setIntegral_const, Measure.toSphere_real_apply_univ,
      Module.finrank_eq_card_basis basis.toBasis, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball]
  rw [h3] at h2
  exact h2.congr fun m => (h1 m).symm

lemma shell_close {H : E → ℝ} (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ x : E, 1 ≤ ‖x‖ ^ 2 → ‖x‖ ^ 2 ≤ 1 + eps m →
      |H x - ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)| ≤ η := by
  have hK : IsCompact (closedBall (0 : E) 2) := isCompact_closedBall _ _
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn hH.continuousOn
  have huc := hK.uniformContinuousOn_of_continuous hH.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc (η / 2) (by positivity)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (by simp))
  filter_upwards [eps_small hδ, eps_small (d := η / (2 * (Mb + 1))) (by positivity)]
    with m hm1 hm2
  intro x hx1 hx2
  have hn1 : 1 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
  have hn2 : ‖x‖ ≤ 2 := by nlinarith [eps_le m, norm_nonneg x]
  rw [max_eq_left hn1]
  set y := ‖x‖⁻¹ • x with hy
  have hxpos : 0 < ‖x‖ := by linarith
  have hny : ‖y‖ = 1 := by
    rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hinv : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hxy : dist x y < δ := by
    rw [dist_eq_norm]
    have e1 : x - y = (1 - ‖x‖⁻¹) • x := by rw [hy, sub_smul, one_smul]
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have e2 : (1 - ‖x‖⁻¹) * ‖x‖ = ‖x‖ - 1 := by field_simp
    rw [e2]; nlinarith
  have h1 := hδ' x (by simpa using hn2) y (by simp [hny]) hxy
  rw [Real.dist_eq] at h1
  have h2 : |H y| ≤ Mb := hMb y (by simp [hny])
  have h3 : |(‖x‖ ^ 2 - 1) * H y| ≤ η / 2 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    have a1 : (‖x‖ ^ 2 - 1) * |H y| ≤ eps m * Mb :=
      mul_le_mul (by linarith) h2 (abs_nonneg _) (eps_pos m).le
    have a2 : eps m * Mb ≤ η / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hm2
      nlinarith [eps_pos m]
    linarith
  have e3 : H x - ‖x‖ ^ 2 * H y = (H x - H y) - (‖x‖ ^ 2 - 1) * H y := by ring
  rw [e3]
  calc |(H x - H y) - (‖x‖ ^ 2 - 1) * H y| ≤ |H x - H y| + |(‖x‖ ^ 2 - 1) * H y| := abs_sub _ _
    _ ≤ η := by linarith

lemma cmp [Nontrivial E] {H : E → ℝ} (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop,
      |∫ x, kap (eps m) ‖x‖ * H x ∂μ - (∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere) * cc E m|
        ≤ η * (μ.toSphere.real univ * cc E m) := by
  filter_upwards [shell_close hH hη] with m hm
  have hHc : Continuous (fun x : E => ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)) := by
    have h1 : Continuous (fun x : E => (max ‖x‖ 1)⁻¹) :=
      (continuous_norm.max continuous_const).inv₀ (fun x => (lt_max_of_lt_right one_pos).ne')
    have h2 : Continuous (fun x : E => (max ‖x‖ 1)⁻¹ • x) := h1.smul continuous_id
    exact (continuous_norm.pow 2).mul (hH.comp h2)
  have hn2 : Continuous (fun x : E => ‖x‖ ^ 2) := continuous_norm.pow 2
  rw [← polar_kap μ m H, mass_eq,
    ← integral_sub (int_kap_mul μ hH (eps_pos m) (eps_le m))
      (int_kap_mul μ hHc (eps_pos m) (eps_le m)),
    ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((int_kap_mul μ hn2 (eps_pos m) (eps_le m)).const_mul η)
  refine Eventually.of_forall fun x => ?_
  by_cases h : kap (eps m) ‖x‖ = 0
  · simp [h]
  · obtain ⟨hx1, hx2⟩ := kap_ne (eps_pos m) h
    have hk := kap_nonneg (eps_pos m) ‖x‖
    have hb := hm x hx1 hx2
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk]
    have : kap (eps m) ‖x‖ * |H x - ‖x‖ ^ 2 * H ((max ‖x‖ 1)⁻¹ • x)|
        ≤ kap (eps m) ‖x‖ * η := mul_le_mul_of_nonneg_left hb hk
    nlinarith [mul_nonneg hk hη.le]

theorem ball_div [Nontrivial E] (basis : OrthonormalBasis ι ℝ E) {F : E → E}
    (hF : ContDiff ℝ 1 F) :
    ∫ x in closedBall (0 : E) 1, divergence basis F x ∂μ =
      ∫ θ : sphere (0 : E) 1, ⟪F θ, (θ : E)⟫_ℝ ∂μ.toSphere := by
  set H : E → ℝ := fun x => ⟪F x, x⟫_ℝ with hHdef
  have hH : Continuous H := hF.continuous.inner continuous_id
  set IS := ∫ θ : sphere (0 : E) 1, H θ ∂μ.toSphere with hIS
  set s0 := μ.toSphere.real univ with hs0def
  have hs0 : 0 < s0 := by
    have : μ.toSphere ≠ 0 := Measure.toSphere_ne_zero μ
    have : NeZero μ.toSphere := ⟨this⟩
    exact measureReal_univ_pos
  have h1 : Tendsto (fun m => ∫ x, kap (eps m) ‖x‖ * H x ∂μ) atTop
      (𝓝 (∫ x in closedBall (0 : E) 1, divergence basis F x ∂μ)) :=
    (lhs_lim μ (div_cont basis hF)).congr fun m => ibp μ basis hF (eps_pos m) (eps_le m)
  have h2 := mass μ basis
  have h3 : Tendsto (fun m => IS * cc E m) atTop (𝓝 IS) := by
    have := h2.const_mul (IS / s0)
    have e : IS / s0 * s0 = IS := by field_simp
    rw [e] at this
    refine this.congr fun m => ?_
    show IS / s0 * (s0 * cc E m) = IS * cc E m
    field_simp
  have h4 : Tendsto (fun m => ∫ x, kap (eps m) ‖x‖ * H x ∂μ - IS * cc E m) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hb : ∀ᶠ m in atTop, s0 * cc E m < s0 + 1 := (tendsto_order.1 h2).2 _ (by linarith)
    filter_upwards [cmp μ hH (η := η / (2 * (s0 + 1))) (by positivity), hb] with m hm hbm
    rw [Real.dist_eq, sub_zero]
    have hnn := mass_nonneg μ m
    have hpos : 0 < η / (2 * (s0 + 1)) := by positivity
    calc |∫ x, kap (eps m) ‖x‖ * H x ∂μ - IS * cc E m|
        ≤ η / (2 * (s0 + 1)) * (s0 * cc E m) := hm
      _ ≤ η / (2 * (s0 + 1)) * (s0 + 1) := mul_le_mul_of_nonneg_left hbm.le hpos.le
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have h5 := h4.add h3
  simp only [sub_add_cancel, zero_add] at h5
  exact tendsto_nhds_unique h1 h5

end BallDiv

section Piola
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-454133.lean

private lemma contDiff_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) {n : WithTop ℕ∞} (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma matrix_det_eq_sum_row {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, M i (σ i) := by
  rw [← Matrix.det_transpose , Matrix.det_apply ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

private lemma matrix_adjugate_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j i : Fin N) :
    M.adjugate j i =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ Finset.univ.erase           i, M r (σ r) else 0 := by
  rw [Matrix.adjugate_apply , matrix_det_eq_sum_row]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_val : M.updateRow i (Pi.single j 1) i (σ i) = if σ i = j then 1 else 0 := by
    simp [Matrix.updateRow_self , Pi.single_apply]
  have hrest : ∏ r ∈ Finset.univ.erase           i, M.updateRow i (Pi.single j 1) r (σ r) =
      ∏ r ∈ Finset.univ.erase           i, M r (σ r) :=
    Finset.prod_congr rfl fun r hr => by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hi_val, hrest]
  split_ifs <;> ring


/-- Partial derivative of `f : (Fin N → ℝ) → ℝ` along coordinate `j`. -/
noncomputable def partialDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

lemma hasDerivAt_update_coord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u => f (Function.update x j u)) (partialDeriv f j x) (x j) := by
  have hupd : HasDerivAt (fun u : ℝ => Function.update x j u) (Pi.single j (1 : ℝ)) (x j) := by
    have heq : (fun u : ℝ => Function.update x j u) =
        fun u => x + (u - x j) • Pi.single j (1 : ℝ) := by
      ext u i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ => (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        ((1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      ((hasDerivAt_id' (x j)).sub_const (x j)).smul_const (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => x + (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        (0 + (1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      (hasDerivAt_const (x j) x).fun_add h1
    simpa only [zero_add, one_smul] using h2
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self ] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x j) hupd

/-- Schwarz symmetry of mixed partial derivatives for `C^∞` functions on `E`. -/
lemma fderiv_partial_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p v w : E) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p w = fderiv ℝ (fun q => fderiv ℝ g q w) p v := by
  have hsymm : IsSymmSndFDerivAt ℝ g p :=
    (hg.contDiffAt).isSymmSndFDerivAt (by
      have h2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : WithTop ℕ∞) := by simp
      exact h2.trans (WithTop.coe_le_coe.mpr le_top))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.contDiffAt).fderiv_right (m := (1 : ℕ)) (by
      have : ((1 : ℕ) : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) := by norm_cast
      rw [this]; exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hv : fderiv ℝ (fun q => fderiv ℝ g q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  have hw : fderiv ℝ (fun q => fderiv ℝ g q w) p =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  rw [hv, hw]
  exact hsymm.eq w v

/-- **Piola identity**: for any `C^∞` map `h : (Fin N → ℝ) → (Fin N → ℝ)` with Jacobian matrix
`J x i j = ∂_j h_i (x)`, for every row `i : Fin N`, `∑ j, ∂_j (adjugate (J x) j i) = 0`. -/
lemma piola_identity {N : ℕ} (h : (Fin N → ℝ) → (Fin N → ℝ))
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, partialDeriv (fun y => (LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap).adjugate j i) j x = 0 := by
  let J : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun y => LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap
  have hJ_entry : ∀ y r c, J y r c = partialDeriv (fun z => h z r) c y := by
    intro y r c
    dsimp only [J]
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ h y (Pi.single c 1) r = fderiv ℝ (fun z => h z r) y (Pi.single c 1)
    have hdiff : DifferentiableAt ℝ h y := (hh.differentiable (by simp)) y
    have hproj : HasFDerivAt (fun z => h z r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp (fderiv ℝ h y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).hasFDerivAt.comp y hdiff.hasFDerivAt
    rw [hproj.fderiv]; rfl
  have hJ_smooth : ∀ r c, ContDiff ℝ (⊤ : ℕ∞) (fun y => J y r c) := by
    intro r c
    let eval_rc : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
        (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single c 1))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => eval_rc (fderiv ℝ h y)) :=
      eval_rc.contDiff.comp (hh.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))
    have heq : (fun y => J y r c) = fun y => eval_rc (fderiv ℝ h y) := by
      ext y; simp [J, eval_rc, LinearMap.toMatrix'_apply]
    rwa [heq]
  have hJ_diff : ∀ y r c, DifferentiableAt ℝ (fun z => J z r c) y :=
    fun y r c => (hJ_smooth r c).differentiable (by simp) y
  have hderiv_adj : ∀ j : Fin N,
      partialDeriv (fun y => (J y).adjugate j i) j x =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
        else 0 := by
    intro j
    have hfun : (fun y => (J y).adjugate j i) =
        fun y => ∑ σ : Equiv.Perm (Fin N),
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ Finset.univ.erase           i, J y r (σ r) else 0 :=
      funext fun y => matrix_adjugate_eq_sum (J y) j i
    have hterm_deriv : ∀ σ : Equiv.Perm (Fin N),
        HasDerivAt (fun u =>
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r ∈ Finset.univ.erase           i, J (Function.update x j u) r (σ r) else 0)
          (if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) else 0) (x j) := by
      intro σ
      by_cases hσ : σ i = j
      · simp only [hσ, ↓reduceIte]
        have hprod := HasDerivAt.finsetProd (u := Finset.univ.erase           i)
          (f := fun r u => J (Function.update x j u) r (σ r))
          (f' := fun r => partialDeriv (fun y => J y r (σ r)) j x)
          (fun r _ => hasDerivAt_update_coord (fun y => J y r (σ r)) j x (hJ_diff x r (σ r)))
        simpa [Function.update_eq_self , mul_comm] using
          (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
      · simp only [hσ, ↓reduceIte]
        exact hasDerivAt_const (x j) 0
    have hsum_deriv : HasDerivAt (fun u => (J (Function.update x j u)).adjugate j i)
        (∑ σ : Equiv.Perm (Fin N),
          if σ i = j then
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∑ s ∈ Finset.univ.erase           i,
                partialDeriv (fun y => J y s (σ s)) j x *
                  ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
          else 0) (x j) := by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ ) fun σ _ => hterm_deriv σ
      simpa [← matrix_adjugate_eq_sum] using h1
    have hdiff_adj : DifferentiableAt ℝ (fun y => (J y).adjugate j i) x := by
      rw [hfun]
      refine DifferentiableAt.fun_sum fun σ _ => ?_
      split_ifs
      · exact (differentiableAt_finsetProd (Finset.univ.erase           i) (fun r y => J y r (σ r)) x
          fun r _ => hJ_diff x r (σ r)).const_mul _
      · exact differentiableAt_const 0
    exact (hasDerivAt_update_coord _ j x hdiff_adj).unique hsum_deriv
  change ∑ j : Fin N, partialDeriv (fun y => (J y).adjugate j i) j x = 0
  simp_rw [hderiv_adj]
  rw [Finset.sum_comm ]
  have hcollapse : ∀ σ : Equiv.Perm (Fin N),
      (∑ j : Fin N, if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
        else 0) =
      ∑ s ∈ Finset.univ.erase           i,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          partialDeriv (fun y => J y s (σ s)) (σ i) x *
            ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) := by
    intro σ
    rw [Finset.sum_ite_eq Finset.univ (σ i), if_pos (Finset.mem_univ _), Finset.mul_sum ]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hcollapse]
  rw [Finset.sum_comm ]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsi : s ≠ i := Finset.ne_of_mem_erase hs
  let F : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      partialDeriv (fun y => J y s (σ s)) (σ i) x *
        ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
  have hF_swap : ∀ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) = -F σ := by
    intro σ
    have hsign : ((Equiv.Perm.sign (σ * Equiv.swap i s) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      push_cast
      ring
    have hsw_i : (σ * Equiv.swap i s) i = σ s := by simp
    have hsw_s : (σ * Equiv.swap i s) s = σ i := by simp
    have hsw_r : ∀ r ∈ (Finset.univ.erase           i).erase s, (σ * Equiv.swap i s) r = σ r := by
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hprod_eq : ∏ r ∈ (Finset.univ.erase           i).erase s, J x r ((σ * Equiv.swap i s) r) =
        ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) :=
      Finset.prod_congr rfl fun r hr => by rw [hsw_r r hr]
    have hcomm : partialDeriv (fun y => J y s (σ i)) (σ s) x =
        partialDeriv (fun y => J y s (σ s)) (σ i) x := by
      have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => h y s) :=
        (contDiff_apply ℝ ℝ s).comp hh
      have heq1 : (fun y => J y s (σ i)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ i) 1) :=
        funext fun y => hJ_entry y s (σ i)
      have heq2 : (fun y => J y s (σ s)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ s) 1) :=
        funext fun y => hJ_entry y s (σ s)
      dsimp only [partialDeriv]
      rw [heq1, heq2]
      exact fderiv_partial_comm hs_smooth x (Pi.single (σ i) 1) (Pi.single (σ s) 1)
    dsimp only [F]
    rw [hsign, hsw_i, hsw_s, hprod_eq, hcomm]
    ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin N), F σ = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i s)) _ _ fun σ => ?_
    simp
  have hneg : ∑ σ : Equiv.Perm (Fin N), F σ = -(∑ σ : Equiv.Perm (Fin N), F σ) := by
    calc ∑ σ : Equiv.Perm (Fin N), F σ
        = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := hsum_eq
      _ = ∑ σ : Equiv.Perm (Fin N), -F σ := Finset.sum_congr rfl fun σ _ => hF_swap σ
      _ = -(∑ σ : Equiv.Perm (Fin N), F σ) := Finset.sum_neg_distrib F
  linarith


end Piola

section Main

open Matrix in
/-- Rank-one update of a determinant, without invertibility. -/
lemma det_rank_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u v : Fin m → ℝ) :
    (A + vecMulVec u v).det = A.det + v ⬝ᵥ (A.adjugate *ᵥ u) := by
  have inv : ∀ B : Matrix (Fin m) (Fin m) ℝ, B.det ≠ 0 →
      (B + vecMulVec u v).det = B.det + v ⬝ᵥ (B.adjugate *ᵥ u) := by
    intro B hB
    have h := det_add_replicateCol_mul_replicateRow (ι := Unit) (isUnit_iff_ne_zero.2 hB) u v
    rw [← vecMulVec_eq Unit] at h
    have h2 : (replicateRow Unit v * B⁻¹ * replicateCol Unit u) () () = v ⬝ᵥ (B⁻¹ *ᵥ u) := by
      rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]
    have h3 : (1 + replicateRow Unit v * B⁻¹ * replicateCol Unit u).det = 1 + v ⬝ᵥ (B⁻¹ *ᵥ u) := by
      rw [← h2, det_unique, Matrix.add_apply, Matrix.one_apply_eq]
    rw [h, h3, Matrix.inv_def, Ring.inverse_eq_inv', smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp
  have hfin : {t : ℝ | (A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0}.Finite := by
    refine ((-A).charpoly.roots.toFinset.finite_toSet).subset fun t ht => ?_
    have h0 : (-A).charpoly ≠ 0 := (charpoly_monic _).ne_zero
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot,
      eval_charpoly]
    rw [← show (A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0 from ht]
    congr 1
    rw [sub_neg_eq_add, add_comm, Matrix.smul_one_eq_diagonal]
    rfl
  have hd : Dense {t : ℝ | (A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det = 0}ᶜ :=
    hfin.countable.dense_compl ℝ
  have c0 : Continuous fun t : ℝ => A + t • (1 : Matrix (Fin m) (Fin m) ℝ) := by fun_prop
  have := Continuous.ext_on hd
    (f := fun t : ℝ => (A + t • (1 : Matrix (Fin m) (Fin m) ℝ) + vecMulVec u v).det)
    (g := fun t : ℝ => (A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det +
      v ⬝ᵥ ((A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).adjugate *ᵥ u))
    ((c0.add continuous_const).matrix_det)
    (c0.matrix_det.add (continuous_const.dotProduct (c0.matrix_adjugate.matrix_mulVec continuous_const)))
    (fun t ht => inv _ ht)
  simpa using congrFun this 0

/-- Standard basis vector. -/
abbrev ev {m : ℕ} (i : Fin m) : E m := WithLp.toLp 2 (Pi.single i (1 : ℝ))

lemma coord_fderiv {m n : ℕ} {F : E m → E n} {x : E m} (hF : DifferentiableAt ℝ F x) (v : E m)
    (i : Fin n) : fderiv ℝ (fun y => F y i) x v = (fderiv ℝ F x v) i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have e : (fun y => F y i) = (EuclideanSpace.proj (𝕜 := ℝ) i : E n →L[ℝ] ℝ) ∘ F := rfl
  rw [e, h]; rfl

lemma expand {m n : ℕ} (L : E m →L[ℝ] E n) (v : E m) (i : Fin n) :
    (L v) i = ∑ k, v k * (L (ev k)) i := by
  have hv : v = ∑ k, v k • (ev k : E m) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [Finset.sum_apply]

/-- Jacobian matrix. -/
noncomputable def Jm {m : ℕ} (G : E m → E m) (x : E m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r c => (fderiv ℝ G x (ev c)) r

lemma Jm_smooth {m : ℕ} {G : E m → E m} (hG : ContDiff ℝ ∞ G) (r c : Fin m) :
    ContDiff ℝ ∞ fun x => Jm G x r c := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by norm_cast)
  have h2 : ContDiff ℝ ∞ fun x => fderiv ℝ G x (ev c) := h1.clm_apply contDiff_const
  exact contDiff_euclidean.1 h2 r

lemma adj_smooth {m : ℕ} {G : E m → E m} (hG : ContDiff ℝ ∞ G) (j i : Fin m) :
    ContDiff ℝ ∞ fun x => (Jm G x).adjugate j i := by
  simp_rw [matrix_adjugate_eq_sum]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · exact contDiff_const.mul (contDiff_prod fun r _ => Jm_smooth hG r (σ r))
  · exact contDiff_const

lemma Jm_det {m : ℕ} (G : E m → E m) (x : E m) : (fderiv ℝ G x).det = (Jm G x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis]
  congr 1

lemma piola_E {m : ℕ} {G : E m → E m} (hG : ContDiff ℝ ∞ G) (x : E m) (i : Fin m) :
    ∑ j, fderiv ℝ (fun y => (Jm G y).adjugate j i) x (ev j) = 0 := by
  let L : (Fin m → ℝ) ≃L[ℝ] E m := (EuclideanSpace.equiv (Fin m) ℝ).symm
  have hs : ContDiff ℝ ∞ fun y => L.symm (G (L y)) :=
    L.symm.contDiff.comp (hG.comp L.contDiff)
  have h := piola_identity (fun y => L.symm (G (L y))) hs (L.symm x) i
  have hJ : ∀ y, LinearMap.toMatrix' (fderiv ℝ (fun y => L.symm (G (L y))) y).toLinearMap =
      Jm G (L y) := by
    intro y
    have hd : HasFDerivAt (fun y => L.symm (G (L y)))
        ((L.symm : E m →L[ℝ] (Fin m → ℝ)).comp
          ((fderiv ℝ G (L y)).comp (L : (Fin m → ℝ) →L[ℝ] E m))) y :=
      L.symm.hasFDerivAt.comp y
        (((hG.differentiable (by simp)) (L y)).hasFDerivAt.comp y L.hasFDerivAt)
    ext r c
    rw [LinearMap.toMatrix'_apply, hd.fderiv]
    rfl
  simp_rw [hJ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold partialDeriv
  have hd : DifferentiableAt ℝ (fun y => (Jm G y).adjugate j i) x :=
    (adj_smooth hG j i).differentiable (by simp) x
  have h1 : HasFDerivAt (fun y => (Jm G y).adjugate j i)
      (fderiv ℝ (fun y => (Jm G y).adjugate j i) x) (L (L.symm x)) := by
    rw [L.apply_symm_apply]; exact hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y => (Jm G (L y)).adjugate j i)
      ((fderiv ℝ (fun y => (Jm G y).adjugate j i) x).comp (L : (Fin m → ℝ) →L[ℝ] E m))
      (L.symm x) := h1.comp _ L.hasFDerivAt
  rw [h2.fderiv]
  rfl

/-- `div (adj(DG) X(G)) = (div X)(G) det DG`. -/
lemma div_adj {m : ℕ} {G X : E m → E m} (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) (x : E m) :
    ∑ j, ∑ i, fderiv ℝ (fun y => (Jm G y).adjugate j i * X (G y) i) x (ev j) =
      (∑ i, fderiv ℝ X (G x) (ev i) i) * (Jm G x).det := by
  have hGx : DifferentiableAt ℝ G x := hG.differentiable (by simp) x
  have hXG : DifferentiableAt ℝ X (G x) := hX.differentiable (by simp) (G x)
  have hc : DifferentiableAt ℝ (fun y => X (G y)) x := hXG.comp x hGx
  have e1 : ∀ j i, fderiv ℝ (fun y => (Jm G y).adjugate j i * X (G y) i) x (ev j) =
      fderiv ℝ (fun y => (Jm G y).adjugate j i) x (ev j) * X (G x) i +
        ∑ k, (Jm G x k j * (Jm G x).adjugate j i) * (fderiv ℝ X (G x) (ev k)) i := by
    intro j i
    have ha : DifferentiableAt ℝ (fun y => (Jm G y).adjugate j i) x :=
      (adj_smooth hG j i).differentiable (by simp) x
    have hb : DifferentiableAt ℝ (fun y => X (G y) i) x := differentiableAt_euclidean.1 hc i
    have h3 : (fderiv ℝ (fun y => X (G y)) x (ev j)) i =
        ∑ k, Jm G x k j * (fderiv ℝ X (G x) (ev k)) i := by
      rw [show fderiv ℝ (fun y => X (G y)) x = (fderiv ℝ X (G x)).comp (fderiv ℝ G x) from
        fderiv_comp x hXG hGx, ContinuousLinearMap.comp_apply, expand]
      rfl
    rw [fderiv_fun_mul ha hb]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [coord_fderiv hc, h3, Finset.mul_sum]
    rw [add_comm, mul_comm (X (G x) i)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e1, Finset.sum_add_distrib]
  have p1 : ∑ j, ∑ i, fderiv ℝ (fun y => (Jm G y).adjugate j i) x (ev j) * X (G x) i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul, piola_E hG x i, zero_mul]
  rw [p1, zero_add, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have p2 : ∀ k, ∑ j, Jm G x k j * (Jm G x).adjugate j i = if k = i then (Jm G x).det else 0 := by
    intro k
    rw [← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp_rw [p2]
  simp [mul_comm]

open Matrix in
/-- The normal component of `adj(DG) X` on the unit sphere. -/
lemma normal_comp {m : ℕ} (G : E m → E m) (Y θ : E m) (hθ : ‖θ‖ = 1) :
    Matrix.det (fun i j : Fin m => (fderiv ℝ G θ (ev j - θ j • θ) + θ j • Y) i) =
      ∑ j, (∑ i, (Jm G θ).adjugate j i * Y i) * θ j := by
  have hJ : ∀ i, (fderiv ℝ G θ θ) i = (Jm G θ *ᵥ (θ : Fin m → ℝ)) i := by
    intro i
    rw [expand, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hM : (fun i j : Fin m => (fderiv ℝ G θ (ev j - θ j • θ) + θ j • Y) i) =
      Jm G θ + vecMulVec ((Y : Fin m → ℝ) - Jm G θ *ᵥ (θ : Fin m → ℝ)) (θ : Fin m → ℝ) := by
    funext i j
    simp only [map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, ← hJ]
    simp only [Jm, Matrix.of_apply]
    ring
  have hn : (θ : Fin m → ℝ) ⬝ᵥ (θ : Fin m → ℝ) = 1 := by
    have := EuclideanSpace.real_norm_sq_eq θ
    rw [hθ] at this
    simp only [dotProduct]
    rw [← one_pow 2, this]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hM, det_rank_one, mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one]
  simp only [dotProduct, mulVec]
  rw [add_sub_cancel]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end Main

end StokesD

open StokesD in
theorem stokes {m : ℕ} (hm : 2 ≤ m) (G X : E m → E m) (hG : ContDiff ℝ ∞ G) (hX : ContDiff ℝ ∞ X) :
    ∫ x in closedBall (0 : E m) 1,
        (∑ i, fderiv ℝ X (G x) (WithLp.toLp 2 (Pi.single i (1 : ℝ))) i) * (fderiv ℝ G x).det =
      ∫ θ : sphere (0 : E m) 1, Matrix.det (fun i j : Fin m =>
        (fderiv ℝ G θ (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - (θ : E m) j • (θ : E m)) +
          (θ : E m) j • X (G θ)) i) ∂(volume : Measure (E m)).toSphere := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (E m) := inferInstance
  let F : E m → E m := fun x => WithLp.toLp 2 fun j => ∑ i, (Jm G x).adjugate j i * X (G x) i
  have ht : ∀ j i, ContDiff ℝ ∞ fun x => (Jm G x).adjugate j i * X (G x) i := fun j i =>
    (adj_smooth hG j i).mul (contDiff_euclidean.1 (hX.comp hG) i)
  have hF : ContDiff ℝ 1 F := by
    refine contDiff_euclidean.2 fun j => ?_
    have h : ContDiff ℝ ∞ fun x => ∑ i, (Jm G x).adjugate j i * X (G x) i :=
      ContDiff.sum fun i _ => ht j i
    exact h.of_le (by simp)
  have key := ball_div (volume : Measure (E m)) (EuclideanSpace.basisFun (Fin m) ℝ) hF
  have hl : ∀ x, divergence (EuclideanSpace.basisFun (Fin m) ℝ) F x =
      (∑ i, fderiv ℝ X (G x) (WithLp.toLp 2 (Pi.single i (1 : ℝ))) i) * (fderiv ℝ G x).det := by
    intro x
    rw [Jm_det, ← div_adj hG hX x]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
    rw [EuclideanSpace.basisFun_apply, real_inner_comm, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    rw [← coord_fderiv hd]
    change fderiv ℝ (fun y => ∑ i, (Jm G y).adjugate j i * X (G y) i) x (ev j) = _
    rw [fderiv_fun_sum fun i _ => (ht j i).differentiable (by simp) x]
    simp
  have hr : ∀ θ : sphere (0 : E m) 1, ⟪F θ, (θ : E m)⟫_ℝ = Matrix.det (fun i j : Fin m =>
        (fderiv ℝ G θ (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - (θ : E m) j • (θ : E m)) +
          (θ : E m) j • X (G θ)) i) := by
    intro θ
    rw [normal_comp G (X (G θ)) θ (mem_sphere_zero_iff_norm.1 θ.2), PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [← hl, ← hr]
  exact key

namespace DegreeE

/-- Multiplicity function of a `C¹` map on a measurable set where the Jacobian does not vanish. -/
theorem mult {m : ℕ} (G : E m → E m) (hG : ContDiff ℝ 1 G) {s : Set (E m)} (hs : MeasurableSet s)
    (hdet : ∀ x ∈ s, (fderiv ℝ G x).det ≠ 0) :
    ∃ M : E m → ℝ≥0∞, Measurable M ∧ (∀ y, M y ≠ ⊤ → ∃ n : ℕ, M y = n) ∧
      ∀ g : E m → ℝ≥0∞, Measurable g →
        ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ G x).det| * g (G x) = ∫⁻ y, M y * g y := by
  classical
  have hd : ∀ x ∈ s, HasFDerivWithinAt G (fderiv ℝ G x) s x := fun x _ =>
    ((hG.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  have hc : ∀ A : E m →L[ℝ] E m, ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ h : A.det ≠ 0, Subsingleton (E m) ∨
      c < ‖((A.toContinuousLinearEquivOfDetNeZero h).symm : E m →L[ℝ] E m)‖₊⁻¹ := by
    intro A
    by_cases h : A.det ≠ 0
    · rcases (A.toContinuousLinearEquivOfDetNeZero h).subsingleton_or_nnnorm_symm_pos with h1 | h1
      · exact ⟨1, one_ne_zero, fun _ => Or.inl h1⟩
      · have h2 := inv_pos.2 h1
        exact ⟨_, (half_pos h2).ne', fun _ => Or.inr (half_lt_self h2)⟩
    · exact ⟨1, one_ne_zero, fun h' => absurd h' h⟩
  choose r hr0 hr using hc
  obtain ⟨t, A, hdisj, htm, hcov, happ, hA⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt G s (fderiv ℝ G) hd r hr0
  have hinj : ∀ n, InjOn G (s ∩ t n) := by
    intro n
    rcases s.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    · obtain ⟨y, hy, hAy⟩ := hA hne n
      have h : (A n).det ≠ 0 := hAy ▸ hdet y hy
      have h1 := happ n
      rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero (A n) h] at h1
      refine h1.injOn ?_
      have h2 := hr (A n) h
      simpa using h2
  have hst : ∀ n, MeasurableSet (s ∩ t n) := fun n => hs.inter (htm n)
  have hd' : ∀ n, ∀ x ∈ s ∩ t n, HasFDerivWithinAt G (fderiv ℝ G x) (s ∩ t n) x := fun n x hx =>
    (hd x hx.1).mono inter_subset_left
  have hIm : ∀ n, MeasurableSet (G '' (s ∩ t n)) := fun n =>
    measurable_image_of_fderivWithin (hst n) (hd' n) (hinj n)
  have hind : ∀ n, Measurable ((G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞)) := fun n =>
    measurable_one.indicator (hIm n)
  refine ⟨fun y => ∑' n, (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y,
    Measurable.tsum hind, ?_, ?_⟩
  · intro y hy
    have hf := ENNReal.finite_const_le_of_tsum_ne_top hy one_ne_zero
    refine ⟨hf.toFinset.card, ?_⟩
    have h01 : ∀ n, (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y = 0 ∨
        (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y = 1 := by
      intro n
      by_cases h : y ∈ G '' (s ∩ t n)
      · exact Or.inr (by simp only [indicator_of_mem h, Pi.one_apply])
      · exact Or.inl (indicator_of_notMem h _)
    show ∑' n, (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y = _
    rw [tsum_eq_sum (s := hf.toFinset)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro n hn
        have h1 : (1 : ℝ≥0∞) ≤ (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y := by
          simpa using hn
        rcases h01 n with h | h
        · rw [h] at h1; simp at h1
        · exact h
    · intro n hn
      rcases h01 n with h | h
      · exact h
      · exact absurd (by simp [h]) hn
  · intro g hg
    have hU : s = ⋃ n, s ∩ t n := by
      rw [← inter_iUnion]; exact (inter_eq_left.2 hcov).symm
    have hdj : Pairwise (Function.onFun Disjoint fun n => s ∩ t n) := fun i j hij =>
      (hdisj hij).mono inter_subset_right inter_subset_right
    calc ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ G x).det| * g (G x)
        = ∑' n, ∫⁻ x in s ∩ t n, ENNReal.ofReal |(fderiv ℝ G x).det| * g (G x) := by
          conv_lhs => rw [hU]
          exact lintegral_iUnion hst hdj _
      _ = ∑' n, ∫⁻ y, (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y * g y := by
          refine tsum_congr fun n => ?_
          rw [← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hst n) (hd' n) (hinj n) g,
            ← lintegral_indicator (hIm n)]
          refine lintegral_congr fun y => ?_
          by_cases h : y ∈ G '' (s ∩ t n)
          · simp only [indicator_of_mem h, Pi.one_apply, one_mul]
          · simp only [indicator_of_notMem h, zero_mul]
      _ = ∫⁻ y, (∑' n, (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y) * g y := by
          refine (lintegral_tsum (f := fun n y => (G '' (s ∩ t n)).indicator (1 : E m → ℝ≥0∞) y * g y) fun n => ((hind n).mul hg).aemeasurable).symm.trans ?_
          exact lintegral_congr fun y => ENNReal.tsum_mul_right

theorem real_mult {m : ℕ} (G : E m → E m) (hG : ContDiff ℝ 1 G) {s : Set (E m)}
    (hs : MeasurableSet s) (hsB : s ⊆ closedBall 0 1)
    (hdet : ∀ x ∈ s, (fderiv ℝ G x).det ≠ 0) :
    ∃ w : E m → ℝ, Integrable w ∧ (∀ᵐ y, ∃ n : ℤ, w y = n) ∧
      ∀ φ : E m → ℝ, Continuous φ →
        ∫ x in s, |(fderiv ℝ G x).det| * φ (G x) = ∫ y, w y * φ y := by
  obtain ⟨M, hMm, hMn, hM⟩ := mult G hG hs hdet
  have hdc : Continuous fun x => (fderiv ℝ G x).det :=
    ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv (by simp))
  have hfin : ∫⁻ y, M y ≠ ⊤ := by
    have h1 := hM (fun _ => 1) measurable_const
    simp only [mul_one] at h1
    rw [← h1]
    exact ((hdc.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E m) 1)).mono_set hsB).lintegral_lt_top.ne
  have hae : ∀ᵐ y, M y < ⊤ := ae_lt_top hMm hfin
  refine ⟨fun y => (M y).toReal, integrable_toReal_of_lintegral_ne_top hMm.aemeasurable hfin, ?_, ?_⟩
  · filter_upwards [hae] with y hy
    obtain ⟨n, hn⟩ := hMn y hy.ne
    exact ⟨n, by simp [hn]⟩
  · intro φ hφ
    have hGm : Measurable G := hG.continuous.measurable
    have hDm : Measurable fun x => ENNReal.ofReal |(fderiv ℝ G x).det| :=
      hdc.abs.measurable.ennreal_ofReal
    have hmap : Measure.map G ((volume.restrict s).withDensity
        fun x => ENNReal.ofReal |(fderiv ℝ G x).det|) = volume.withDensity M := by
      ext A hA
      rw [Measure.map_apply hGm hA, withDensity_apply _ (hGm hA), withDensity_apply _ hA,
        ← lintegral_indicator (hGm hA), ← lintegral_indicator hA]
      have h1 := hM (A.indicator 1) (measurable_one.indicator hA)
      calc _ = ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ G x).det| * A.indicator 1 (G x) := by
            refine lintegral_congr fun x => ?_
            by_cases h : G x ∈ A
            · rw [indicator_of_mem (show x ∈ G ⁻¹' A from h), indicator_of_mem h]; simp
            · rw [indicator_of_notMem (show x ∉ G ⁻¹' A from h), indicator_of_notMem h]; simp
        _ = _ := h1
        _ = _ := by
            refine lintegral_congr fun y => ?_
            by_cases h : y ∈ A
            · rw [indicator_of_mem h, indicator_of_mem h]; simp
            · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
    calc ∫ x in s, |(fderiv ℝ G x).det| * φ (G x)
        = ∫ x in s, (ENNReal.ofReal |(fderiv ℝ G x).det|).toReal • φ (G x) := by
          simp [ENNReal.toReal_ofReal (abs_nonneg _)]
      _ = ∫ x, φ (G x) ∂((volume.restrict s).withDensity
            fun x => ENNReal.ofReal |(fderiv ℝ G x).det|) :=
          (integral_withDensity_eq_integral_toReal_smul hDm (by simp) _).symm
      _ = ∫ y, φ y ∂(volume.withDensity M) := by
          rw [← hmap, integral_map hGm.aemeasurable hφ.aestronglyMeasurable]
      _ = ∫ y, (M y).toReal • φ y := integral_withDensity_eq_integral_toReal_smul hMm hae _
      _ = _ := by simp

end DegreeE

theorem degree {m : ℕ} (G : E m → E m) (hG : ContDiff ℝ 1 G) :
    ∃ w : E m → ℝ, Integrable w ∧ (∀ᵐ y, ∃ n : ℤ, w y = n) ∧
      ∀ φ : E m → ℝ, Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
        ∫ x in closedBall (0 : E m) 1, φ (G x) * (fderiv ℝ G x).det = ∫ y, φ y * w y := by
  have hdc : Continuous fun x => (fderiv ℝ G x).det :=
    ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv (by simp))
  have hBm : MeasurableSet (closedBall (0 : E m) 1) := measurableSet_closedBall
  set P : Set (E m) := closedBall 0 1 ∩ {x | 0 < (fderiv ℝ G x).det} with hP
  set N : Set (E m) := closedBall 0 1 ∩ {x | (fderiv ℝ G x).det < 0} with hN
  have hPm : MeasurableSet P := hBm.inter (measurableSet_lt measurable_const hdc.measurable)
  have hNm : MeasurableSet N := hBm.inter (measurableSet_lt hdc.measurable measurable_const)
  obtain ⟨w₁, hw₁, hz₁, h₁⟩ := DegreeE.real_mult G hG hPm inter_subset_left fun x hx => hx.2.ne'
  obtain ⟨w₂, hw₂, hz₂, h₂⟩ := DegreeE.real_mult G hG hNm inter_subset_left fun x hx => hx.2.ne
  refine ⟨fun y => w₁ y - w₂ y, hw₁.sub hw₂, ?_, ?_⟩
  · filter_upwards [hz₁, hz₂] with y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a - b, by simp [ha, hb]⟩
  · rintro φ hφ ⟨C, hC⟩
    have hF : IntegrableOn (fun x => φ (G x) * (fderiv ℝ G x).det) (closedBall (0 : E m) 1) :=
      ((hφ.comp hG.continuous).mul hdc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hi : ∀ w : E m → ℝ, Integrable w → Integrable fun y => φ y * w y := fun w hw =>
      hw.bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hC y)
    have hsub : P ∪ N ⊆ closedBall (0 : E m) 1 := union_subset inter_subset_left inter_subset_left
    have hdj : Disjoint P N := by
      rw [Set.disjoint_left]
      rintro x ⟨_, (h1 : 0 < (fderiv ℝ G x).det)⟩ ⟨_, (h2 : (fderiv ℝ G x).det < 0)⟩
      exact lt_asymm h1 h2
    have hz : ∀ x ∈ closedBall (0 : E m) 1 \ (P ∪ N), φ (G x) * (fderiv ℝ G x).det = 0 := by
      rintro x ⟨hx, hx'⟩
      have : (fderiv ℝ G x).det = 0 := by
        by_contra h
        rcases lt_or_gt_of_ne h with h | h
        · exact hx' (Or.inr ⟨hx, h⟩)
        · exact hx' (Or.inl ⟨hx, h⟩)
      rw [this, mul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hBm hsub hz,
      setIntegral_union hdj hNm (hF.mono_set inter_subset_left) (hF.mono_set inter_subset_left)]
    have e₁ : ∫ x in P, φ (G x) * (fderiv ℝ G x).det = ∫ y, φ y * w₁ y := by
      rw [show (∫ y, φ y * w₁ y) = ∫ y, w₁ y * φ y by simp only [mul_comm], ← h₁ φ hφ]
      refine setIntegral_congr_fun hPm fun x hx => ?_
      simp only [abs_of_pos (show 0 < (fderiv ℝ G x).det from hx.2), mul_comm]
    have e₂ : ∫ x in N, φ (G x) * (fderiv ℝ G x).det = -∫ y, φ y * w₂ y := by
      rw [show (∫ y, φ y * w₂ y) = ∫ y, w₂ y * φ y by simp only [mul_comm], ← h₂ φ hφ,
        ← integral_neg]
      refine setIntegral_congr_fun hNm fun x hx => ?_
      simp only [abs_of_neg (show (fderiv ℝ G x).det < 0 from hx.2)]
      ring
    rw [e₁, e₂, ← sub_eq_add_neg, ← integral_sub (hi _ hw₁) (hi _ hw₂)]
    simp only [mul_sub]

namespace Asm

open OMA.S_mo_321556 (tangentImage areaDensity coneJacobian sphereArea projectedVolume
  unitBallVolume)
open scoped Convolution

variable {m n : ℕ}

lemma area_cont {f : E m → E n} (hf : ContDiff ℝ ∞ f) : Continuous (areaDensity f) := by
  have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h2 : ∀ i, Continuous fun x => tangentImage f x i := fun i => by
    unfold tangentImage
    exact h1.clm_apply (by fun_prop)
  unfold areaDensity
  refine Real.continuous_sqrt.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun i j => ?_
  exact ((h2 i).inner (h2 j)).add (by fun_prop)

lemma normal_bound {f : E m → E n} (hf : ContDiff ℝ ∞ f) (p : E n →L[ℝ] E m) (hp : ‖p‖ ≤ 1)
    (θ : E m) (hθ : ‖θ‖ = 1) (X : E m) :
    |Matrix.det (fun i j : Fin m => (fderiv ℝ (fun x => p (f x)) θ
        (WithLp.toLp 2 (Pi.single j (1 : ℝ)) - θ j • θ) + θ j • X) i)| ≤
      ‖X‖ * areaDensity f θ := by
  have h : fderiv ℝ (fun x => p (f x)) θ = p.comp (fderiv ℝ f θ) :=
    (p.hasFDerivAt.comp θ (hf.differentiable (by simp) θ).hasFDerivAt).fderiv
  rw [h]
  exact jac_bound θ hθ (fderiv ℝ f θ) p hp X

lemma volume_eq (hm : 2 ≤ m) {f : E m → E n} (hf : ContDiff ℝ ∞ f) (p : E n →L[ℝ] E m)
    {w : E m → ℝ}
    (hw : ∀ φ : E m → ℝ, Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
      ∫ x in closedBall (0 : E m) 1, φ (p (f x)) * (fderiv ℝ (fun x => p (f x)) x).det =
        ∫ y, φ y * w y) :
    projectedVolume p f = ∫ y, w y := by
  have hG : ContDiff ℝ ∞ (fun x => p (f x)) := p.contDiff.comp hf
  have h1 := stokes hm (fun x => p (f x)) id hG contDiff_id
  have h2 := hw (fun _ => 1) continuous_const ⟨1, by simp⟩
  simp only [one_mul] at h2
  have h3 : ∀ x : E m, (∑ i, fderiv ℝ (id : E m → E m) x
      (WithLp.toLp 2 (Pi.single i (1 : ℝ))) i) = (m : ℝ) := by
    intro x; simp [fderiv_id]
  simp only [h3] at h1
  rw [integral_const_mul, h2] at h1
  have h4 : ∀ θ : sphere (0 : E m) 1, coneJacobian p f θ = Matrix.det (fun i j : Fin m =>
      (fderiv ℝ (fun x => p (f x)) θ (WithLp.toLp 2 (Pi.single j (1 : ℝ)) -
        (θ : E m) j • (θ : E m)) + (θ : E m) j • id (p (f θ))) i) := by
    intro θ
    have h : fderiv ℝ (fun x => p (f x)) θ = p.comp (fderiv ℝ f θ) :=
      (p.hasFDerivAt.comp (θ : E m) (hf.differentiable (by simp) (θ : E m)).hasFDerivAt).fderiv
    rw [h]
    unfold coneJacobian tangentImage
    congr 1
    ext i j
    simp
  unfold projectedVolume
  simp only [h4]
  rw [← h1]
  have hm0 : (m : ℝ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  field_simp

lemma moll (hm : 2 ≤ m) {f : E m → E n} (hf : ContDiff ℝ ∞ f) (p : E n →L[ℝ] E m) (hp : ‖p‖ ≤ 1)
    {w : E m → ℝ} (hwi : Integrable w)
    (hw : ∀ φ : E m → ℝ, Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
      ∫ x in closedBall (0 : E m) 1, φ (p (f x)) * (fderiv ℝ (fun x => p (f x)) x).det =
        ∫ y, φ y * w y)
    (φ : ContDiffBump (0 : E m)) :
    ContDiff ℝ 1 (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) ∧
      HasCompactSupport (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) ∧
      ∫ z, ‖fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) z‖ ≤
        sphereArea f := by
  set ρ : E m → ℝ := φ.normed volume with hρ
  set u : E m → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w with hu
  have hρc : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρ1c : ContDiff ℝ 1 ρ := φ.contDiff_normed
  have hρs : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρ0 : ∀ x, 0 ≤ ρ x := φ.nonneg_normed
  have hρ1 : ∫ x, ρ x = 1 := φ.integral_normed
  have hGc : ContDiff ℝ ∞ (fun x => p (f x)) := p.contDiff.comp hf
  have hGcont : Continuous (fun x => p (f x)) := hGc.continuous
  have hac : Continuous (areaDensity f) := area_cont hf
  have ha0 : ∀ x, 0 ≤ areaDensity f x := fun x => Real.sqrt_nonneg _
  have hu1 : ContDiff ℝ 1 u := hρs.contDiff_convolution_left _ hρ1c hwi.locallyIntegrable
  have hrep : ∀ z, u z = ∫ x in closedBall (0 : E m) 1,
      ρ (z - p (f x)) * (fderiv ℝ (fun x => p (f x)) x).det := by
    intro z
    obtain ⟨C, hC⟩ := hρs.exists_bound_of_continuous hρc.continuous
    rw [hu, convolution_eq_swap, hw (fun y => ρ (z - y))
      (hρc.continuous.comp (by fun_prop)) ⟨C, fun y => hC _⟩]
    simp
  have hcs : HasCompactSupport u := by
    have hK : IsCompact ((fun x => p (f x)) '' closedBall (0 : E m) 1 + tsupport ρ) :=
      ((isCompact_closedBall _ _).image hGcont).add hρs
    refine HasCompactSupport.intro hK fun z hz => ?_
    rw [hrep]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have : ρ (z - p (f x)) = 0 := by
      by_contra hne
      refine hz ⟨p (f x), mem_image_of_mem _ hx, z - p (f x), subset_tsupport _ hne, by simp⟩
    rw [this, zero_mul]
  have hder : ∀ z e, fderiv ℝ u z e = ∫ y, fderiv ℝ ρ (z - y) e * w y := by
    intro z e
    have h1 := hρs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ1c
      hwi.locallyIntegrable z
    have h2 : ConvolutionExistsAt (fderiv ℝ ρ) w z
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (E m)) volume :=
      (hρs.fderiv ℝ).convolutionExists_left _ (hρ1c.continuous_fderiv (by simp))
        hwi.locallyIntegrable z
    rw [h1.fderiv, convolution_eq_swap,
      ContinuousLinearMap.integral_apply h2.integrable_swap]
    simp [ContinuousLinearMap.precompL_apply]
  have hdiv : ∀ z e, fderiv ℝ u z e = ∫ θ : sphere (0 : E m) 1, Matrix.det (fun i j : Fin m =>
      (fderiv ℝ (fun x => p (f x)) θ (WithLp.toLp 2 (Pi.single j (1 : ℝ)) -
        (θ : E m) j • (θ : E m)) + (θ : E m) j • ((-ρ (z - p (f θ))) • e)) i)
        ∂(volume : Measure (E m)).toSphere := by
    intro z e
    have hX : ContDiff ℝ ∞ (fun y : E m => (-ρ (z - y)) • e) :=
      ((hρc.comp (contDiff_const.sub contDiff_id)).neg).smul contDiff_const
    have h1 := stokes hm (fun x => p (f x)) (fun y => (-ρ (z - y)) • e) hGc hX
    rw [← h1, hder]
    obtain ⟨C, hC⟩ := (hρs.fderiv ℝ).exists_bound_of_continuous
      (hρ1c.continuous_fderiv (by simp))
    rw [← hw (fun y => fderiv ℝ ρ (z - y) e)
      (((hρ1c.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)
      ⟨C * ‖e‖, fun y => (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))⟩]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
    simp only
    congr 1
    have h2 : ∀ v, fderiv ℝ (fun y : E m => (-ρ (z - y)) • e) (p (f x)) v =
        (fderiv ℝ ρ (z - p (f x)) v) • e := by
      intro v
      have h3 : HasFDerivAt (fun y : E m => z - y) (-(ContinuousLinearMap.id ℝ (E m)))
          (p (f x)) := (hasFDerivAt_id (𝕜 := ℝ) (p (f x))).const_sub z
      have h4 := ((hρ1c.differentiable (by simp) (z - p (f x))).hasFDerivAt.comp
        (p (f x)) h3).neg.smul_const e
      have h5 := h4.fderiv
      have h6 : (fun y : E m => (-ρ (z - y)) • e) = fun y => (-(ρ ∘ fun y => z - y) y) • e := rfl
      rw [h6]
      erw [h5]
      simp
    simp only [h2]
    have h7 : e = ∑ i, e i • (WithLp.toLp 2 (Pi.single i (1 : ℝ)) : E m) := by
      ext j
      simp [Pi.single_apply]
    conv_lhs => rw [h7, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  set R : E m → ℝ := fun z => ∫ θ : sphere (0 : E m) 1, ρ (z - p (f θ)) * areaDensity f θ
    ∂(volume : Measure (E m)).toSphere with hR
  have hbd : ∀ z, ‖fderiv ℝ u z‖ ≤ R z := by
    intro z
    have hR0 : 0 ≤ R z := integral_nonneg fun θ => mul_nonneg (hρ0 _) (ha0 _)
    refine ContinuousLinearMap.opNorm_le_bound _ hR0 fun e => ?_
    rw [hdiv, hR, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun θ => ?_)
    · refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact ((hρc.continuous.comp (continuous_const.sub
        (hGcont.comp continuous_subtype_val))).mul (hac.comp continuous_subtype_val)).mul
        continuous_const
    · have hθ : ‖(θ : E m)‖ = 1 := by simp
      refine (normal_bound hf p hp θ hθ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (hρ0 _)]
      ring
  have hprod : Integrable (fun q : E m × sphere (0 : E m) 1 =>
      ρ (q.1 - p (f q.2)) * areaDensity f q.2)
      ((volume : Measure (E m)).prod (volume : Measure (E m)).toSphere) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hρc.continuous.comp (continuous_fst.sub
        (hGcont.comp (continuous_subtype_val.comp continuous_snd)))).mul
        (hac.comp (continuous_subtype_val.comp continuous_snd))
    · have hK : IsCompact (((fun x => p (f x)) '' sphere (0 : E m) 1 + tsupport ρ) ×ˢ
          (univ : Set (sphere (0 : E m) 1))) :=
        (((isCompact_sphere _ _).image hGcont).add hρs).prod isCompact_univ
      refine HasCompactSupport.intro hK fun q hq => ?_
      have : ρ (q.1 - p (f q.2)) = 0 := by
        by_contra hne
        exact hq ⟨⟨p (f q.2), mem_image_of_mem _ q.2.2, q.1 - p (f q.2),
          subset_tsupport _ hne, by simp⟩, mem_univ _⟩
      rw [this, zero_mul]
  refine ⟨hu1, hcs, ?_⟩
  calc ∫ z, ‖fderiv ℝ u z‖ ≤ ∫ z, R z := by
        refine integral_mono ?_ hprod.integral_prod_left hbd
        exact ((hu1.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
          ((hcs.fderiv ℝ).norm)
    _ = ∫ θ : sphere (0 : E m) 1, (∫ z, ρ (z - p (f θ)) * areaDensity f θ)
          ∂(volume : Measure (E m)).toSphere := integral_integral_swap hprod
    _ = sphereArea f := by
        unfold sphereArea
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        simp only
        rw [integral_mul_const, integral_sub_right_eq_self (fun z => ρ z), hρ1, one_mul]

lemma int_le_pow {q : ℝ} (hq : 1 ≤ q) (k : ℤ) :
    ENNReal.ofReal |(k : ℝ)| ≤ ENNReal.ofReal |(k : ℝ)| ^ q := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal |(k : ℝ)| := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
    calc ENNReal.ofReal |(k : ℝ)| = ENNReal.ofReal |(k : ℝ)| ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le h2 hq

lemma const_eq (hm : 2 ≤ m) {A V : ℝ} (hA : 0 ≤ A) (hV : 0 < V) :
    (((m : ℝ) * V ^ ((m : ℝ)⁻¹))⁻¹ * A) ^ ((m : ℝ) / ((m : ℝ) - 1)) =
      V * (A / ((m : ℝ) * V)) ^ ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h1 : ((m : ℝ) * V ^ ((m : ℝ)⁻¹))⁻¹ * A = A / ((m : ℝ) * V) * V ^ (1 - (m : ℝ)⁻¹) := by
    rw [Real.rpow_sub hV, Real.rpow_one]
    have : 0 < V ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos hV _
    field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hV.le]
  have h2 : (1 - (m : ℝ)⁻¹) * ((m : ℝ) / ((m : ℝ) - 1)) = 1 := by field_simp
  rw [h2, Real.rpow_one, mul_comm]

theorem sphere_part (hm : 2 ≤ m) (f : E m → E n) (p : E n →L[ℝ] E m) (hf : ContDiff ℝ ∞ f)
    (hp : ‖p‖ ≤ 1) :
    |projectedVolume p f| ≤ unitBallVolume m *
      (sphereArea f / ((m : ℝ) * unitBallVolume m)) ^ ((m : ℝ) / ((m : ℝ) - 1)) := by
  have hGc : ContDiff ℝ ∞ (fun x => p (f x)) := p.contDiff.comp hf
  obtain ⟨w, hwi, hwz, hw⟩ := degree (fun x => p (f x)) (hGc.of_le (by simp))
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set q : ℝ := (m : ℝ) / ((m : ℝ) - 1) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hm1]; linarith
  have hq0 : 0 ≤ q := by linarith
  set V : ℝ := (volume (closedBall (0 : E m) 1)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne
  have hVb : unitBallVolume m = V := by
    haveI : Nontrivial (E m) := by
      apply Module.nontrivial_of_finrank_pos (R := ℝ)
      rw [finrank_euclideanSpace_fin]; omega
    unfold unitBallVolume
    rw [hV, Measure.addHaar_closedBall_eq_addHaar_ball]
  have hA0 : 0 ≤ sphereArea f := integral_nonneg fun θ => Real.sqrt_nonneg _
  set B : ℝ := ((m : ℝ) * V ^ ((m : ℝ)⁻¹))⁻¹ * sphereArea f with hB
  have hB0 : 0 ≤ B := by positivity
  -- mollifiers
  let φ : ℕ → ContDiffBump (0 : E m) := fun k =>
    ⟨1 / ((k : ℝ) + 1), 2 * (1 / ((k : ℝ) + 1)), by positivity, by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith⟩
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simpa [φ] using this
  have hlim := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φ) (l := atTop) (K := 2) hφ (Eventually.of_forall fun k => le_rfl) hwi.locallyIntegrable
  have hbound : ∀ k, ∫⁻ z, ENNReal.ofReal
      |((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) z| ^ q ≤
        ENNReal.ofReal B ^ q := by
    intro k
    obtain ⟨h1, h2, h3⟩ := moll hm hf p hp hwi hw (φ k)
    refine (sobolev hm _ h1 h2).trans ?_
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq0
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hfatou : ∫⁻ z, ENNReal.ofReal |w z| ^ q ≤ ENNReal.ofReal B ^ q := by
    calc ∫⁻ z, ENNReal.ofReal |w z| ^ q
        = ∫⁻ z, liminf (fun k => ENNReal.ofReal
            |((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) z| ^ q) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with z hz
          refine (Tendsto.liminf_eq ?_).symm
          exact (ENNReal.continuous_rpow_const.tendsto _).comp
            ((ENNReal.continuous_ofReal.tendsto _).comp hz.abs)
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal
            |((φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) z| ^ q) atTop := by
          refine lintegral_liminf_le fun k => ?_
          have h1 := (moll hm hf p hp hwi hw (φ k)).1.continuous
          exact (ENNReal.continuous_rpow_const.comp
            (ENNReal.continuous_ofReal.comp h1.abs)).measurable
      _ ≤ ENNReal.ofReal B ^ q := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨k, hk⟩ := hb.exists
          exact hk.trans (hbound k)
  have hfin : ENNReal.ofReal |∫ z, w z| ≤ ENNReal.ofReal (B ^ q) := by
    calc ENNReal.ofReal |∫ z, w z| ≤ ENNReal.ofReal (∫ z, |w z|) :=
          ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
      _ = ∫⁻ z, ENNReal.ofReal |w z| :=
          ofReal_integral_eq_lintegral_ofReal hwi.abs (Eventually.of_forall fun z => abs_nonneg _)
      _ ≤ ∫⁻ z, ENNReal.ofReal |w z| ^ q := by
          refine lintegral_mono_ae ?_
          filter_upwards [hwz] with z hz
          obtain ⟨k, hk⟩ := hz
          rw [hk]
          exact int_le_pow hq1 k
      _ ≤ ENNReal.ofReal B ^ q := hfatou
      _ = ENNReal.ofReal (B ^ q) := ENNReal.ofReal_rpow_of_nonneg hB0 hq0
  rw [volume_eq hm hf p hw, hVb, ← const_eq hm hA0 hV0]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin

end Asm

theorem main_proof :
    (∀ (d : ℕ) (J : E d →L[ℝ] E d) (γ : ℝ → E d) (K : NNReal),
      J.adjoint = -J → ‖J‖ ≤ 1 →
      LipschitzOnWith K γ (Icc 0 1) → γ 0 = γ 1 →
      4 * Real.pi * |OMA.S_mo_321556.skewArea J γ| ≤ (OMA.S_mo_321556.curveLength γ) ^ 2) ∧
    (∀ (k n : ℕ) (f : E (k + 2) → E n) (p : E n →L[ℝ] E (k + 2)),
      k + 2 < n → ContDiff ℝ ∞ f → ‖p‖ ≤ 1 →
      |OMA.S_mo_321556.projectedVolume p f| ≤ OMA.S_mo_321556.unitBallVolume (k + 2) *
        (OMA.S_mo_321556.sphereArea f /
          (((k + 2 : ℕ) : ℝ) * OMA.S_mo_321556.unitBallVolume (k + 2))) ^
          (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  refine ⟨fun d J γ K hJ hJ1 hγ hc => curve_part J γ K hJ hJ1 hγ hc, fun k n f p _ hf hp => ?_⟩
  have h := Asm.sphere_part (m := k + 2) (by omega) f p hf hp
  have e : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e] at h
  exact h

end M321556

theorem OMA.solution : type_of% @OMA.S_mo_321556.main :=
  M321556.main_proof
