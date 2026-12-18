import OMAReductions.R_mo_396509_R1

open MeasureTheory ProbabilityTheory Real Filter Set OMA.S_mo_396509
open scoped Topology

private lemma expPDFReal_eq_ite (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  unfold exponentialPDFReal gammaPDFReal
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]

private lemma integral_eq_Ioi_of_expPDFReal {r : ℝ} (g : ℝ → ℝ) :
    ∫ x : ℝ, g x * exponentialPDFReal r x =
      ∫ x in Ioi (0 : ℝ), g x * (r * Real.exp (-(r * x))) := by
  have h1 : ∫ x in Ici (0 : ℝ), g x * exponentialPDFReal r x =
      ∫ x : ℝ, g x * exponentialPDFReal r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [mem_Ici, not_le] at hx
    rw [expPDFReal_eq_ite, if_neg (not_le.mpr hx), mul_zero]
  rw [← h1, integral_Ici_eq_integral_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [expPDFReal_eq_ite, if_pos (le_of_lt hx)]

private lemma tendsto_linear_exp_neg {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    Tendsto (fun x : ℝ => (A * x + B) * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp : Tendsto (fun x : ℝ => (c * x) ^ 1 * Real.exp (-(c * x))) atTop (𝓝 0) :=
      h.comp (tendsto_id.const_mul_atTop hc)
    have hdiv : Tendsto (fun x : ℝ => c⁻¹ * ((c * x) ^ 1 * Real.exp (-(c * x)))) atTop (𝓝 (c⁻¹ * 0)) :=
      hcomp.const_mul c⁻¹
    rw [mul_zero] at hdiv
    refine hdiv.congr (fun x => ?_)
    simp only [pow_one]
    field_simp
  have h2 : Tendsto (fun x : ℝ => Real.exp (-(c * x))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have hcomb : Tendsto (fun x : ℝ => A * (x * Real.exp (-(c * x))) + B * Real.exp (-(c * x)))
      atTop (𝓝 (A * 0 + B * 0)) :=
    (h1.const_mul A).add (h2.const_mul B)
  simp only [mul_zero, add_zero] at hcomb
  refine hcomb.congr (fun x => by ring)

private lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x => Real.exp (-(c * x))) (Ioi a) := by
  have := integrableOn_exp_mul_Ioi (a := -c) (by linarith) a
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  ring_nf

private lemma integral_Ioi_exp_neg {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x in Ioi a, Real.exp (-(c * x)) = Real.exp (-(c * a)) / c := by
  let F : ℝ → ℝ := fun x => -(1 / c) * Real.exp (-(c * x))
  have hderiv : ∀ x ∈ Ici a, HasDerivAt F (Real.exp (-(c * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(c * t)) (-c) x := by
      simpa [neg_mul] using (hasDerivAt_id x).const_mul (-c)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) (Real.exp (-(c * x)) * (-c)) x := h1.exp
    have h3 := h2.const_mul (-(1 / c))
    have heq : -(1 / c) * (Real.exp (-(c * x)) * -c) = Real.exp (-(c * x)) := by
      have hcne : c ≠ 0 := hc.ne'
      field_simp [hcne]
    rwa [heq] at h3
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using tendsto_linear_exp_neg hc 0 (-(1 / c))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi hc a) htend
  dsimp [F] at h
  rw [h]; ring

private lemma integrableOn_mul_exp_neg_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun x => x * Real.exp (-(c * x))) (Ioi a) := by
  have hdom : IntegrableOn (fun x => ((|a| + 2 / c) * Real.exp (c * |a|)) * Real.exp (-(c / 2 * x))) (Ioi a) :=
    (integrableOn_exp_neg_mul_Ioi (by linarith : 0 < c / 2) a).const_mul ((|a| + 2 / c) * Real.exp (c * |a|))
  refine Integrable.mono' hdom (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxa : a < x := hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-(c * x)) = Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0, hexp_split]
    have hbound : x * Real.exp (-(c / 2 * x)) ≤ 2 / c := by
      have h1 : 1 + c / 2 * x ≤ Real.exp (c / 2 * x) := by
        have := Real.add_one_le_exp (c / 2 * x); linarith
      have h2 : c / 2 * x ≤ Real.exp (c / 2 * x) := by linarith
      have h3 : x * (c / 2) * Real.exp (-(c / 2 * x)) ≤ 1 := by
        rw [Real.exp_neg]
        have hpos : 0 < Real.exp (c / 2 * x) := Real.exp_pos _
        calc x * (c / 2) * (Real.exp (c / 2 * x))⁻¹
            ≤ Real.exp (c / 2 * x) * (Real.exp (c / 2 * x))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      have hc2 : 0 < c / 2 := by linarith
      have hdiv := (le_div_iff₀ hc2).mpr (by linarith : (x * Real.exp (-(c / 2 * x))) * (c / 2) ≤ 1)
      have heq : 1 / (c / 2) = 2 / c := by field_simp
      linarith
    have hle : x * Real.exp (-(c / 2 * x)) ≤ (|a| + 2 / c) * Real.exp (c * |a|) := by
      have h1 : 0 ≤ |a| := abs_nonneg a
      have h2 : (1 : ℝ) ≤ Real.exp (c * |a|) := Real.one_le_exp (by positivity)
      have h3 : x * Real.exp (-(c / 2 * x)) ≤ |a| + 2 / c := by linarith
      have hpos : 0 ≤ |a| + 2 / c := by positivity
      nlinarith
    calc x * (Real.exp (-(c / 2 * x)) * Real.exp (-(c / 2 * x)))
        = (x * Real.exp (-(c / 2 * x))) * Real.exp (-(c / 2 * x)) := by ring
      _ ≤ ((|a| + 2 / c) * Real.exp (c * |a|)) * Real.exp (-(c / 2 * x)) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  · push Not at hx0
    have habs : |x| ≤ |a| := by
      rw [abs_of_neg hx0]
      have : a < 0 := by linarith
      rw [abs_of_neg this]; linarith
    have hle : |x| ≤ |a| + 2 / c := by
      have hpos : 0 ≤ 2 / c := by positivity
      linarith
    have hexp_le : Real.exp (-(c * x)) ≤ Real.exp (c * |a|) * Real.exp (-(c / 2 * x)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : -x ≤ |a| := by linarith [abs_of_neg hx0]
      nlinarith
    calc |x| * Real.exp (-(c * x))
        ≤ (|a| + 2 / c) * Real.exp (-(c * x)) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ ≤ (|a| + 2 / c) * (Real.exp (c * |a|) * Real.exp (-(c / 2 * x))) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((|a| + 2 / c) * Real.exp (c * |a|)) * Real.exp (-(c / 2 * x)) := by ring

private lemma integral_Ioi_mul_exp_neg {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ x in Ioi a, x * Real.exp (-(c * x)) = (a / c + 1 / c ^ 2) * Real.exp (-(c * a)) := by
  let F : ℝ → ℝ := fun x => -(x / c + 1 / c ^ 2) * Real.exp (-(c * x))
  have hderiv : ∀ x ∈ Ici a, HasDerivAt F (x * Real.exp (-(c * x))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(t / c + 1 / c ^ 2)) (-(1 / c)) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(1 / c) * t + (-(1 / c ^ 2))) (-(1 / c)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-(1 / c))).add_const (-(1 / c ^ 2))
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      ring
    have h1 : HasDerivAt (fun t : ℝ => -(c * t)) (-c) x := by
      simpa [neg_mul] using (hasDerivAt_id x).const_mul (-c)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(c * t))) (Real.exp (-(c * x)) * (-c)) x := h1.exp
    have hmul := hlin.mul hexp
    have heq : -(1 / c) * Real.exp (-(c * x)) + -(x / c + 1 / c ^ 2) * (Real.exp (-(c * x)) * -c) =
        x * Real.exp (-(c * x)) := by
      have hcne : c ≠ 0 := hc.ne'
      field_simp [hcne]
      ring
    rwa [heq] at hmul
  have htend : Tendsto F atTop (𝓝 0) := by
    have h := tendsto_linear_exp_neg hc (-(1 / c)) (-(1 / c ^ 2))
    refine h.congr (fun x => ?_)
    dsimp [F]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_mul_exp_neg_Ioi hc a) htend
  dsimp [F] at h
  linarith

private lemma integral_abs_sub_expPDFReal {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ y : ℝ, |a - y| * exponentialPDFReal r y = a - 1 / r + (2 / r) * Real.exp (-(r * a)) := by
  rw [integral_eq_Ioi_of_expPDFReal]
  have hunion : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := (Ioc_union_Ioi_eq_Ioi ha).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) := Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun y => |a - y| * (r * Real.exp (-(r * y)))) (Ioc 0 a) := by
    have hcont : Continuous (fun y => |a - y| * (r * Real.exp (-(r * y)))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun y => |a - y| * (r * Real.exp (-(r * y)))) (Ioi a) := by
    have hcongr : EqOn (fun y => |a - y| * (r * Real.exp (-(r * y))))
        (fun y => r * (y * Real.exp (-(r * y))) + (-(r * a)) * Real.exp (-(r * y))) (Ioi a) := by
      intro y hy
      dsimp only
      rw [mem_Ioi] at hy
      rw [abs_of_neg (by linarith)]
      ring
    have hint_sum : IntegrableOn (fun y => r * (y * Real.exp (-(r * y))) + (-(r * a)) * Real.exp (-(r * y))) (Ioi a) :=
      ((integrableOn_mul_exp_neg_Ioi hr a).const_mul r).add ((integrableOn_exp_neg_mul_Ioi hr a).const_mul (-(r * a)))
    exact hint_sum.congr_fun hcongr.symm measurableSet_Ioi
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  -- Part 1: ∫ y in Ioc 0 a, (a - y) * r * exp(-r*y)
  have hpart1 : ∫ y in Ioc 0 a, |a - y| * (r * Real.exp (-(r * y))) =
      a - 1 / r + (1 / r) * Real.exp (-(r * a)) := by
    have hcongr : ∫ y in Ioc 0 a, |a - y| * (r * Real.exp (-(r * y))) =
        ∫ y in (0 : ℝ)..a, (a - y) * (r * Real.exp (-(r * y))) := by
      rw [intervalIntegral.integral_of_le ha]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      dsimp only
      rw [abs_of_nonneg (by linarith [hy.2])]
    rw [hcongr]
    let G : ℝ → ℝ := fun y => (y - a + 1 / r) * Real.exp (-(r * y))
    have hderiv : ∀ y ∈ uIcc 0 a, HasDerivAt G ((a - y) * (r * Real.exp (-(r * y)))) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ => t - a + 1 / r) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const a).add_const (1 / r)
      have h1 : HasDerivAt (fun t : ℝ => -(r * t)) (-r) y := by
        simpa [neg_mul] using (hasDerivAt_id y).const_mul (-r)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(r * t))) (Real.exp (-(r * y)) * (-r)) y := h1.exp
      have hmul := hlin.mul hexp
      have heq : 1 * Real.exp (-(r * y)) + (y - a + 1 / r) * (Real.exp (-(r * y)) * -r) =
          (a - y) * (r * Real.exp (-(r * y))) := by
        have hrne : r ≠ 0 := hr.ne'
        field_simp [hrne]
        ring
      rwa [heq] at hmul
    have hint_iv : IntervalIntegrable (fun y => (a - y) * (r * Real.exp (-(r * y)))) volume 0 a :=
      (by fun_prop : Continuous (fun y => (a - y) * (r * Real.exp (-(r * y))))).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    dsimp [G]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    ring
  -- Part 2: ∫ y in Ioi a, (y - a) * r * exp(-r*y)
  have hpart2 : ∫ y in Ioi a, |a - y| * (r * Real.exp (-(r * y))) =
      (1 / r) * Real.exp (-(r * a)) := by
    have hcongr : ∫ y in Ioi a, |a - y| * (r * Real.exp (-(r * y))) =
        ∫ y in Ioi a, (r * (y * Real.exp (-(r * y))) + (-(r * a)) * Real.exp (-(r * y))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [mem_Ioi] at hy
      rw [abs_of_neg (by linarith)]
      ring
    rw [hcongr, integral_add ((integrableOn_mul_exp_neg_Ioi hr a).const_mul r)
      ((integrableOn_exp_neg_mul_Ioi hr a).const_mul (-(r * a))),
      integral_const_mul, integral_const_mul,
      integral_Ioi_mul_exp_neg hr a, integral_Ioi_exp_neg hr a]
    field_simp
    ring
  rw [hpart1, hpart2]
  ring

private lemma spread_expPDFReal {r : ℝ} (hr : 0 < r) :
    spread (exponentialPDFReal r) = 1 / r := by
  unfold spread
  have hinner : ∀ x : ℝ, (∫ y : ℝ, |x - y| * exponentialPDFReal r x * exponentialPDFReal r y) =
      (∫ y : ℝ, |x - y| * exponentialPDFReal r y) * exponentialPDFReal r x := by
    intro x
    have h1 : (fun y => |x - y| * exponentialPDFReal r x * exponentialPDFReal r y) =
        fun y => exponentialPDFReal r x * (|x - y| * exponentialPDFReal r y) := by
      ext y; ring
    rw [h1, integral_const_mul, mul_comm]
  simp_rw [hinner]
  rw [integral_eq_Ioi_of_expPDFReal]
  have hcongr : ∫ x in Ioi (0 : ℝ), (∫ y : ℝ, |x - y| * exponentialPDFReal r y) * (r * Real.exp (-(r * x))) =
      ∫ x in Ioi (0 : ℝ), (r * (x * Real.exp (-(r * x))) + (-1) * Real.exp (-(r * x)) +
        2 * Real.exp (-((2 * r) * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [integral_abs_sub_expPDFReal hr (le_of_lt hx)]
    have hexp2 : Real.exp (-(r * x)) * Real.exp (-(r * x)) = Real.exp (-((2 * r) * x)) := by
      rw [← Real.exp_add]; ring_nf
    have hrne : r ≠ 0 := hr.ne'
    calc (x - 1 / r + 2 / r * Real.exp (-(r * x))) * (r * Real.exp (-(r * x)))
        = r * (x * Real.exp (-(r * x))) + (-1) * Real.exp (-(r * x)) +
          2 * (Real.exp (-(r * x)) * Real.exp (-(r * x))) := by field_simp; ring
      _ = r * (x * Real.exp (-(r * x))) + (-1) * Real.exp (-(r * x)) +
          2 * Real.exp (-((2 * r) * x)) := by rw [hexp2]
  rw [hcongr]
  have hi1 : IntegrableOn (fun x => r * (x * Real.exp (-(r * x)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_Ioi hr 0).const_mul r
  have hi2 : IntegrableOn (fun x => (-1) * Real.exp (-(r * x))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (c := r) hr 0).const_mul (-1)
  have hi3 : IntegrableOn (fun x => 2 * Real.exp (-((2 * r) * x))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (by linarith : 0 < 2 * r) 0).const_mul 2
  have hi12 : IntegrableOn (fun x => r * (x * Real.exp (-(r * x))) + (-1) * Real.exp (-(r * x))) (Ioi 0) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_mul_exp_neg hr 0, integral_Ioi_exp_neg hr 0,
    integral_Ioi_exp_neg (by linarith : 0 < 2 * r) 0]
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, zero_add, mul_one]
  field_simp
  ring

private lemma triple_expPDFReal {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r x *
      exponentialPDFReal r y * exponentialPDFReal r z) = 8 / (9 * r) := by
  have hinner_z : ∀ x y : ℝ,
      (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y *
        exponentialPDFReal r z) =
      (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y *
        exponentialPDFReal r x := by
    intro x y
    have h1 : (fun z => |(x + y) / 2 - z| * exponentialPDFReal r x * exponentialPDFReal r y *
        exponentialPDFReal r z) =
        fun z => (exponentialPDFReal r y * exponentialPDFReal r x) *
          (|(x + y) / 2 - z| * exponentialPDFReal r z) := by
      ext z; ring
    rw [h1, integral_const_mul]; ring
  simp_rw [hinner_z]
  have hinner_y : ∀ x : ℝ,
      (∫ y : ℝ, (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y *
        exponentialPDFReal r x) =
      (∫ y : ℝ, (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y) *
        exponentialPDFReal r x := by
    intro x
    have h1 : (fun y => (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) *
        exponentialPDFReal r y * exponentialPDFReal r x) =
        fun y => exponentialPDFReal r x *
          ((∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y) := by
      ext y; ring
    rw [h1, integral_const_mul, mul_comm]
  simp_rw [hinner_y]
  rw [integral_eq_Ioi_of_expPDFReal]
  have hy_eval : ∀ x : ℝ, 0 < x →
      (∫ y : ℝ, (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y) =
      x / 2 - 1 / (2 * r) + (4 / (3 * r)) * Real.exp (-(r / 2 * x)) := by
    intro x hx
    rw [integral_eq_Ioi_of_expPDFReal]
    have hcongr : ∫ y in Ioi (0 : ℝ), (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) *
          (r * Real.exp (-(r * y))) =
        ∫ y in Ioi (0 : ℝ), ((r / 2) * (y * Real.exp (-(r * y))) +
          (r * x / 2 - 1) * Real.exp (-(r * y)) +
          (2 * Real.exp (-(r / 2 * x))) * Real.exp (-((3 * r / 2) * y))) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      dsimp only
      rw [integral_abs_sub_expPDFReal hr (by linarith [mem_Ioi.mp hy] : 0 ≤ (x + y) / 2)]
      have hexp : Real.exp (-(r * ((x + y) / 2))) * Real.exp (-(r * y)) =
          Real.exp (-(r / 2 * x)) * Real.exp (-((3 * r / 2) * y)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have hrne : r ≠ 0 := hr.ne'
      calc ((x + y) / 2 - 1 / r + 2 / r * Real.exp (-(r * ((x + y) / 2)))) * (r * Real.exp (-(r * y)))
          = (r / 2) * (y * Real.exp (-(r * y))) + (r * x / 2 - 1) * Real.exp (-(r * y)) +
            2 * (Real.exp (-(r * ((x + y) / 2))) * Real.exp (-(r * y))) := by field_simp; ring
        _ = (r / 2) * (y * Real.exp (-(r * y))) + (r * x / 2 - 1) * Real.exp (-(r * y)) +
            (2 * Real.exp (-(r / 2 * x))) * Real.exp (-((3 * r / 2) * y)) := by rw [hexp]; ring
    rw [hcongr]
    have hi1 : IntegrableOn (fun y => (r / 2) * (y * Real.exp (-(r * y)))) (Ioi 0) :=
      (integrableOn_mul_exp_neg_Ioi hr 0).const_mul (r / 2)
    have hi2 : IntegrableOn (fun y => (r * x / 2 - 1) * Real.exp (-(r * y))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi (c := r) hr 0).const_mul (r * x / 2 - 1)
    have hi3 : IntegrableOn (fun y => (2 * Real.exp (-(r / 2 * x))) * Real.exp (-((3 * r / 2) * y))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi (c := 3 * r / 2) (by linarith) 0).const_mul (2 * Real.exp (-(r / 2 * x)))
    have hi12 : IntegrableOn (fun y => (r / 2) * (y * Real.exp (-(r * y))) + (r * x / 2 - 1) * Real.exp (-(r * y))) (Ioi 0) := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_mul_exp_neg hr 0, integral_Ioi_exp_neg hr 0,
      integral_Ioi_exp_neg (by linarith : 0 < 3 * r / 2) 0]
    simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, zero_add, mul_one]
    field_simp
    ring
  have hcongr_x : ∫ x in Ioi (0 : ℝ),
        (∫ y : ℝ, (∫ z : ℝ, |(x + y) / 2 - z| * exponentialPDFReal r z) * exponentialPDFReal r y) *
          (r * Real.exp (-(r * x))) =
      ∫ x in Ioi (0 : ℝ), ((r / 2) * (x * Real.exp (-(r * x))) +
        (-(1 / 2)) * Real.exp (-(r * x)) +
        (4 / 3) * Real.exp (-((3 * r / 2) * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [hy_eval x hx]
    have hexp : Real.exp (-(r / 2 * x)) * Real.exp (-(r * x)) = Real.exp (-((3 * r / 2) * x)) := by
      rw [← Real.exp_add]; ring_nf
    have hrne : r ≠ 0 := hr.ne'
    calc (x / 2 - 1 / (2 * r) + 4 / (3 * r) * Real.exp (-(r / 2 * x))) * (r * Real.exp (-(r * x)))
        = (r / 2) * (x * Real.exp (-(r * x))) + (-(1 / 2)) * Real.exp (-(r * x)) +
          (4 / 3) * (Real.exp (-(r / 2 * x)) * Real.exp (-(r * x))) := by field_simp; ring
      _ = (r / 2) * (x * Real.exp (-(r * x))) + (-(1 / 2)) * Real.exp (-(r * x)) +
          (4 / 3) * Real.exp (-((3 * r / 2) * x)) := by rw [hexp]
  rw [hcongr_x]
  have hi1 : IntegrableOn (fun x => (r / 2) * (x * Real.exp (-(r * x)))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_Ioi hr 0).const_mul (r / 2)
  have hi2 : IntegrableOn (fun x => (-(1 / 2)) * Real.exp (-(r * x))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (c := r) hr 0).const_mul (-(1 / 2))
  have hi3 : IntegrableOn (fun x => (4 / 3) * Real.exp (-((3 * r / 2) * x))) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi (c := 3 * r / 2) (by linarith) 0).const_mul (4 / 3)
  have hi12 : IntegrableOn (fun x => (r / 2) * (x * Real.exp (-(r * x))) + (-(1 / 2)) * Real.exp (-(r * x))) (Ioi 0) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_mul_exp_neg hr 0, integral_Ioi_exp_neg hr 0,
    integral_Ioi_exp_neg (by linarith : 0 < 3 * r / 2) 0]
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div, zero_add, mul_one]
  field_simp
  ring

private lemma isLogConcavePDF_exp1 : IsLogConcavePDF (exponentialPDFReal 1) := by
  refine ⟨measurable_exponentialPDFReal 1, exponentialPDFReal_nonneg one_pos, ?_, ?_⟩
  · have h1 : (∫ x : ℝ, (1 : ℝ) * exponentialPDFReal 1 x) =
        ∫ x in Ioi (0 : ℝ), (1 : ℝ) * (1 * Real.exp (-(1 * x))) :=
      integral_eq_Ioi_of_expPDFReal (r := 1) (fun _ => 1)
    simp only [one_mul] at h1
    have h2 := integral_Ioi_exp_neg one_pos 0
    simp only [one_mul, mul_zero, neg_zero, Real.exp_zero, div_one] at h2
    rw [h1, h2]
  · intro x y t ht0 ht1
    by_cases hx : 0 ≤ x
    · by_cases hy : 0 ≤ y
      · have hxy : 0 ≤ (1 - t) * x + t * y := by nlinarith
        rw [expPDFReal_eq_ite, expPDFReal_eq_ite, expPDFReal_eq_ite,
          if_pos hx, if_pos hy, if_pos hxy]
        simp only [one_mul]
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        apply le_of_eq
        congr 1
        ring
      · rw [expPDFReal_eq_ite, expPDFReal_eq_ite, if_neg hy, Real.zero_rpow ht0.ne', mul_zero]
        exact exponentialPDFReal_nonneg one_pos _
    · rw [expPDFReal_eq_ite, if_neg hx, Real.zero_rpow (by linarith : 1 - t ≠ 0), zero_mul]
      exact exponentialPDFReal_nonneg one_pos _

theorem OMA.solution : OMA.R_mo_396509_R1.H2 := by
  intro c hc
  have h1 := hc (exponentialPDFReal 1) isLogConcavePDF_exp1
  have hsp : spread (exponentialPDFReal 1) = 1 := by
    simpa using spread_expPDFReal one_pos
  have hgn : gain (exponentialPDFReal 1) = 1 / 9 := by
    unfold gain
    rw [spread_expPDFReal one_pos, triple_expPDFReal one_pos]
    norm_num
  rw [hsp, hgn] at h1
  linarith
