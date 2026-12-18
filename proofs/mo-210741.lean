import OMAStatements.S_mo_210741

open Set Filter MeasureTheory
open scoped ContinuousAlternatingMap Topology
open OMA.S_mo_210741

namespace OMA.P_mo_210741

lemma continuous_r2 : Continuous r2 := by
  unfold r2
  fun_prop

lemma isCompact_annulus : IsCompact annulus := by
  have hclosed : IsClosed annulus := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const continuous_r2
    · exact isClosed_le continuous_r2 continuous_const
  have hsub : annulus ⊆ Metric.closedBall (0 : Plane) 2 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp2 : p.1 ^ 2 + p.2 ^ 2 ≤ 4 := hp.2
    have h1 : |p.1| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg p.2]
    have h2 : |p.2| ≤ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg p.1]
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using h1) (by simpa [Real.norm_eq_abs] using h2)
  exact (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset hclosed hsub

lemma permute_involutive (s : Bool) (p : Plane) : permute s (permute s p) = p := by
  cases s <;> simp [permute]

lemma r2_permute (s : Bool) (p : Plane) : r2 (permute s p) = r2 p := by
  cases s <;> simp [permute, r2, add_comm]

lemma isOpen_sector (s : Bool) (ε : ℝ) : IsOpen (sector s ε) := by
  have hcont : Continuous (fun p : Plane => ε * (permute s p).2) := by
    cases s
    · change Continuous (fun p : Plane => ε * p.2)
      fun_prop
    · change Continuous (fun p : Plane => ε * p.1)
      fun_prop
  exact isOpen_lt continuous_const hcont

lemma isOpen_chartTarget : IsOpen chartTarget := by
  have hcont : Continuous (fun q : Plane => q.2 - q.1 ^ 2) := by fun_prop
  exact isOpen_lt continuous_const hcont

lemma contDiff_chart (s : Bool) : ContDiff ℝ ⊤ (chart s) := by
  cases s
  · change ContDiff ℝ ⊤ (fun p : Plane => (p.1, p.1 ^ 2 + p.2 ^ 2))
    fun_prop
  · change ContDiff ℝ ⊤ (fun p : Plane => (p.2, p.1 ^ 2 + p.2 ^ 2))
    fun_prop

lemma contDiffOn_unchart (s : Bool) (ε : ℝ) : ContDiffOn ℝ ⊤ (unchart s ε) chartTarget := by
  have hsub : ContDiffOn ℝ ⊤ (fun q : Plane => q.2 - q.1 ^ 2) chartTarget := by
    exact (ContDiff.sub contDiff_snd (contDiff_fst.pow 2)).contDiffOn
  have hsqrt : ContDiffOn ℝ ⊤ (fun q : Plane => Real.sqrt (q.2 - q.1 ^ 2)) chartTarget := by
    refine hsub.sqrt ?_
    intro q hq
    exact ne_of_gt hq
  have hmul : ContDiffOn ℝ ⊤ (fun q : Plane => ε * Real.sqrt (q.2 - q.1 ^ 2)) chartTarget :=
    contDiffOn_const.mul hsqrt
  cases s
  · change ContDiffOn ℝ ⊤ (fun q : Plane => (q.1, ε * Real.sqrt (q.2 - q.1 ^ 2))) chartTarget
    exact contDiffOn_fst.prodMk hmul
  · change ContDiffOn ℝ ⊤ (fun q : Plane => (ε * Real.sqrt (q.2 - q.1 ^ 2), q.1)) chartTarget
    exact hmul.prodMk contDiffOn_fst

lemma mapsTo_chart (s : Bool) (ε : ℝ) : MapsTo (chart s) (sector s ε) chartTarget := by
  intro p hp
  have hpos : 0 < ε * (permute s p).2 := hp
  have hne : (permute s p).2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  change 0 < r2 p - (permute s p).1 ^ 2
  rw [← r2_permute s p]
  unfold r2
  have : (permute s p).1 ^ 2 + (permute s p).2 ^ 2 - (permute s p).1 ^ 2 = (permute s p).2 ^ 2 := by ring
  rw [this]
  exact sq_pos_of_ne_zero hne

lemma mapsTo_unchart (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) :
    MapsTo (unchart s ε) chartTarget (sector s ε) := by
  intro q hq
  change 0 < ε * (permute s (unchart s ε q)).2
  unfold unchart
  rw [permute_involutive]
  have hmul : ε * (ε * Real.sqrt (q.2 - q.1 ^ 2)) = Real.sqrt (q.2 - q.1 ^ 2) := by
    calc ε * (ε * Real.sqrt (q.2 - q.1 ^ 2)) = ε ^ 2 * Real.sqrt (q.2 - q.1 ^ 2) := by ring
    _ = 1 * Real.sqrt (q.2 - q.1 ^ 2) := by rw [hε]
    _ = Real.sqrt (q.2 - q.1 ^ 2) := one_mul _
  rw [hmul]
  exact Real.sqrt_pos.mpr hq

lemma leftInvOn_unchart (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) :
    LeftInvOn (unchart s ε) (chart s) (sector s ε) := by
  intro p hp
  have hpos : 0 < ε * (permute s p).2 := hp
  unfold unchart chart
  have hdiff : r2 p - (permute s p).1 ^ 2 = (permute s p).2 ^ 2 := by
    rw [← r2_permute s p]
    unfold r2
    ring
  rw [hdiff, Real.sqrt_sq_eq_abs]
  have heq : ε * |(permute s p).2| = (permute s p).2 := by
    have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
    rcases hε_cases with rfl | rfl
    · simp only [one_mul] at hpos ⊢
      exact abs_of_pos hpos
    · simp only [neg_mul, one_mul, neg_pos] at hpos ⊢
      rw [abs_of_neg hpos, neg_neg]
  rw [heq]
  exact permute_involutive s p

lemma rightInvOn_unchart (s : Bool) (ε : ℝ) (hε : ε ^ 2 = 1) :
    RightInvOn (unchart s ε) (chart s) chartTarget := by
  intro q hq
  unfold chart unchart
  rw [permute_involutive]
  ext
  · rfl
  · simp only [r2_permute]
    unfold r2
    have hsq : (ε * Real.sqrt (q.2 - q.1 ^ 2)) ^ 2 = q.2 - q.1 ^ 2 := by
      rw [mul_pow, hε, one_mul, Real.sq_sqrt (le_of_lt hq)]
    linarith

lemma charts_prop :
    ∀ p ∈ annulus, ∃ s ε, ε ^ 2 = 1 ∧ p ∈ sector s ε ∧
      IsOpen (sector s ε) ∧ IsOpen chartTarget ∧
      ContDiff ℝ ⊤ (chart s) ∧ ContDiffOn ℝ ⊤ (unchart s ε) chartTarget ∧
      MapsTo (chart s) (sector s ε) chartTarget ∧ MapsTo (unchart s ε) chartTarget (sector s ε) ∧
      LeftInvOn (unchart s ε) (chart s) (sector s ε) ∧
      RightInvOn (unchart s ε) (chart s) chartTarget ∧
      (∀ q, q ∈ annulus ↔ (chart s q).2 ∈ Icc ((1 : ℝ) / 4) 4) ∧
      (fderiv ℝ (unchart s ε) (chart s p)).comp (fderiv ℝ (chart s) p) =
        ContinuousLinearMap.id ℝ Plane ∧
      (fderiv ℝ (chart s) p).comp (fderiv ℝ (unchart s ε) (chart s p)) =
        ContinuousLinearMap.id ℝ Plane := by
  intro p hp
  have hr2 : (1 : ℝ) / 4 ≤ p.1 ^ 2 + p.2 ^ 2 := hp.1
  have hex : ∃ s ε, ε ^ 2 = 1 ∧ p ∈ sector s ε := by
    by_cases h2 : p.2 ≠ 0
    · refine ⟨false, if 0 < p.2 then 1 else -1, ?_, ?_⟩
      · split_ifs <;> norm_num
      · change 0 < (if 0 < p.2 then 1 else -1) * p.2
        split_ifs with h
        · linarith
        · have : p.2 < 0 := lt_of_le_of_ne (not_lt.mp h) h2
          linarith
    · push_neg at h2
      have h1 : p.1 ≠ 0 := by
        intro h10
        rw [h10, h2] at hr2
        norm_num at hr2
      refine ⟨true, if 0 < p.1 then 1 else -1, ?_, ?_⟩
      · split_ifs <;> norm_num
      · change 0 < (if 0 < p.1 then 1 else -1) * p.1
        split_ifs with h
        · linarith
        · have : p.1 < 0 := lt_of_le_of_ne (not_lt.mp h) h1
          linarith
  rcases hex with ⟨s, ε, hε, hp_sec⟩
  refine ⟨s, ε, hε, hp_sec, isOpen_sector s ε, isOpen_chartTarget, contDiff_chart s,
    contDiffOn_unchart s ε, mapsTo_chart s ε, mapsTo_unchart s ε hε,
    leftInvOn_unchart s ε hε, rightInvOn_unchart s ε hε, ?_, ?_, ?_⟩
  · intro q
    rfl
  · have hdiff1 : DifferentiableAt ℝ (chart s) p :=
      (contDiff_chart s).differentiable (by simp) p
    have hq_mem : chart s p ∈ chartTarget := mapsTo_chart s ε hp_sec
    have hdiff2 : DifferentiableAt ℝ (unchart s ε) (chart s p) :=
      ((contDiffOn_unchart s ε).differentiableOn (by simp)).differentiableAt
        (isOpen_chartTarget.mem_nhds hq_mem)
    have hcomp : HasFDerivAt (unchart s ε ∘ chart s)
        ((fderiv ℝ (unchart s ε) (chart s p)).comp (fderiv ℝ (chart s) p)) p :=
      hdiff2.hasFDerivAt.comp p hdiff1.hasFDerivAt
    have heq : (unchart s ε ∘ chart s) =ᶠ[𝓝 p] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨sector s ε, (isOpen_sector s ε).mem_nhds hp_sec, leftInvOn_unchart s ε hε⟩
    have hid : HasFDerivAt (unchart s ε ∘ chart s) (ContinuousLinearMap.id ℝ Plane) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq heq
    exact hcomp.unique hid
  · have hq_mem : chart s p ∈ chartTarget := mapsTo_chart s ε hp_sec
    have hdiff1 : DifferentiableAt ℝ (chart s) p :=
      (contDiff_chart s).differentiable (by simp) p
    have hdiff2 : DifferentiableAt ℝ (unchart s ε) (chart s p) :=
      ((contDiffOn_unchart s ε).differentiableOn (by simp)).differentiableAt
        (isOpen_chartTarget.mem_nhds hq_mem)
    have hleft : unchart s ε (chart s p) = p := leftInvOn_unchart s ε hε hp_sec
    have hdiff1' : DifferentiableAt ℝ (chart s) (unchart s ε (chart s p)) := by
      rwa [hleft]
    have hcomp : HasFDerivAt (chart s ∘ unchart s ε)
        ((fderiv ℝ (chart s) (unchart s ε (chart s p))).comp
          (fderiv ℝ (unchart s ε) (chart s p))) (chart s p) :=
      hdiff1'.hasFDerivAt.comp (chart s p) hdiff2.hasFDerivAt
    rw [hleft] at hcomp
    have heq : (chart s ∘ unchart s ε) =ᶠ[𝓝 (chart s p)] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨chartTarget, isOpen_chartTarget.mem_nhds hq_mem, rightInvOn_unchart s ε hε⟩
    have hid : HasFDerivAt (chart s ∘ unchart s ε) (ContinuousLinearMap.id ℝ Plane) (chart s p) :=
      (hasFDerivAt_id (chart s p)).congr_of_eventuallyEq heq
    exact hcomp.unique hid

lemma contDiff_chartMetric :
    ContDiff ℝ ⊤ (fun z : Plane × Plane × Plane => chartMetric z.1 z.2.1 z.2.2) := by
  have heq : (fun z : Plane × Plane × Plane => chartMetric z.1 z.2.1 z.2.2) =
      (fun z : Plane × Plane × Plane =>
        (z.1.1 * z.2.1.2 - z.1.2 * z.2.1.1) *
          (z.1.1 * z.2.2.1 + z.1.2 * z.2.2.2 +
            ((z.1.1 ^ 2 + z.1.2 ^ 2) - 1) / 2 * (z.1.1 * z.2.2.2 - z.1.2 * z.2.2.1)) +
        (z.1.1 * z.2.1.1 + z.1.2 * z.2.1.2 +
          ((z.1.1 ^ 2 + z.1.2 ^ 2) - 1) / 2 * (z.1.1 * z.2.1.2 - z.1.2 * z.2.1.1)) *
          (z.1.1 * z.2.2.2 - z.1.2 * z.2.2.1)) := by
    ext z
    rfl
  rw [heq]
  fun_prop

lemma det_chartMetric_neg :
    ∀ p ∈ annulus,
      chartMetric p (1, 0) (1, 0) * chartMetric p (0, 1) (0, 1) -
        chartMetric p (1, 0) (0, 1) * chartMetric p (0, 1) (1, 0) < 0 := by
  intro p hp
  have hval :
      chartMetric p (1, 0) (1, 0) * chartMetric p (0, 1) (0, 1) -
        chartMetric p (1, 0) (0, 1) * chartMetric p (0, 1) (1, 0) = -(r2 p) ^ 2 := by
    change metric p (1, 0) (1, 0) * metric p (0, 1) (0, 1) -
      metric p (1, 0) (0, 1) * metric p (0, 1) (1, 0) = -(r2 p) ^ 2
    simp only [metric, radial, angular, r2]
    ring
  rw [hval]
  have hr : 0 < r2 p := lt_of_lt_of_le (by norm_num) hp.1
  nlinarith

lemma metricDerivative_eq (p d u w : Plane) :
    metricDerivative p d u w =
      angular d u * radial p w +
      angular p u * (d.1 * w.1 + d.2 * w.2 + (p.1 * d.1 + p.2 * d.2) * angular p w +
        (r2 p - 1) / 2 * angular d w) +
      (d.1 * u.1 + d.2 * u.2 + (p.1 * d.1 + p.2 * d.2) * angular p u +
        (r2 p - 1) / 2 * angular d u) * angular p w +
      radial p u * angular d w := by
  unfold metricDerivative
  have hstep0 : step 0 p d = p := by simp [step]
  have h1 : HasDerivAt (fun a => p.1 + a * d.1) d.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.1).const_add p.1
  have h2 : HasDerivAt (fun a => p.2 + a * d.2) d.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.2).const_add p.2
  have hr2 : HasDerivAt (fun a => r2 (step a p d)) (2 * (p.1 * d.1 + p.2 * d.2)) 0 := by
    have ha := (h1.pow 2).add (h2.pow 2)
    have hval : ((2 : ℕ) : ℝ) * (p.1 + 0 * d.1) ^ (2 - 1) * d.1 +
        ((2 : ℕ) : ℝ) * (p.2 + 0 * d.2) ^ (2 - 1) * d.2 =
        2 * (p.1 * d.1 + p.2 * d.2) := by norm_num; ring
    rw [hval] at ha
    exact ha
  have hang : ∀ z : Plane, HasDerivAt (fun a => angular (step a p d) z) (angular d z) 0 := by
    intro z
    exact (h1.mul_const z.2).sub (h2.mul_const z.1)
  have hrad : ∀ z : Plane,
      HasDerivAt (fun a => radial (step a p d) z)
        (d.1 * z.1 + d.2 * z.2 + (p.1 * d.1 + p.2 * d.2) * angular p z +
          (r2 p - 1) / 2 * angular d z) 0 := by
    intro z
    have hlin : HasDerivAt (fun a => (p.1 + a * d.1) * z.1 + (p.2 + a * d.2) * z.2)
        (d.1 * z.1 + d.2 * z.2) 0 :=
      (h1.mul_const z.1).add (h2.mul_const z.2)
    have hcoeff : HasDerivAt (fun a => (r2 (step a p d) - 1) / 2) (p.1 * d.1 + p.2 * d.2) 0 := by
      have ha := (hr2.sub_const 1).div_const 2
      have hval : 2 * (p.1 * d.1 + p.2 * d.2) / 2 = p.1 * d.1 + p.2 * d.2 := by ring
      rw [hval] at ha
      exact ha
    have htot := hlin.add (hcoeff.mul (hang z))
    rw [hstep0] at htot
    have hval :
        d.1 * z.1 + d.2 * z.2 +
          ((p.1 * d.1 + p.2 * d.2) * angular p z + (r2 p - 1) / 2 * angular d z) =
        d.1 * z.1 + d.2 * z.2 + (p.1 * d.1 + p.2 * d.2) * angular p z +
          (r2 p - 1) / 2 * angular d z := by ring
    rw [hval] at htot
    exact htot
  have hmet : HasDerivAt (fun a => metric (step a p d) u w)
      (angular d u * radial p w +
      angular p u * (d.1 * w.1 + d.2 * w.2 + (p.1 * d.1 + p.2 * d.2) * angular p w +
        (r2 p - 1) / 2 * angular d w) +
      (d.1 * u.1 + d.2 * u.2 + (p.1 * d.1 + p.2 * d.2) * angular p u +
        (r2 p - 1) / 2 * angular d u) * angular p w +
      radial p u * angular d w) 0 := by
    have hstep0 : step 0 p d = p := by simp [step]
    have htot := ((hang u).mul (hrad w)).add ((hrad u).mul (hang w))
    rw [hstep0] at htot
    have hval :
        angular d u * radial p w +
          angular p u * (d.1 * w.1 + d.2 * w.2 + (p.1 * d.1 + p.2 * d.2) * angular p w +
            (r2 p - 1) / 2 * angular d w) +
          ((d.1 * u.1 + d.2 * u.2 + (p.1 * d.1 + p.2 * d.2) * angular p u +
            (r2 p - 1) / 2 * angular d u) * angular p w +
            radial p u * angular d w) =
        angular d u * radial p w +
          angular p u * (d.1 * w.1 + d.2 * w.2 + (p.1 * d.1 + p.2 * d.2) * angular p w +
            (r2 p - 1) / 2 * angular d w) +
          (d.1 * u.1 + d.2 * u.2 + (p.1 * d.1 + p.2 * d.2) * angular p u +
            (r2 p - 1) / 2 * angular d u) * angular p w +
          radial p u * angular d w := by ring
    rw [hval] at htot
    exact htot
  exact hmet.deriv

lemma isAffineAcceleration_unitCircle (θ u : ℝ) :
    isAffineAcceleration (Real.cos θ, Real.sin θ)
      (-u * Real.sin θ, u * Real.cos θ)
      (-(u ^ 2) * Real.sin θ - (u ^ 2) * Real.cos θ,
       (u ^ 2) * Real.cos θ - (u ^ 2) * Real.sin θ) := by
  intro w
  simp only [christoffelLower, metricDerivative_eq, metric, radial, angular, r2]
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hc3 : Real.cos θ ^ 3 = Real.cos θ * (1 - Real.sin θ ^ 2) := by
    calc Real.cos θ ^ 3 = Real.cos θ * Real.cos θ ^ 2 := by ring
    _ = Real.cos θ * (1 - Real.sin θ ^ 2) := by rw [hc2]
  have hc4 : Real.cos θ ^ 4 = (1 - Real.sin θ ^ 2) ^ 2 := by
    calc Real.cos θ ^ 4 = (Real.cos θ ^ 2) ^ 2 := by ring
    _ = (1 - Real.sin θ ^ 2) ^ 2 := by rw [hc2]
  have hc5 : Real.cos θ ^ 5 = Real.cos θ * (1 - Real.sin θ ^ 2) ^ 2 := by
    calc Real.cos θ ^ 5 = Real.cos θ * (Real.cos θ ^ 2) ^ 2 := by ring
    _ = Real.cos θ * (1 - Real.sin θ ^ 2) ^ 2 := by rw [hc2]
  ring_nf
  rw [hc5, hc4, hc3, hc2]
  ring

lemma no_compact_affineInvariant :
    ¬ ∃ K : Set (Plane × Plane), IsCompact K ∧ hasRayRepresentatives K ∧ affineInvariant K := by
  rintro ⟨K, hK_compact, hK_ray, hK_inv⟩
  have hp0 : ((1 : ℝ), (0 : ℝ)) ∈ annulus := by
    simp only [annulus, mem_setOf_eq, r2]
    norm_num
  have hv0_ne : ((0 : ℝ), (1 : ℝ)) ≠ 0 := by simp
  have hv0_null : metric (1, 0) (0, 1) (0, 1) = 0 := by
    simp [metric, radial, angular, r2]
  rcases hK_ray (1, 0) hp0 (0, 1) hv0_ne hv0_null with ⟨c, hc_ne, hc_mem⟩
  let I : Set ℝ := {t : ℝ | 0 < 1 - c * t}
  let θ : ℝ → ℝ := fun t => -Real.log (1 - c * t)
  let u : ℝ → ℝ := fun t => c / (1 - c * t)
  let q : ℝ → Plane := fun t => (Real.cos (θ t), Real.sin (θ t))
  let v : ℝ → Plane := fun t => (-u t * Real.sin (θ t), u t * Real.cos (θ t))
  have h0I : (0 : ℝ) ∈ I := by
    change 0 < 1 - c * 0
    norm_num
  have hI_conv : Convex ℝ I := by
    intro x hx y hy a b ha hb hab
    change 0 < 1 - c * (a * x + b * y)
    have h1 : 1 - c * (a * x + b * y) = a * (1 - c * x) + b * (1 - c * y) := by
      calc 1 - c * (a * x + b * y) = (a + b) - c * (a * x + b * y) := by rw [hab]
      _ = a * (1 - c * x) + b * (1 - c * y) := by ring
    rw [h1]
    have hx' : 0 < 1 - c * x := hx
    have hy' : 0 < 1 - c * y := hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      simpa using hy'
    · nlinarith
  have hnull : nullGeodesicOn I q v := by
    intro t ht
    have hden_pos : 0 < 1 - c * t := ht
    have hden_ne : 1 - c * t ≠ 0 := ne_of_gt hden_pos
    have hlin : HasDerivAt (fun s => 1 - c * s) (-c) t := by
      have h := ((hasDerivAt_id t).const_mul c).const_sub (1 : ℝ)
      rwa [mul_one] at h
    have hθ : HasDerivAt θ (u t) t := by
      have hlog := (hlin.log hden_ne).neg
      have hval : -(-c / (1 - c * t)) = u t := by dsimp [u]; ring
      rw [hval] at hlog
      exact hlog
    have hu : HasDerivAt u (u t ^ 2) t := by
      have hdiv := (hasDerivAt_const t c).div hlin hden_ne
      have hval : (0 * (1 - c * t) - c * -c) / (1 - c * t) ^ 2 = u t ^ 2 := by
        dsimp [u]
        field_simp [hden_ne]
        ring
      rw [hval] at hdiv
      exact hdiv
    have hcos : HasDerivAt (fun s => Real.cos (θ s)) (-u t * Real.sin (θ t)) t := by
      have h := (Real.hasDerivAt_cos (θ t)).comp t hθ
      have hval : -Real.sin (θ t) * u t = -u t * Real.sin (θ t) := by ring
      rw [hval] at h
      exact h
    have hsin : HasDerivAt (fun s => Real.sin (θ s)) (u t * Real.cos (θ t)) t := by
      have h := (Real.hasDerivAt_sin (θ t)).comp t hθ
      have hval : Real.cos (θ t) * u t = u t * Real.cos (θ t) := by ring
      rw [hval] at h
      exact h
    have hq : HasDerivAt q (v t) t := hcos.prodMk hsin
    have hv1 : HasDerivAt (fun s => -u s * Real.sin (θ s))
        (-(u t ^ 2) * Real.sin (θ t) - (u t ^ 2) * Real.cos (θ t)) t := by
      have h := (hu.neg).mul hsin
      have hval : -(u t ^ 2) * Real.sin (θ t) + (-u) t * (u t * Real.cos (θ t)) =
          -(u t ^ 2) * Real.sin (θ t) - (u t ^ 2) * Real.cos (θ t) := by
        simp only [Pi.neg_apply]
        ring
      rw [hval] at h
      exact h
    have hv2 : HasDerivAt (fun s => u s * Real.cos (θ s))
        ((u t ^ 2) * Real.cos (θ t) - (u t ^ 2) * Real.sin (θ t)) t := by
      have h := hu.mul hcos
      have hval : u t ^ 2 * Real.cos (θ t) + u t * (-u t * Real.sin (θ t)) =
          (u t ^ 2) * Real.cos (θ t) - (u t ^ 2) * Real.sin (θ t) := by ring
      rw [hval] at h
      exact h
    refine ⟨?_, ?_, hq, ⟨_, hv1.prodMk hv2, isAffineAcceleration_unitCircle (θ t) (u t)⟩⟩
    · simp only [annulus, mem_setOf_eq, r2, q]
      have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      rw [hsc]
      norm_num
    · simp only [metric, radial, angular, r2, q, v]
      have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      linear_combination 2 * u t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) *
        (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 - 1) * 0 +
        (u t ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) ^ 2) * (hsc - 1)
  have hq0 : (q 0, v 0) = ((1, 0), c • (0, 1)) := by
    simp [q, v, θ, u]
  have hmem0 : (q 0, v 0) ∈ K := by
    rw [hq0]
    exact hc_mem
  have hK_bdd : Bornology.IsBounded K := hK_compact.isBounded
  rcases hK_bdd.subset_closedBall 0 with ⟨R, hR⟩
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    linarith [le_max_right R 0]
  have hR_lt_M : R < M := by
    dsimp [M]
    linarith [le_max_left R 0]
  let t : ℝ := (1 - |c| / (2 * M)) / c
  have ht_den : 1 - c * t = |c| / (2 * M) := by
    dsimp [t]
    field_simp [hc_ne]
    ring
  have htI : t ∈ I := by
    change 0 < 1 - c * t
    rw [ht_den]
    exact div_pos (abs_pos.mpr hc_ne) (by linarith)
  have hmemt : (q t, v t) ∈ K := hK_inv I q v h0I hI_conv hnull hmem0 t htI
  have hnorm_le : ‖(q t, v t)‖ ≤ R := by
    have := hR hmemt
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hv_le : ‖v t‖ ≤ R := (le_max_right ‖q t‖ ‖v t‖).trans (by simpa [Prod.norm_def] using hnorm_le)
  have hu_abs : |u t| = 2 * M := by
    dsimp [u]
    rw [ht_den, abs_div, abs_of_pos (div_pos (abs_pos.mpr hc_ne) (by linarith))]
    have hc_pos : 0 < |c| := abs_pos.mpr hc_ne
    field_simp [ne_of_gt hc_pos]
  have hv1_le : |(v t).1| ≤ ‖v t‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_left ‖(v t).1‖ ‖(v t).2‖
  have hv2_le : |(v t).2| ≤ ‖v t‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using le_max_right ‖(v t).1‖ ‖(v t).2‖
  have hsum_sq : (v t).1 ^ 2 + (v t).2 ^ 2 = u t ^ 2 := by
    dsimp [v]
    have hsc : Real.sin (θ t) ^ 2 + Real.cos (θ t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ t)
    linear_combination u t ^ 2 * hsc
  have hsq1 : (v t).1 ^ 2 ≤ ‖v t‖ ^ 2 := by
    rw [← sq_abs (v t).1]
    exact sq_le_sq' (by linarith [abs_nonneg (v t).1, norm_nonneg (v t)]) hv1_le
  have hsq2 : (v t).2 ^ 2 ≤ ‖v t‖ ^ 2 := by
    rw [← sq_abs (v t).2]
    exact sq_le_sq' (by linarith [abs_nonneg (v t).2, norm_nonneg (v t)]) hv2_le
  have hu_sq : u t ^ 2 = 4 * M ^ 2 := by
    rw [← sq_abs (u t), hu_abs]
    ring
  nlinarith [norm_nonneg (v t)]

lemma isOpen_innerAnnulus : IsOpen innerAnnulus := by
  refine IsOpen.inter ?_ ?_
  · exact isOpen_lt continuous_const continuous_r2
  · exact isOpen_lt continuous_r2 continuous_const

lemma contractArea_apply (X : Plane → Plane) (p w : Plane) :
    contractArea X p ![w] = (X p).1 * w.2 - (X p).2 * w.1 := rfl

lemma div_eq_zero_of_extDeriv_eq_zero (X : Plane → Plane) (p : Plane)
    (hX : DifferentiableAt ℝ X p)
    (hext : extDeriv (contractArea X) p = 0) :
    (fderiv ℝ X p (1, 0)).1 + (fderiv ℝ X p (0, 1)).2 = 0 := by
  have hω : DifferentiableAt ℝ (contractArea X) p :=
    contractAreaLinear.differentiableAt.comp p hX
  have h0 : extDeriv (contractArea X) p ![(1, 0), (0, 1)] = 0 := by
    rw [hext]
    rfl
  rw [extDeriv_apply hω] at h0
  rw [Fin.sum_univ_two] at h0
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0
  have hf1 : (fun q => contractArea X q ((0 : Fin 2).removeNth ![(1, 0), (0, 1)])) =
      (fun q => (X q).1) := by
    ext q
    change (X q).1 * 1 - (X q).2 * 0 = (X q).1
    ring
  have hf2 : (fun q => contractArea X q ((1 : Fin 2).removeNth ![(1, 0), (0, 1)])) =
      (fun q => -(X q).2) := by
    ext q
    change (X q).1 * 0 - (X q).2 * 1 = -(X q).2
    ring
  rw [hf1, hf2] at h0
  have hd1 : HasFDerivAt (fun q => (X q).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ X p)) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hX.hasFDerivAt
  have hd2 : HasFDerivAt (fun q => -(X q).2)
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ X p))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hX.hasFDerivAt).neg
  rw [hd1.fderiv, hd2.fderiv] at h0
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, neg_neg] at h0
  exact h0

lemma no_volume_preserving_null_field :
    ¬ ∃ U : Plane → Plane, ∃ ρ : Plane → ℝ,
      DifferentiableOn ℝ U innerAnnulus ∧ DifferentiableOn ℝ ρ innerAnnulus ∧
      (∀ p ∈ innerAnnulus, 0 < ρ p) ∧ representsPositiveNullField U ∧
      (∀ p ∈ innerAnnulus, extDeriv (contractArea (fun q => ρ q • U q)) p = 0) := by
  rintro ⟨U, ρ, hU_diff, hρ_diff, hρ_pos, hU_null, hext⟩
  let X : Plane → Plane := fun p => ρ p • U p
  have hX_diff : ∀ p ∈ innerAnnulus, DifferentiableAt ℝ X p := by
    intro p hp
    exact (hρ_diff.differentiableAt (isOpen_innerAnnulus.mem_nhds hp)).smul
      (hU_diff.differentiableAt (isOpen_innerAnnulus.mem_nhds hp))
  have hX_ang : ∀ p ∈ innerAnnulus, 0 < angular p (X p) := by
    intro p hp
    have h1 : angular p (X p) = ρ p * angular p (U p) := by
      simp only [X, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h1]
    exact mul_pos (hρ_pos p hp) (hU_null p hp).2
  have hX_dot : ∀ p ∈ innerAnnulus,
      p.1 * (X p).1 + p.2 * (X p).2 = -((r2 p - 1) / 2) * angular p (X p) := by
    intro p hp
    have hmet : metric p (U p) (U p) = 0 := (hU_null p hp).1
    have hang_pos : 0 < angular p (U p) := (hU_null p hp).2
    have hradU : radial p (U p) = 0 := by
      have : 2 * angular p (U p) * radial p (U p) = 0 := by
        simpa [metric, two_mul, add_mul, mul_comm] using hmet
      rcases mul_eq_zero.mp this with h0 | h0
      · exfalso; linarith
      · exact h0
    have hradX : radial p (X p) = 0 := by
      have : radial p (X p) = ρ p * radial p (U p) := by
        simp only [X, radial, angular, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [this, hradU, mul_zero]
    unfold radial at hradX
    linarith
  let Φ : ℝ × ℝ → Plane := fun z => (z.1 * Real.cos z.2, z.1 * Real.sin z.2)
  let f : ℝ × ℝ → ℝ := fun z => (Φ z).1 * (X (Φ z)).1 + (Φ z).2 * (X (Φ z)).2
  let g : ℝ × ℝ → ℝ := fun z => -Real.sin z.2 * (X (Φ z)).1 + Real.cos z.2 * (X (Φ z)).2
  let a : ℝ × ℝ := ((3 : ℝ) / 4, 0)
  let b : ℝ × ℝ := ((3 : ℝ) / 2, 2 * Real.pi)
  have hle : a ≤ b := by
    constructor
    · norm_num
    · linarith [Real.pi_pos]
  have hΦ_mem : ∀ z ∈ Icc a b, Φ z ∈ innerAnnulus := by
    intro z hz
    have hr1 : (3 : ℝ) / 4 ≤ z.1 := hz.1.1
    have hr2 : z.1 ≤ (3 : ℝ) / 2 := hz.2.1
    have hr_sq : r2 (Φ z) = z.1 ^ 2 := by
      simp only [r2, Φ]
      have hsc : Real.cos z.2 ^ 2 + Real.sin z.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq z.2
      linear_combination z.1 ^ 2 * hsc
    simp only [innerAnnulus, mem_setOf_eq, hr_sq]
    constructor <;> nlinarith
  have hΦ_diff : ∀ z : ℝ × ℝ, DifferentiableAt ℝ Φ z := by
    intro z
    have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 * Real.cos z.2) z := by fun_prop
    have h2 : DifferentiableAt ℝ (fun z : ℝ × ℝ => z.1 * Real.sin z.2) z := by fun_prop
    exact h1.prodMk h2
  have hf_diff : ∀ z ∈ Icc a b, DifferentiableAt ℝ f z := by
    intro z hz
    have hXΦ : DifferentiableAt ℝ (fun w => X (Φ w)) z :=
      (hX_diff (Φ z) (hΦ_mem z hz)).comp z (hΦ_diff z)
    have h1 : DifferentiableAt ℝ (fun w => (Φ w).1) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp z (hΦ_diff z)
    have h2 : DifferentiableAt ℝ (fun w => (Φ w).2) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp z (hΦ_diff z)
    have h3 : DifferentiableAt ℝ (fun w => (X (Φ w)).1) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp z hXΦ
    have h4 : DifferentiableAt ℝ (fun w => (X (Φ w)).2) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp z hXΦ
    exact (h1.mul h3).add (h2.mul h4)
  have hg_diff : ∀ z ∈ Icc a b, DifferentiableAt ℝ g z := by
    intro z hz
    have hXΦ : DifferentiableAt ℝ (fun w => X (Φ w)) z :=
      (hX_diff (Φ z) (hΦ_mem z hz)).comp z (hΦ_diff z)
    have h1 : DifferentiableAt ℝ (fun w : ℝ × ℝ => -Real.sin w.2) z := by fun_prop
    have h2 : DifferentiableAt ℝ (fun w : ℝ × ℝ => Real.cos w.2) z := by fun_prop
    have h3 : DifferentiableAt ℝ (fun w => (X (Φ w)).1) z :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt.comp z hXΦ
    have h4 : DifferentiableAt ℝ (fun w => (X (Φ w)).2) z :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt.comp z hXΦ
    exact (h1.mul h3).add (h2.mul h4)
  have hdiv_zero : ∀ z ∈ Icc a b, fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1) = 0 := by
    intro z hz
    rcases z with ⟨r, θ⟩
    have hp : Φ (r, θ) ∈ innerAnnulus := hΦ_mem (r, θ) hz
    have hXp : DifferentiableAt ℝ X (Φ (r, θ)) := hX_diff (Φ (r, θ)) hp
    set L := fderiv ℝ X (Φ (r, θ))
    have hL_div : (L (1, 0)).1 + (L (0, 1)).2 = 0 :=
      div_eq_zero_of_extDeriv_eq_zero X (Φ (r, θ)) hXp (hext (Φ (r, θ)) hp)
    have hΦr : HasDerivAt (fun s => Φ (s, θ)) (Real.cos θ, Real.sin θ) r := by
      have h1 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
      have h2 : HasDerivAt (fun s => s * Real.sin θ) (Real.sin θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
      exact h1.prodMk h2
    have hXr : HasDerivAt (fun s => X (Φ (s, θ))) (L (Real.cos θ, Real.sin θ)) r :=
      hXp.hasFDerivAt.comp_hasDerivAt r hΦr
    have hfr1 : HasDerivAt (fun s => (Φ (s, θ)).1 * (X (Φ (s, θ))).1)
        (Real.cos θ * (X (Φ (r, θ))).1 + (r * Real.cos θ) * (L (Real.cos θ, Real.sin θ)).1) r := by
      have h1 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
      have h2 : HasDerivAt (fun s => (X (Φ (s, θ))).1) (L (Real.cos θ, Real.sin θ)).1 r :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hXr
      exact h1.mul h2
    have hfr2 : HasDerivAt (fun s => (Φ (s, θ)).2 * (X (Φ (s, θ))).2)
        (Real.sin θ * (X (Φ (r, θ))).2 + (r * Real.sin θ) * (L (Real.cos θ, Real.sin θ)).2) r := by
      have h1 : HasDerivAt (fun s => s * Real.sin θ) (Real.sin θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
      have h2 : HasDerivAt (fun s => (X (Φ (s, θ))).2) (L (Real.cos θ, Real.sin θ)).2 r :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r hXr
      exact h1.mul h2
    have hfr : HasDerivAt (fun s => f (s, θ))
        (Real.cos θ * (X (Φ (r, θ))).1 + (r * Real.cos θ) * (L (Real.cos θ, Real.sin θ)).1 +
         (Real.sin θ * (X (Φ (r, θ))).2 + (r * Real.sin θ) * (L (Real.cos θ, Real.sin θ)).2)) r :=
      hfr1.add hfr2
    have hfr_eq : fderiv ℝ f (r, θ) (1, 0) =
        Real.cos θ * (X (Φ (r, θ))).1 + (r * Real.cos θ) * (L (Real.cos θ, Real.sin θ)).1 +
        (Real.sin θ * (X (Φ (r, θ))).2 + (r * Real.sin θ) * (L (Real.cos θ, Real.sin θ)).2) := by
      have hline : HasDerivAt (fun s : ℝ => (s, θ)) (1, 0) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
      have hcomp := (hf_diff (r, θ) hz).hasFDerivAt.comp_hasDerivAt r hline
      exact hcomp.unique hfr
    have hΦθ : HasDerivAt (fun t => Φ (r, t)) (-r * Real.sin θ, r * Real.cos θ) θ := by
      have h1 : HasDerivAt (fun t => r * Real.cos t) (-r * Real.sin θ) θ := by
        have h := (Real.hasDerivAt_cos θ).const_mul r
        have hval : r * -Real.sin θ = -r * Real.sin θ := by ring
        rw [hval] at h
        exact h
      have h2 : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos θ) θ := by
        exact (Real.hasDerivAt_sin θ).const_mul r
      exact h1.prodMk h2
    have hXθ : HasDerivAt (fun t => X (Φ (r, t))) (L (-r * Real.sin θ, r * Real.cos θ)) θ :=
      hXp.hasFDerivAt.comp_hasDerivAt θ hΦθ
    have hgθ1 : HasDerivAt (fun t => -Real.sin t * (X (Φ (r, t))).1)
        (-Real.cos θ * (X (Φ (r, θ))).1 + (-Real.sin θ) * (L (-r * Real.sin θ, r * Real.cos θ)).1) θ := by
      have h1 : HasDerivAt (fun t => -Real.sin t) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
      have h2 : HasDerivAt (fun t => (X (Φ (r, t))).1) (L (-r * Real.sin θ, r * Real.cos θ)).1 θ :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hXθ
      exact h1.mul h2
    have hgθ2 : HasDerivAt (fun t => Real.cos t * (X (Φ (r, t))).2)
        (-Real.sin θ * (X (Φ (r, θ))).2 + Real.cos θ * (L (-r * Real.sin θ, r * Real.cos θ)).2) θ := by
      have h1 : HasDerivAt (fun t => Real.cos t) (-Real.sin θ) θ := Real.hasDerivAt_cos θ
      have h2 : HasDerivAt (fun t => (X (Φ (r, t))).2) (L (-r * Real.sin θ, r * Real.cos θ)).2 θ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hXθ
      exact h1.mul h2
    have hgθ : HasDerivAt (fun t => g (r, t))
        (-Real.cos θ * (X (Φ (r, θ))).1 + (-Real.sin θ) * (L (-r * Real.sin θ, r * Real.cos θ)).1 +
         (-Real.sin θ * (X (Φ (r, θ))).2 + Real.cos θ * (L (-r * Real.sin θ, r * Real.cos θ)).2)) θ :=
      hgθ1.add hgθ2
    have hgθ_eq : fderiv ℝ g (r, θ) (0, 1) =
        -Real.cos θ * (X (Φ (r, θ))).1 + (-Real.sin θ) * (L (-r * Real.sin θ, r * Real.cos θ)).1 +
        (-Real.sin θ * (X (Φ (r, θ))).2 + Real.cos θ * (L (-r * Real.sin θ, r * Real.cos θ)).2) := by
      have hline : HasDerivAt (fun t : ℝ => (r, t)) (0, 1) θ :=
        (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
      have hcomp := (hg_diff (r, θ) hz).hasFDerivAt.comp_hasDerivAt θ hline
      exact hcomp.unique hgθ
    have hL1 : L (Real.cos θ, Real.sin θ) =
        Real.cos θ • L (1, 0) + Real.sin θ • L (0, 1) := by
      have hvec : (Real.cos θ, Real.sin θ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul]
    have hL2 : L (-r * Real.sin θ, r * Real.cos θ) =
        (-r * Real.sin θ) • L (1, 0) + (r * Real.cos θ) • L (0, 1) := by
      have hvec : (-r * Real.sin θ, r * Real.cos θ) =
          (-r * Real.sin θ) • ((1 : ℝ), (0 : ℝ)) + (r * Real.cos θ) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul]
    rw [hfr_eq, hgθ_eq, hL1, hL2]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination r * (L (1, 0)).1 * hsc + r * (L (0, 1)).2 * hsc + r * hL_div
  have hdiv_thm := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    a b hle
    (fun z hz => (hf_diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hg_diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hf_diff z ⟨⟨le_of_lt hz.1.1, le_of_lt hz.2.1⟩, ⟨le_of_lt hz.1.2, le_of_lt hz.2.2⟩⟩).hasFDerivAt)
    (fun z hz => (hg_diff z ⟨⟨le_of_lt hz.1.1, le_of_lt hz.2.1⟩, ⟨le_of_lt hz.1.2, le_of_lt hz.2.2⟩⟩).hasFDerivAt)
    ((integrableOn_zero (μ := volume) (s := Icc a b)).congr_fun
      (fun z hz => (hdiv_zero z hz).symm) measurableSet_Icc)
  have hlhs : (∫ z in Icc a b, fderiv ℝ f z (1, 0) + fderiv ℝ g z (0, 1)) = 0 := by
    rw [setIntegral_eq_zero_of_forall_eq_zero hdiv_zero]
  rw [hlhs] at hdiv_thm
  have hg_per : ∀ r : ℝ, g (r, 2 * Real.pi) = g (r, 0) := by
    intro r
    simp [g, Φ, Real.sin_two_pi, Real.cos_two_pi]
  have hflux_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), f ((3 : ℝ) / 2, θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((3 : ℝ) / 4, θ) := by
    simp only [a, b] at hdiv_thm
    have hgc : (∫ r in ((3 : ℝ) / 4)..((3 : ℝ) / 2), g (r, 2 * Real.pi)) =
        ∫ r in ((3 : ℝ) / 4)..((3 : ℝ) / 2), g (r, 0) :=
      intervalIntegral.integral_congr (fun r _ => hg_per r)
    linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hf_inner_cont : ContinuousOn (fun θ => f ((3 : ℝ) / 4, θ)) (Icc 0 (2 * Real.pi)) := by
    intro θ hθ
    have hmem : ((3 : ℝ) / 4, θ) ∈ Icc a b := ⟨⟨le_rfl, hθ.1⟩, ⟨by norm_num, hθ.2⟩⟩
    have hcont : ContinuousAt (fun t => f ((3 : ℝ) / 4, t)) θ :=
      (hf_diff ((3 : ℝ) / 4, θ) hmem).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
    exact hcont.continuousWithinAt
  have hf_outer_cont : ContinuousOn (fun θ => -f ((3 : ℝ) / 2, θ)) (Icc 0 (2 * Real.pi)) := by
    intro θ hθ
    have hmem : ((3 : ℝ) / 2, θ) ∈ Icc a b := ⟨⟨by norm_num, hθ.1⟩, ⟨le_rfl, hθ.2⟩⟩
    have hcont : ContinuousAt (fun t => -f ((3 : ℝ) / 2, t)) θ :=
      ((hf_diff ((3 : ℝ) / 2, θ) hmem).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).neg
    exact hcont.continuousWithinAt
  have hf_inner_pos : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < f ((3 : ℝ) / 4, θ) := by
    intro θ hθ
    have hmem : Φ ((3 : ℝ) / 4, θ) ∈ innerAnnulus :=
      hΦ_mem ((3 : ℝ) / 4, θ) ⟨⟨le_rfl, hθ.1⟩, ⟨by norm_num, hθ.2⟩⟩
    have hdot := hX_dot (Φ ((3 : ℝ) / 4, θ)) hmem
    have hang := hX_ang (Φ ((3 : ℝ) / 4, θ)) hmem
    have hr2 : r2 (Φ ((3 : ℝ) / 4, θ)) = 9 / 16 := by
      simp only [r2, Φ]
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination (9 / 16 : ℝ) * hsc
    change 0 < (Φ ((3 : ℝ) / 4, θ)).1 * (X (Φ ((3 : ℝ) / 4, θ))).1 +
      (Φ ((3 : ℝ) / 4, θ)).2 * (X (Φ ((3 : ℝ) / 4, θ))).2
    rw [hdot, hr2]
    nlinarith
  have hf_outer_neg : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), 0 < -f ((3 : ℝ) / 2, θ) := by
    intro θ hθ
    have hmem : Φ ((3 : ℝ) / 2, θ) ∈ innerAnnulus :=
      hΦ_mem ((3 : ℝ) / 2, θ) ⟨⟨by norm_num, hθ.1⟩, ⟨le_rfl, hθ.2⟩⟩
    have hdot := hX_dot (Φ ((3 : ℝ) / 2, θ)) hmem
    have hang := hX_ang (Φ ((3 : ℝ) / 2, θ)) hmem
    have hr2 : r2 (Φ ((3 : ℝ) / 2, θ)) = 9 / 4 := by
      simp only [r2, Φ]
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      linear_combination (9 / 4 : ℝ) * hsc
    change 0 < -((Φ ((3 : ℝ) / 2, θ)).1 * (X (Φ ((3 : ℝ) / 2, θ))).1 +
      (Φ ((3 : ℝ) / 2, θ)).2 * (X (Φ ((3 : ℝ) / 2, θ))).2)
    rw [hdot, hr2]
    nlinarith
  have hint_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), f ((3 : ℝ) / 4, θ) :=
    intervalIntegral.integral_pos h2pi_pos hf_inner_cont
      (fun θ hθ => le_of_lt (hf_inner_pos θ (Ioc_subset_Icc_self hθ)))
      ⟨0, ⟨le_rfl, le_of_lt h2pi_pos⟩, hf_inner_pos 0 ⟨le_rfl, le_of_lt h2pi_pos⟩⟩
  have hint_neg : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), -f ((3 : ℝ) / 2, θ) :=
    intervalIntegral.integral_pos h2pi_pos hf_outer_cont
      (fun θ hθ => le_of_lt (hf_outer_neg θ (Ioc_subset_Icc_self hθ)))
      ⟨0, ⟨le_rfl, le_of_lt h2pi_pos⟩, hf_outer_neg 0 ⟨le_rfl, le_of_lt h2pi_pos⟩⟩
  rw [intervalIntegral.integral_neg] at hint_neg
  linarith

end OMA.P_mo_210741

theorem OMA.solution : type_of% @OMA.S_mo_210741.main :=
  ⟨OMA.P_mo_210741.isCompact_annulus,
   OMA.P_mo_210741.charts_prop,
   OMA.P_mo_210741.contDiff_chartMetric,
   OMA.P_mo_210741.det_chartMetric_neg,
   OMA.P_mo_210741.no_compact_affineInvariant,
   OMA.P_mo_210741.no_volume_preserving_null_field⟩
