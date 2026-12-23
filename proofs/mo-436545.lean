import OMAStatements.S_mo_436545
import Mathlib

-- Problem: Interior Sobolev regularity of parabolic solutions
-- Upstream: formal-conjectures statements/mo-436545.lean:0 (declaration OMA.S_mo_436545.main)
-- Credit: @meishijin10086 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_436545

open Filter MeasureTheory Set BigOperators
open scoped ContDiff ENNReal InnerProductSpace Topology

abbrev Space (n : ℕ) := OMA.S_mo_436545.Space n
abbrev SpaceTime (n : ℕ) := OMA.S_mo_436545.SpaceTime n

-- Section 1: Smooth cutoffs on compact subsets of open sets in finite-dimensional inner product spaces

lemma exists_smooth_cutoff_on_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∀ z, η z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ K, η z = 1) := by
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    refine ⟨ε / 2, by positivity, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  choose r hr_pos hr_sub using fun x : K => hloc x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by have := hr_pos ⟨x, hx⟩; positivity)⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let bump : K → ContDiffBump (0 : E) → E → ℝ := fun _ _ => fun _ => 0
  let b : K → E → ℝ := fun x =>
    ({ rIn := r x / 2
       rOut := r x
       rIn_pos := by have := hr_pos x; positivity
       rIn_lt_rOut := by have := hr_pos x; linarith } : ContDiffBump x.1)
  have hb_cd : ∀ x : K, ContDiff ℝ ∞ (b x) := fun x => ContDiffBump.contDiff _
  have hb_supp : ∀ x : K, tsupport (b x) ⊆ Metric.closedBall x.1 (r x) := fun x => by
    dsimp only [b]
    rw [ContDiffBump.tsupport_eq]
  have hb_01 : ∀ (x : K) (z : E), b x z ∈ Icc (0 : ℝ) 1 := fun x z =>
    ⟨ContDiffBump.nonneg _, ContDiffBump.le_one _⟩
  have hb_one : ∀ (x : K) (z : E), z ∈ Metric.ball x.1 (r x / 2) → b x z = 1 := fun x z hz =>
    ContDiffBump.one_of_mem_closedBall _ (Metric.ball_subset_closedBall hz)
  let η : E → ℝ := fun z => 1 - ∏ x ∈ F, (1 - b x z)
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiff ℝ ∞ η
    have hprod_cd : ∀ s : Finset K, ContDiff ℝ ∞ (fun z : E => ∏ x ∈ s, (1 - b x z)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E => (1 : ℝ)))
      | insert a t ha ih =>
        have heq : (fun z : E => ∏ x ∈ insert a t, (1 - b x z)) =
            fun z => (1 - b a z) * ∏ x ∈ t, (1 - b x z) := by
          funext z; exact Finset.prod_insert ha
        rw [heq]
        exact (contDiff_const.sub (hb_cd a)).mul ih
    exact contDiff_const.sub (hprod_cd F)
  · -- HasCompactSupport η
    have hcomp : IsCompact (⋃ x ∈ F, Metric.closedBall x.1 (r x)) :=
      F.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (r x)
    refine HasCompactSupport.of_support_subset_isCompact hcomp ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    apply hz
    dsimp only [η]
    have hprod : (∏ x ∈ F, (1 - b x z)) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hzx : z ∉ Metric.closedBall x.1 (r x) := fun hmem =>
        hnot (mem_biUnion hx hmem)
      have h0 : b x z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzx (hb_supp x h))
      rw [h0, sub_zero]
    rw [hprod, sub_self]
  · -- tsupport η ⊆ U
    have hcomp : IsClosed (⋃ x ∈ F, Metric.closedBall x.1 (r x)) :=
      (F.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (r x)).isClosed
    have hsub_supp : Function.support η ⊆ ⋃ x ∈ F, Metric.closedBall x.1 (r x) := by
      intro z hz
      rw [Function.mem_support] at hz
      by_contra hnot
      apply hz
      dsimp only [η]
      have hprod : (∏ x ∈ F, (1 - b x z)) = 1 := by
        refine Finset.prod_eq_one fun x hx => ?_
        have hzx : z ∉ Metric.closedBall x.1 (r x) := fun hmem =>
          hnot (mem_biUnion hx hmem)
        have h0 : b x z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzx (hb_supp x h))
        rw [h0, sub_zero]
      rw [hprod, sub_self]
    have hts : tsupport η ⊆ ⋃ x ∈ F, Metric.closedBall x.1 (r x) :=
      closure_minimal hsub_supp hcomp
    exact hts.trans (iUnion₂_subset fun x _ => hr_sub x)
  · -- η z ∈ Icc 0 1
    intro z
    have hnn : 0 ≤ ∏ x ∈ F, (1 - b x z) :=
      Finset.prod_nonneg fun x _ => by linarith [(hb_01 x z).2]
    have hle1 : (∏ x ∈ F, (1 - b x z)) ≤ 1 :=
      Finset.prod_le_one (fun x _ => by linarith [(hb_01 x z).2])
        (fun x _ => by linarith [(hb_01 x z).1])
    dsimp only [η]
    exact ⟨by linarith, by linarith⟩
  · -- η z = 1 on K
    intro z hz
    have hmem := hF hz
    rw [mem_iUnion₂] at hmem
    rcases hmem with ⟨x, hxF, hzx⟩
    dsimp only [η]
    have hprod : (∏ y ∈ F, (1 - b y z)) = 0 :=
      Finset.prod_eq_zero hxF (by rw [hb_one x z hzx, sub_self])
    rw [hprod, sub_zero]

-- Section 2: Directional derivatives and integration by parts on SpaceTime n

noncomputable def dTime {n : ℕ} (F : SpaceTime n → ℝ) (z : SpaceTime n) : ℝ :=
  deriv (fun s : ℝ => F (z.1 + s, z.2)) 0

noncomputable def dSpace {n : ℕ} (i : Fin n) (F : SpaceTime n → ℝ) (z : SpaceTime n) : ℝ :=
  deriv (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i 1)) 0

lemma fderiv_timeDirection_eq_dTime {n : ℕ} {F : SpaceTime n → ℝ} {z : SpaceTime n}
    (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ F z (OMA.S_mo_436545.timeDirection n) = dTime F z := by
  have hline : HasDerivAt (fun s : ℝ => (z.1 + s, z.2)) (OMA.S_mo_436545.timeDirection n) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z.1 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add z.1
    have h2 : HasDerivAt (fun _ : ℝ => z.2) (0 : Space n) 0 := hasDerivAt_const 0 z.2
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun s : ℝ => F (z.1 + s, z.2))
      (fderiv ℝ F z (OMA.S_mo_436545.timeDirection n)) 0 := by
    have hz : (z.1 + (0 : ℝ), z.2) = z := by ext <;> simp
    have hfd : HasFDerivAt F (fderiv ℝ F z) (z.1 + (0 : ℝ), z.2) := by
      rw [hz]; exact hF.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

lemma fderiv_spatialDirection_eq_dSpace {n : ℕ} (i : Fin n) {F : SpaceTime n → ℝ} {z : SpaceTime n}
    (hF : DifferentiableAt ℝ F z) :
    fderiv ℝ F z (OMA.S_mo_436545.spatialDirection i) = dSpace i F z := by
  have hline : HasDerivAt (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ)))
      (OMA.S_mo_436545.spatialDirection i) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => z.1) (0 : ℝ) 0 := hasDerivAt_const 0 z.1
    have h2 : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z.2
    exact h1.prodMk h2
  have hcomp : HasDerivAt (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ F z (OMA.S_mo_436545.spatialDirection i)) 0 := by
    have hz : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = z := by ext <;> simp
    have hfd : HasFDerivAt F (fderiv ℝ F z) (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [hz]; exact hF.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  exact hcomp.deriv.symm

lemma integral_dTime_eq_zero {n : ℕ} {F F' : SpaceTime n → ℝ}
    (hsupp : HasCompactSupport F) (hF'_cont : Continuous F')
    (hsupp' : HasCompactSupport F')
    (hderiv : ∀ z : SpaceTime n, HasDerivAt (fun s : ℝ => F (s, z.2)) (F' z) z.1) :
    (∫ z : SpaceTime n, F' z) = 0 := by
  have hint : Integrable F' volume := hF'_cont.integrable_of_hasCompactSupport hsupp'
  change (∫ z : ℝ × Space n, F' z ∂(volume.prod volume)) = 0
  rw [MeasureTheory.integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : SpaceTime n)
  have h1d_int : Integrable (fun t : ℝ => F' (t, x)) volume := by
    have hsupp_x : HasCompactSupport (fun t : ℝ => F' (t, x)) := by
      obtain ⟨R', hR'⟩ := hsupp'.isBounded.subset_ball (0 : SpaceTime n)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R') ?_
      intro t ht
      rw [Function.mem_support] at ht
      have hmem : (t, x) ∈ Metric.ball (0 : SpaceTime n) R' := hR' (subset_tsupport F' ht)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_max_left ‖t‖ ‖x‖).trans hmem.le
    exact (hF'_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport hsupp_x
  have htop : Tendsto (fun t : ℝ => F (t, x)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    symm
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hb := hR hmem
    rw [Metric.mem_ball, dist_zero_right] at hb
    have h1 : ‖t‖ < R := lt_of_le_of_lt (le_max_left ‖t‖ ‖x‖) hb
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt (le_max_right R 0) ht)] at h1
    linarith [le_max_left R 0]
  have hbot : Tendsto (fun t : ℝ => F (t, x)) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (-(max R 0))] with t ht
    symm
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hb := hR hmem
    rw [Metric.mem_ball, dist_zero_right] at hb
    have h1 : ‖t‖ < R := lt_of_le_of_lt (le_max_left ‖t‖ ‖x‖) hb
    rw [Real.norm_eq_abs, abs_of_neg (by linarith [le_max_right R 0])] at h1
    linarith [le_max_left R 0]
  have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto (fun t => hderiv (t, x)) h1d_int hbot htop
  dsimp only [Pi.zero_apply]
  linarith

lemma integral_dSpace_eq_zero {n : ℕ} (i : Fin n) {F F' : SpaceTime n → ℝ}
    (hsupp : HasCompactSupport F) (hF'_cont : Continuous F')
    (hsupp' : HasCompactSupport F')
    (hderiv : ∀ z : SpaceTime n,
      HasDerivAt (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i 1)) (F' z) 0) :
    (∫ z : SpaceTime n, F' z) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hint : Integrable F' volume := hF'_cont.integrable_of_hasCompactSupport hsupp'
    change (∫ z : ℝ × Space (m + 1), F' z ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod _ hint]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    let eLp := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
    have heLp : MeasurePreserving eLp volume volume :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
    let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have heSplit : MeasurePreserving eSplit volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    let Φ : Space (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := eLp.trans eSplit
    have hΦ : MeasurePreserving Φ volume volume := heSplit.comp heLp
    have hcomp : (∫ x : Space (m + 1), F' (t, x)) =
        ∫ p : ℝ × (Fin m → ℝ), F' (t, Φ.symm p) := by
      exact (hΦ.symm.integral_comp' (fun x => F' (t, x))).symm
    dsimp only [Pi.zero_apply]
    rw [hcomp]
    have hΦ_cont : Continuous (fun p : ℝ × (Fin m → ℝ) => Φ.symm p) := by
      have h1 : Continuous (fun p : ℝ × (Fin m → ℝ) => Fin.insertNth (α := fun _ => ℝ) i p.1 p.2) := by
        refine continuous_pi fun j => ?_
        by_cases hj : j = i
        · subst hj; simpa using continuous_fst
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          have hc : Continuous (fun p : ℝ × (Fin m → ℝ) => p.2 k) :=
            (continuous_apply k).comp continuous_snd
          simpa using hc
      exact (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp h1
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : SpaceTime (m + 1))
    obtain ⟨R', hR'⟩ := hsupp'.isBounded.subset_ball (0 : SpaceTime (m + 1))
    have hint_p : Integrable (fun p : ℝ × (Fin m → ℝ) => F' (t, Φ.symm p)) volume := by
      have hsupp_t : HasCompactSupport (fun x : Space (m + 1) => F' (t, x)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space (m + 1)) R') ?_
        intro x hx
        rw [Function.mem_support] at hx
        have hmem := hR' (subset_tsupport F' hx)
        rw [Metric.mem_ball, dist_zero_right] at hmem
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_right ‖t‖ ‖x‖).trans hmem.le
      have hint_x : Integrable (fun x : Space (m + 1) => F' (t, x)) volume :=
        (hF'_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hsupp_t
      exact (hΦ.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hint_x
    change (∫ p : ℝ × (Fin m → ℝ), F' (t, Φ.symm p) ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have h1d_deriv : ∀ r : ℝ,
        HasDerivAt (fun s : ℝ => F (t, Φ.symm (s, y))) (F' (t, Φ.symm (r, y))) r := by
      intro r
      have hshift : ∀ s : ℝ, Φ.symm (r + s, y) = Φ.symm (r, y) + s • EuclideanSpace.single i (1 : ℝ) := by
        intro s
        ext j
        change Fin.insertNth (α := fun _ => ℝ) i (r + s) y j =
          Fin.insertNth (α := fun _ => ℝ) i r y j + s * Pi.single (M := fun _ => ℝ) i (1 : ℝ) j
        by_cases hj : j = i
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [Fin.succAbove_ne]
      have hd0 : HasDerivAt (fun s : ℝ => F (t, Φ.symm (r, y) + s • EuclideanSpace.single i 1))
          (F' (t, Φ.symm (r, y))) (r - r) := by
        rw [sub_self]; exact hderiv (t, Φ.symm (r, y))
      have hsub : HasDerivAt (fun u : ℝ => u - r) 1 r := by simpa using (hasDerivAt_id r).sub_const r
      have hcomp_add : HasDerivAt (fun u : ℝ => F (t, Φ.symm (r, y) + (u - r) • EuclideanSpace.single i 1))
          (F' (t, Φ.symm (r, y))) r := by
        have hcomp := HasDerivAt.comp
          (h₂ := fun s : ℝ => F (t, Φ.symm (r, y) + s • EuclideanSpace.single i 1))
          (h := fun u : ℝ => u - r) r hd0 hsub
        rw [mul_one] at hcomp
        exact hcomp
      refine hcomp_add.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
      have hu := hshift (u - r)
      rw [add_sub_cancel] at hu
      dsimp only
      rw [hu]
    have h1d_int : Integrable (fun r : ℝ => F' (t, Φ.symm (r, y))) volume := by
      have hsupp_r : HasCompactSupport (fun r : ℝ => F' (t, Φ.symm (r, y))) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R') ?_
        intro r hr
        rw [Function.mem_support] at hr
        have hmem := hR' (subset_tsupport F' hr)
        rw [Metric.mem_ball, dist_zero_right] at hmem
        rw [Metric.mem_closedBall, dist_zero_right]
        have hcoord : ‖r‖ ≤ ‖Φ.symm (r, y)‖ := by
          have := PiLp.norm_apply_le (Φ.symm (r, y)) i
          have hi_val : (Φ.symm (r, y)) i = r := by
            change Fin.insertNth (α := fun _ => ℝ) i r y i = r; simp
          rwa [hi_val] at this
        exact (hcoord.trans (le_max_right ‖t‖ ‖Φ.symm (r, y)‖)).trans hmem.le
      exact (hF'_cont.comp (continuous_const.prodMk (hΦ_cont.comp (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
        hsupp_r
    have htop : Tendsto (fun r : ℝ => F (t, Φ.symm (r, y))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with r hr
      symm
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hb := hR hmem
      rw [Metric.mem_ball, dist_zero_right] at hb
      have hcoord : ‖r‖ ≤ ‖Φ.symm (r, y)‖ := by
        have := PiLp.norm_apply_le (Φ.symm (r, y)) i
        have hi_val : (Φ.symm (r, y)) i = r := by
          change Fin.insertNth (α := fun _ => ℝ) i r y i = r; simp
        rwa [hi_val] at this
      have h1 : ‖r‖ < R := lt_of_le_of_lt (hcoord.trans (le_max_right ‖t‖ _)) hb
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_le_of_lt (le_max_right R 0) hr)] at h1
      linarith [le_max_left R 0]
    have hbot : Tendsto (fun r : ℝ => F (t, Φ.symm (r, y))) atBot (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (-(max R 0))] with r hr
      symm
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hb := hR hmem
      rw [Metric.mem_ball, dist_zero_right] at hb
      have hcoord : ‖r‖ ≤ ‖Φ.symm (r, y)‖ := by
        have := PiLp.norm_apply_le (Φ.symm (r, y)) i
        have hi_val : (Φ.symm (r, y)) i = r := by
          change Fin.insertNth (α := fun _ => ℝ) i r y i = r; simp
        rwa [hi_val] at this
      have h1 : ‖r‖ < R := lt_of_le_of_lt (hcoord.trans (le_max_right ‖t‖ _)) hb
      rw [Real.norm_eq_abs, abs_of_neg (by linarith [le_max_right R 0])] at h1
      linarith [le_max_left R 0]
    have hval := MeasureTheory.integral_of_hasDerivAt_of_tendsto h1d_deriv h1d_int hbot htop
    dsimp only [Pi.zero_apply]
    linarith

-- Product rule IBP helpers on an open set U containing tsupport G
lemma integral_mul_dTime_eq_neg {n : ℕ} {U : Set (SpaceTime n)} (hU : IsOpen U)
    {F F' G G' : SpaceTime n → ℝ}
    (hF_cont : ContinuousOn F U) (hF'_cont : ContinuousOn F' U)
    (hF_deriv : ∀ z ∈ U, HasDerivAt (fun s : ℝ => F (s, z.2)) (F' z) z.1)
    (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG_supp : HasCompactSupport G) (hG_sub : tsupport G ⊆ U)
    (hG_deriv : ∀ z : SpaceTime n, HasDerivAt (fun s : ℝ => G (s, z.2)) (G' z) z.1) :
    (∫ z : SpaceTime n, F' z * G z) = -(∫ z : SpaceTime n, F z * G' z) := by
  have hG'_sub : tsupport G' ⊆ tsupport G := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport G)
    by_contra hnot
    have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
    have hev : (fun s : ℝ => G (s, z.2)) =ᶠ[nhds z.1] (fun _ => (0 : ℝ)) := by
      have hcont : Continuous (fun s : ℝ => (s, z.2)) := continuous_id.prodMk continuous_const
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have h0 : G' z = 0 := ((hG_deriv z).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const z.1 (0 : ℝ))
    exact hz h0
  have hprod_cont : Continuous (fun z : SpaceTime n => F' z * G z + F z * G' z) := by
    have hFG : Continuous (fun z : SpaceTime n => F' z * G z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hF'_cont.continuousAt (hU.mem_nhds hz)).mul hG_cont.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    have hFG' : Continuous (fun z : SpaceTime n => F z * G' z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hF_cont.continuousAt (hU.mem_nhds hz)).mul hG'_cont.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
        have hw' : w ∉ tsupport G' := fun h => hw (hG'_sub h)
        simp [image_eq_zero_of_notMem_tsupport hw']
    exact hFG.add hFG'
  have hsupp_prod : HasCompactSupport (fun z : SpaceTime n => F z * G z) := hG_supp.mul_left
  have hsupp_der : HasCompactSupport (fun z : SpaceTime n => F' z * G z + F z * G' z) := by
    refine HasCompactSupport.of_support_subset_isCompact hG_supp.isCompact fun z hz => ?_
    by_contra hnot
    apply hz
    have h1 : G z = 0 := image_eq_zero_of_notMem_tsupport hnot
    have h2 : G' z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))
    simp [h1, h2]
  have hder : ∀ z : SpaceTime n,
      HasDerivAt (fun s : ℝ => F (s, z.2) * G (s, z.2)) (F' z * G z + F z * G' z) z.1 := by
    intro z
    by_cases hz : z ∈ U
    · exact (hF_deriv z hz).mul (hG_deriv z)
    · have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
      have hnot : z ∉ tsupport G := fun h => hz (hG_sub h)
      have hev : (fun s : ℝ => F (s, z.2) * G (s, z.2)) =ᶠ[nhds z.1] (fun _ => (0 : ℝ)) := by
        have hcont : Continuous (fun s : ℝ => (s, z.2)) := continuous_id.prodMk continuous_const
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot)] with s hs
        simp [image_eq_zero_of_notMem_tsupport hs]
      have h1 : G z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : G' z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))
      rw [h1, h2, mul_zero, mul_zero, add_zero]
      exact (hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq hev
  have hzero := integral_dTime_eq_zero hsupp_prod hprod_cont hsupp_der hder
  have hint1 : Integrable (fun z : SpaceTime n => F' z * G z) volume := by
    have hc : Continuous (fun z : SpaceTime n => F' z * G z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hF'_cont.continuousAt (hU.mem_nhds hz)).mul hG_cont.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
    exact hc.integrable_of_hasCompactSupport hG_supp.mul_left
  have hint2 : Integrable (fun z : SpaceTime n => F z * G' z) volume := by
    have hc : Continuous (fun z : SpaceTime n => F z * G' z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hF_cont.continuousAt (hU.mem_nhds hz)).mul hG'_cont.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
        have hw' : w ∉ tsupport G' := fun h => hw (hG'_sub h)
        simp [image_eq_zero_of_notMem_tsupport hw']
    have hs : HasCompactSupport (fun z : SpaceTime n => F z * G' z) :=
      HasCompactSupport.of_support_subset_isCompact hG_supp.isCompact fun z hz => by
        by_contra hnot
        apply hz
        simp [image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))]
    exact hc.integrable_of_hasCompactSupport hs
  rw [integral_add hint1 hint2] at hzero
  linarith

lemma integral_mul_dSpace_eq_neg {n : ℕ} (i : Fin n) {U : Set (SpaceTime n)} (hU : IsOpen U)
    {F F' G G' : SpaceTime n → ℝ}
    (hF_cont : ContinuousOn F U) (hF'_cont : ContinuousOn F' U)
    (hF_deriv : ∀ z ∈ U, HasDerivAt (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i 1)) (F' z) 0)
    (hG_cont : Continuous G) (hG'_cont : Continuous G')
    (hG_supp : HasCompactSupport G) (hG_sub : tsupport G ⊆ U)
    (hG_deriv : ∀ z : SpaceTime n,
      HasDerivAt (fun s : ℝ => G (z.1, z.2 + s • EuclideanSpace.single i 1)) (G' z) 0) :
    (∫ z : SpaceTime n, F' z * G z) = -(∫ z : SpaceTime n, F z * G' z) := by
  have hG'_sub : tsupport G' ⊆ tsupport G := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport G)
    by_contra hnot
    have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
    have hev : (fun s : ℝ => G (z.1, z.2 + s • EuclideanSpace.single i 1)) =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      have hcont : Continuous (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ))) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = z := by ext <;> simp
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    have h0 : G' z = 0 := ((hG_deriv z).congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 (0 : ℝ))
    exact hz h0
  have hFG_cont : Continuous (fun z : SpaceTime n => F' z * G z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hF'_cont.continuousAt (hU.mem_nhds hz)).mul hG_cont.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
      filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hFG'_cont : Continuous (fun z : SpaceTime n => F z * G' z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hF_cont.continuousAt (hU.mem_nhds hz)).mul hG'_cont.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
      filter_upwards [hopen.mem_nhds (fun h => hz (hG_sub h))] with w hw
      simp [image_eq_zero_of_notMem_tsupport (fun h => hw (hG'_sub h))]
  have hsupp_prod : HasCompactSupport (fun z : SpaceTime n => F z * G z) := hG_supp.mul_left
  have hsupp_der : HasCompactSupport (fun z : SpaceTime n => F' z * G z + F z * G' z) := by
    refine HasCompactSupport.of_support_subset_isCompact hG_supp.isCompact fun z hz => ?_
    by_contra hnot
    apply hz
    simp [image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))]
  have hder : ∀ z : SpaceTime n,
      HasDerivAt (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i 1) *
        G (z.1, z.2 + s • EuclideanSpace.single i 1)) (F' z * G z + F z * G' z) 0 := by
    intro z
    by_cases hz : z ∈ U
    · have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = z := by ext <;> simp
      have hmul := (hF_deriv z hz).mul (hG_deriv z)
      rw [h0] at hmul
      exact hmul
    · have hopen : IsOpen (tsupport G)ᶜ := (isClosed_tsupport G).isOpen_compl
      have hnot : z ∉ tsupport G := fun h => hz (hG_sub h)
      have hev : (fun s : ℝ => F (z.1, z.2 + s • EuclideanSpace.single i 1) *
          G (z.1, z.2 + s • EuclideanSpace.single i 1)) =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
        have hcont : Continuous (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ))) :=
          continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
        have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = z := by ext <;> simp
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
        simp [image_eq_zero_of_notMem_tsupport hs]
      have h1 : G z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have h2 : G' z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))
      rw [h1, h2, mul_zero, mul_zero, add_zero]
      exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq hev
  have hzero := integral_dSpace_eq_zero i hsupp_prod (hFG_cont.add hFG'_cont) hsupp_der hder
  have hint1 : Integrable (fun z : SpaceTime n => F' z * G z) volume :=
    hFG_cont.integrable_of_hasCompactSupport hG_supp.mul_left
  have hint2 : Integrable (fun z : SpaceTime n => F z * G' z) volume :=
    hFG'_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hG_supp.isCompact fun z hz => by
        by_contra hnot; apply hz; simp [image_eq_zero_of_notMem_tsupport (fun h => hnot (hG'_sub h))])
  dsimp only [Pi.add_apply] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

-- Section 3: 1D-product smooth mollifier and Young's L^1 * L^2 -> L^2 inequality

noncomputable def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def β1D (s : ℝ) : ℝ := bump1D.normed volume s

noncomputable def β_eps (ε s : ℝ) : ℝ := ε⁻¹ * β1D (s / ε)

noncomputable def ρ_eps (n : ℕ) (ε : ℝ) (z : SpaceTime n) : ℝ :=
  β_eps ε z.1 * ∏ m : Fin n, β_eps ε (z.2 m)

lemma β1D_contDiff : ContDiff ℝ ∞ β1D :=
  bump1D.contDiff_normed

lemma β1D_nonneg (s : ℝ) : 0 ≤ β1D s :=
  bump1D.nonneg_normed s

lemma integral_β1D_eq_one : (∫ s : ℝ, β1D s) = 1 :=
  bump1D.integral_normed

lemma β1D_support_subset : tsupport β1D ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  intro s hs
  have h1 : s ∈ tsupport (bump1D : ℝ → ℝ) := by
    have : tsupport β1D ⊆ tsupport (bump1D : ℝ → ℝ) := by
      unfold β1D ContDiffBump.normed
      exact closure_mono (fun x hx => by
        rw [Function.mem_support] at hx ⊢
        intro h0; exact hx (by simp [h0]))
    exact this hs
  rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h1
  exact h1

lemma β_eps_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ β_eps ε s :=
  mul_nonneg (inv_nonneg.mpr hε.le) (β1D_nonneg _)

lemma β_eps_contDiff {ε : ℝ} : ContDiff ℝ ∞ (β_eps ε) :=
  contDiff_const.mul (β1D_contDiff.comp (contDiff_id.div_const ε))

lemma integral_β_eps_eq_one {ε : ℝ} (hε : 0 < ε) : (∫ s : ℝ, β_eps ε s) = 1 := by
  unfold β_eps
  rw [integral_const_mul]
  have hcomp := MeasureTheory.Measure.integral_comp_div β1D ε
  simp only [smul_eq_mul, abs_of_pos hε, integral_β1D_eq_one, mul_one] at hcomp
  rw [hcomp, inv_mul_cancel₀ hε.ne']

lemma β_eps_eq_zero_of_abs_gt {ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 < |s|) : β_eps ε s = 0 := by
  unfold β_eps
  have hnot : s / ε ∉ tsupport β1D := by
    intro hmem
    have hcc := β1D_support_subset hmem
    have habs : |s / ε| ≤ 1 / 2 := abs_le.mpr hcc
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at habs
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

lemma ρ_eps_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (z : SpaceTime n) : 0 ≤ ρ_eps n ε z :=
  mul_nonneg (β_eps_nonneg hε _) (Finset.prod_nonneg fun _ _ => β_eps_nonneg hε _)

lemma ρ_eps_contDiff {n : ℕ} {ε : ℝ} : ContDiff ℝ ∞ (ρ_eps n ε) := by
  unfold ρ_eps
  have hprod_cd : ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun z : SpaceTime n => ∏ m ∈ s, β_eps ε (z.2 m)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime n => (1 : ℝ)))
    | insert a t ha ih =>
      have heq : (fun z : SpaceTime n => ∏ m ∈ insert a t, β_eps ε (z.2 m)) =
          fun z => β_eps ε (z.2 a) * ∏ m ∈ t, β_eps ε (z.2 m) := by
        funext z; exact Finset.prod_insert ha
      rw [heq]
      have hcoord : ContDiff ℝ ∞ (fun z : SpaceTime n => z.2 a) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff).comp contDiff_snd
      exact (β_eps_contDiff.comp hcoord).mul ih
  exact (β_eps_contDiff.comp contDiff_fst).mul (hprod_cd Finset.univ)

lemma ρ_eps_eq_zero_of_gt {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : SpaceTime n}
    (hz : ε / 2 < |z.1| ∨ ∃ m : Fin n, ε / 2 < |z.2 m|) : ρ_eps n ε z = 0 := by
  unfold ρ_eps
  rcases hz with ht | ⟨m, hm⟩
  · rw [β_eps_eq_zero_of_abs_gt hε ht, zero_mul]
  · rw [Finset.prod_eq_zero (Finset.mem_univ m) (β_eps_eq_zero_of_abs_gt hε hm), mul_zero]

lemma ρ_eps_norm_le_of_ne_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε) {z : SpaceTime n}
    (hz : ρ_eps n ε z ≠ 0) :
    |z.1| ≤ ε / 2 ∧ ‖z.2‖ ≤ (n : ℝ) * (ε / 2) := by
  have ht : |z.1| ≤ ε / 2 := by
    by_contra h; push Not at h
    exact hz (ρ_eps_eq_zero_of_gt hε (Or.inl h))
  have hm : ∀ m : Fin n, |z.2 m| ≤ ε / 2 := by
    intro m; by_contra h; push Not at h
    exact hz (ρ_eps_eq_zero_of_gt hε (Or.inr ⟨m, h⟩))
  refine ⟨ht, ?_⟩
  have hsq : ‖z.2‖ ^ 2 ≤ ((n : ℝ) * (ε / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ m : Fin n, ‖z.2 m‖ ^ 2
        ≤ ∑ _m : Fin n, (ε / 2) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hm m) 2
      _ = (n : ℝ) * (ε / 2) ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * (ε / 2) ^ 2 := by
          cases n with
          | zero => simp
          | succ k =>
            have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
            have h1sq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right h1sq (sq_nonneg (ε / 2))
      _ = ((n : ℝ) * (ε / 2)) ^ 2 := by ring
  nlinarith [norm_nonneg z.2, show 0 ≤ (n : ℝ) * (ε / 2) by positivity]

lemma integral_ρ_eps_eq_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (∫ z : SpaceTime n, ρ_eps n ε z) = 1 := by
  have hmul := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space n)))
    (β_eps ε) (fun x : Space n => ∏ m : Fin n, β_eps ε (x m))
  change (∫ z : ℝ × Space n, β_eps ε z.1 * (∏ m : Fin n, β_eps ε (z.2 m)) ∂(volume.prod volume)) = 1
  rw [hmul, integral_β_eps_eq_one hε, one_mul]
  have heq : (∫ x : Space n, ∏ m : Fin n, β_eps ε (x m)) =
      ∫ x : Fin n → ℝ, ∏ m : Fin n, β_eps ε (x m) ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    change _ = ∫ x : Fin n → ℝ, ∏ m : Fin n, β_eps ε (x m)
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
    rfl
  rw [heq, MeasureTheory.integral_fintype_prod_eq_prod]
  simp [integral_β_eps_eq_one hε]

-- Translation and negation invariance of Lebesgue measure on SpaceTime n
lemma spaceTime_isAddRightInvariant (n : ℕ) :
    (volume : Measure (SpaceTime n)).IsAddRightInvariant := by
  constructor; intro g
  change Measure.map (Prod.map (· + g.1) (· + g.2)) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map volume volume (measurable_add_const g.1) (measurable_add_const g.2),
    MeasureTheory.map_add_right_eq_self, MeasureTheory.map_add_right_eq_self]

lemma spaceTime_isAddLeftInvariant (n : ℕ) :
    (volume : Measure (SpaceTime n)).IsAddLeftInvariant := by
  constructor; intro g
  change Measure.map (Prod.map (g.1 + ·) (g.2 + ·)) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map volume volume (measurable_const_add g.1) (measurable_const_add g.2),
    MeasureTheory.map_add_left_eq_self, MeasureTheory.map_add_left_eq_self]

lemma spaceTime_isNegInvariant (n : ℕ) :
    (volume : Measure (SpaceTime n)).IsNegInvariant := by
  constructor
  change Measure.map (Prod.map Neg.neg Neg.neg) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map volume volume measurable_neg measurable_neg,
    Measure.map_neg_eq_self, Measure.map_neg_eq_self]

-- Young's L^1 * L^2 -> L^2 convolution inequality
lemma young_L1_L2 {n : ℕ} {K w : SpaceTime n → ℝ} {M : ℝ}
    (hK_cont : Continuous K) (hK_int : Integrable K volume)
    (hK_norm : (∫ z : SpaceTime n, |K z|) ≤ M)
    (hM : 0 ≤ M) (hw : MemLp w 2 volume) :
    MemLp (fun z : SpaceTime n => ∫ y : SpaceTime n, K (z - y) * w y) 2 volume ∧
      (∫ z : SpaceTime n, (∫ y : SpaceTime n, K (z - y) * w y) ^ 2) ≤
        M ^ 2 * ∫ y : SpaceTime n, (w y) ^ 2 := by
  have := spaceTime_isAddRightInvariant n
  have := spaceTime_isAddLeftInvariant n
  have := spaceTime_isNegInvariant n
  have hw_sq : Integrable (fun y : SpaceTime n => (w y) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hw.integrable_sq
  have hprod_int : Integrable (Function.uncurry fun z y : SpaceTime n => |K (z - y)| * (w y) ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff']
    · constructor
      · filter_upwards with y
        have hK_shift : Integrable (fun z : SpaceTime n => |K (z - y)|) volume :=
          hK_int.norm.comp_sub_right y
        exact hK_shift.mul_const ((w y) ^ 2)
      · refine (hw_sq.const_mul (∫ u : SpaceTime n, |K u|)).congr ?_
        filter_upwards with y
        dsimp only [Function.uncurry]
        have hK_shift : (∫ z : SpaceTime n, ‖|K (z - y)| * (w y) ^ 2‖) =
            (∫ u : SpaceTime n, |K u|) * (w y) ^ 2 := by
          have h1 : (fun z : SpaceTime n => ‖|K (z - y)| * (w y) ^ 2‖) =
              fun z => |K (z - y)| * (w y) ^ 2 := by
            funext z
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          rw [h1, integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun u => |K u|) y]
        exact hK_shift.symm
    · have h1 : AEStronglyMeasurable (fun p : SpaceTime n × SpaceTime n => |K (p.1 - p.2)|)
          (volume.prod volume) :=
        (hK_cont.comp (continuous_fst.sub continuous_snd)).abs.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : SpaceTime n × SpaceTime n => (w p.2) ^ 2)
          (volume.prod volume) :=
        hw_sq.aestronglyMeasurable.comp_snd
      exact h1.mul h2
  have hmeas_conv : AEStronglyMeasurable (fun z : SpaceTime n => ∫ y : SpaceTime n, K (z - y) * w y) volume := by
    refine AEStronglyMeasurable.integral_prod_right'
      (f := Function.uncurry fun z y : SpaceTime n => K (z - y) * w y) ?_
    exact (hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hw.aestronglyMeasurable.comp_snd
  have hslice_int : ∀ᵐ z : SpaceTime n, Integrable (fun y : SpaceTime n => |K (z - y)| * (w y) ^ 2) volume :=
    hprod_int.prod_right_ae
  have hpt_cs : ∀ᵐ z : SpaceTime n,
      (∫ y : SpaceTime n, K (z - y) * w y) ^ 2 ≤
        M * ∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2 := by
    filter_upwards [hslice_int] with z hz
    have hK_z : Integrable (fun y : SpaceTime n => |K (z - y)|) volume :=
      hK_int.norm.comp_sub_left z
    have hK_z_eq : (∫ y : SpaceTime n, |K (z - y)|) = ∫ u : SpaceTime n, |K u| :=
      MeasureTheory.integral_sub_left_eq_self (fun u => |K u|) volume z
    have hKw_int : Integrable (fun y : SpaceTime n => |K (z - y) * w y|) volume := by
      have hdom : Integrable (fun y : SpaceTime n => |K (z - y)| + |K (z - y)| * (w y) ^ 2) volume :=
        hK_z.add hz
      refine hdom.mono'
        (((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hw.aestronglyMeasurable).norm ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      have hwy : |w y| ≤ 1 + (w y) ^ 2 := by nlinarith [sq_nonneg (|w y| - 1), sq_abs (w y)]
      have := mul_le_mul_of_nonneg_left hwy (abs_nonneg (K (z - y)))
      linarith
    have hcs : (∫ y : SpaceTime n, |K (z - y) * w y|) ^ 2 ≤
        (∫ y : SpaceTime n, |K (z - y)|) * (∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) := by
      set A : ℝ := ∫ y : SpaceTime n, |K (z - y)|
      set B : ℝ := ∫ y : SpaceTime n, |K (z - y) * w y|
      set C : ℝ := ∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2
      have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
        intro t
        have hnn : 0 ≤ ∫ y : SpaceTime n, |K (z - y)| * (t - |w y|) ^ 2 :=
          integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
        have hexp : (fun y : SpaceTime n => |K (z - y)| * (t - |w y|) ^ 2) =
            fun y => (t ^ 2 * |K (z - y)| - 2 * t * |K (z - y) * w y|) + |K (z - y)| * (w y) ^ 2 := by
          funext y
          rw [abs_mul, sub_sq, sq_abs]
          ring
        have hint_sub : Integrable (fun y : SpaceTime n => t ^ 2 * |K (z - y)| - 2 * t * |K (z - y) * w y|) volume :=
          (hK_z.const_mul (t ^ 2)).sub (hKw_int.const_mul (2 * t))
        rw [hexp, integral_add hint_sub hz,
          integral_sub (hK_z.const_mul (t ^ 2)) (hKw_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at hnn
        dsimp only [A, B, C]
        linarith
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hBne
          have h1 := hquad ((C + 1) / (2 * B))
          rw [hA0, zero_mul, zero_sub] at h1
          have hcancel : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by field_simp [hBne]
          linarith
        rw [hB0, hA0]; simp
      · have hApos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) (Ne.symm hA0)
        have h1 := hquad (B / A)
        have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
          field_simp [hA0]; ring
        rw [hsimp, div_nonneg_iff] at h1
        rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
    have habs_int : |∫ y : SpaceTime n, K (z - y) * w y| ≤ ∫ y : SpaceTime n, |K (z - y) * w y| := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : SpaceTime n => K (z - y) * w y)
    have hsq_le : (∫ y : SpaceTime n, K (z - y) * w y) ^ 2 ≤ (∫ y : SpaceTime n, |K (z - y) * w y|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_int 2
    have hnnC : 0 ≤ ∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2 :=
      integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc
      (∫ y : SpaceTime n, K (z - y) * w y) ^ 2
        ≤ (∫ y : SpaceTime n, |K (z - y)|) * (∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) :=
          hsq_le.trans hcs
      _ = (∫ u : SpaceTime n, |K u|) * (∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) := by rw [hK_z_eq]
      _ ≤ M * (∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_norm hnnC
  have houter_int : Integrable (fun z : SpaceTime n => M * ∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) volume :=
    hprod_int.integral_prod_left.const_mul M
  have hsq_int : Integrable (fun z : SpaceTime n => (∫ y : SpaceTime n, K (z - y) * w y) ^ 2) volume := by
    refine houter_int.mono' (hmeas_conv.pow 2) ?_
    filter_upwards [hpt_cs] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  have hmemLp : MemLp (fun z : SpaceTime n => ∫ y : SpaceTime n, K (z - y) * w y) 2 volume := by
    rw [memLp_two_iff_integrable_sq hmeas_conv]
    exact hsq_int
  refine ⟨hmemLp, ?_⟩
  have htonelli : (∫ z : SpaceTime n, ∫ y : SpaceTime n, |K (z - y)| * (w y) ^ 2) =
      (∫ u : SpaceTime n, |K u|) * ∫ y : SpaceTime n, (w y) ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have hrew : ∀ y : SpaceTime n, (∫ z : SpaceTime n, |K (z - y)| * (w y) ^ 2) =
        (∫ u : SpaceTime n, |K u|) * (w y) ^ 2 := fun y => by
      rw [integral_mul_const, MeasureTheory.integral_sub_right_eq_self (fun u => |K u|) y]
    simp_rw [hrew, integral_const_mul]
  have hle := integral_mono_ae hsq_int houter_int hpt_cs
  rw [integral_const_mul, htonelli] at hle
  have hnn_w : 0 ≤ ∫ y : SpaceTime n, (w y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hle2 : M * ((∫ u : SpaceTime n, |K u|) * ∫ y : SpaceTime n, (w y) ^ 2) ≤
      M ^ 2 * ∫ y : SpaceTime n, (w y) ^ 2 := by
    have : M * (∫ u : SpaceTime n, |K u|) ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hK_norm hM
    calc
      M * ((∫ u : SpaceTime n, |K u|) * ∫ y : SpaceTime n, (w y) ^ 2)
        = (M * ∫ u : SpaceTime n, |K u|) * ∫ y : SpaceTime n, (w y) ^ 2 := by ring
      _ ≤ M ^ 2 * ∫ y : SpaceTime n, (w y) ^ 2 := mul_le_mul_of_nonneg_right this hnn_w
  exact hle.trans hle2

-- Section 4: Hilbert-space weak compactness in L^2(Q')

lemma exists_weak_limit_L2 {n : ℕ} {Q' : Set (SpaceTime n)} {w_seq : ℕ → SpaceTime n → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hmem : ∀ k : ℕ, MemLp (w_seq k) 2 (volume.restrict Q'))
    (hbd : ∀ k : ℕ, (∫ z in Q', (w_seq k z) ^ 2) ≤ B) :
    ∃ w : SpaceTime n → ℝ, MemLp w 2 (volume.restrict Q') ∧
      (∫ z in Q', (w z) ^ 2) ≤ B ∧
      ∀ (φ : SpaceTime n → ℝ) (c : ℝ), MemLp φ 2 (volume.restrict Q') →
        Tendsto (fun k : ℕ => ∫ z in Q', w_seq k z * φ z) atTop (𝓝 c) →
        (∫ z in Q', w z * φ z) = c := by
  let μ : Measure (SpaceTime n) := volume.restrict Q'
  let H := Lp ℝ 2 μ
  let u : ℕ → H := fun k => (hmem k).toLp (w_seq k)
  let R : ℝ := Real.sqrt B
  have hR : 0 ≤ R := Real.sqrt_nonneg B
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ R := by
    intro k
    have hsq : ‖u k‖ ^ 2 = ∫ z in Q', (w_seq k z) ^ 2 := by
      have h1 : inner ℝ (u k) (u k) = ∫ z in Q', (w_seq k z) ^ 2 := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hmem k).coeFn_toLp] with z hz
        rw [hz, RCLike.inner_apply, conj_trivial, sq]
      rw [real_inner_self_eq_norm_sq] at h1
      exact h1
    have hle : ‖u k‖ ^ 2 ≤ R ^ 2 := by
      rw [hsq, Real.sq_sqrt hB]; exact hbd k
    nlinarith [norm_nonneg (u k)]
  let dualMap : H → WeakDual ℝ H := fun x =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ H x)
  let Kset : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  have hK_comp : IsCompact Kset := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R
  have hmem_K : ∀ k : ℕ, dualMap (u k) ∈ Kset := by
    intro k
    change WeakDual.toStrongDual (dualMap (u k)) ∈ Metric.closedBall (0 : StrongDual ℝ H) R
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [dualMap]
    rw [LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map]
    exact hu_norm k
  have hle_prin : Filter.map (fun k => dualMap (u k)) atTop ≤ Filter.principal Kset := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hmem_K
  obtain ⟨Llim, hLlim_mem, hclust⟩ := hK_comp.exists_clusterPt hle_prin
  let vH : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual Llim)
  have hv_norm : ‖vH‖ ≤ R := by
    have h1 : ‖WeakDual.toStrongDual Llim‖ ≤ R := by
      have := hLlim_mem
      change WeakDual.toStrongDual Llim ∈ Metric.closedBall (0 : StrongDual ℝ H) R at this
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    dsimp only [vH]
    rw [LinearIsometryEquiv.norm_map]
    exact h1
  refine ⟨(vH : SpaceTime n → ℝ), MeasureTheory.Lp.memLp vH, ?_, ?_⟩
  · -- ∫ z in Q', (vH z)^2 ≤ B
    have hsq : (∫ z in Q', ((vH : SpaceTime n → ℝ) z) ^ 2) = ‖vH‖ ^ 2 := by
      have h1 : inner ℝ vH vH = ∫ z in Q', ((vH : SpaceTime n → ℝ) z) ^ 2 := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only
        rw [RCLike.inner_apply, conj_trivial, sq]
      rw [real_inner_self_eq_norm_sq] at h1
      exact h1.symm
    rw [hsq]
    calc
      ‖vH‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg vH) hv_norm 2
      _ = B := Real.sq_sqrt hB
  · -- Weak limit identification
    intro φ c hφ htend
    let φH : H := hφ.toLp φ
    have hcont_eval : Continuous (fun L : WeakDual ℝ H => L φH) := WeakDual.eval_continuous φH
    have hclust_eval : ClusterPt (Llim φH) (Filter.map (fun k => dualMap (u k) φH) atTop) := by
      have hmap := hclust.map hcont_eval.continuousAt tendsto_map
      simpa [Filter.map_map, Function.comp_def] using hmap
    have heq_seq : ∀ k : ℕ, dualMap (u k) φH = ∫ z in Q', w_seq k z * φ z := by
      intro k
      change (InnerProductSpace.toDual ℝ H (u k)) φH = _
      rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmem k).coeFn_toLp, hφ.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply, conj_trivial, mul_comm]
    have heq_lim : Llim φH = ∫ z in Q', (vH : SpaceTime n → ℝ) z * φ z := by
      have h1 : Llim φH = (WeakDual.toStrongDual Llim) φH := rfl
      have h2 : WeakDual.toStrongDual Llim = InnerProductSpace.toDual ℝ H vH := by
        dsimp only [vH]; exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
      rw [h1, h2, InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
    simp_rw [heq_seq] at hclust_eval
    rw [heq_lim] at hclust_eval
    have hne : (𝓝 (∫ z in Q', (vH : SpaceTime n → ℝ) z * φ z) ⊓ 𝓝 c).NeBot :=
      hclust_eval.mono (le_trans le_rfl htend)
    exact eq_of_nhds_neBot hne

-- Section 5: Explicit derivatives of the 1D-product mollifier

lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => fderiv ℝ f x 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hf.fderiv_right (by decide))
  have heq : deriv f = fun x : ℝ => fderiv ℝ f x 1 := by
    funext x
    exact ((hf.differentiable (by decide) x).hasFDerivAt.hasDerivAt.deriv).symm
  rw [heq]
  exact h1

lemma tsupport_deriv_subset {f : ℝ → ℝ} : tsupport (deriv f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hev : f =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h0 : deriv f x = 0 := by
    rw [hev.deriv_eq]; simp
  exact hx h0

noncomputable def β1D' (s : ℝ) : ℝ := deriv β1D s
noncomputable def β1D'' (s : ℝ) : ℝ := deriv β1D' s

noncomputable def β_eps' (ε s : ℝ) : ℝ := ε⁻¹ * (ε⁻¹ * β1D' (s / ε))
noncomputable def β_eps'' (ε s : ℝ) : ℝ := ε⁻¹ * (ε⁻¹ * (ε⁻¹ * β1D'' (s / ε)))

lemma β1D'_contDiff : ContDiff ℝ ∞ β1D' := contDiff_deriv_infty β1D_contDiff
lemma β1D''_contDiff : ContDiff ℝ ∞ β1D'' := contDiff_deriv_infty β1D'_contDiff

lemma β1D'_support_subset : tsupport β1D' ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
  tsupport_deriv_subset.trans β1D_support_subset

lemma β1D''_support_subset : tsupport β1D'' ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
  tsupport_deriv_subset.trans β1D'_support_subset

lemma β1D_hasDerivAt (s : ℝ) : HasDerivAt β1D (β1D' s) s :=
  (β1D_contDiff.differentiable (by decide) s).hasDerivAt

lemma β1D'_hasDerivAt (s : ℝ) : HasDerivAt β1D' (β1D'' s) s :=
  (β1D'_contDiff.differentiable (by decide) s).hasDerivAt

lemma β_eps_hasDerivAt {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (β_eps ε) (β_eps' ε s) s := by
  unfold β_eps β_eps'
  have hdiv : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) s := (hasDerivAt_id s).div_const ε
  have hcomp : HasDerivAt (fun u : ℝ => β1D (u / ε)) (β1D' (s / ε) * (1 / ε)) s :=
    (β1D_hasDerivAt (s / ε)).comp s hdiv
  have hmul := hcomp.const_mul ε⁻¹
  exact hmul.congr_deriv (by simp only [one_div]; ring)

lemma β_eps'_hasDerivAt {ε : ℝ} (hε : ε ≠ 0) (s : ℝ) :
    HasDerivAt (β_eps' ε) (β_eps'' ε s) s := by
  unfold β_eps' β_eps''
  have hdiv : HasDerivAt (fun u : ℝ => u / ε) (1 / ε) s := (hasDerivAt_id s).div_const ε
  have hcomp : HasDerivAt (fun u : ℝ => β1D' (u / ε)) (β1D'' (s / ε) * (1 / ε)) s :=
    (β1D'_hasDerivAt (s / ε)).comp s hdiv
  have hmul := (hcomp.const_mul ε⁻¹).const_mul ε⁻¹
  exact hmul.congr_deriv (by simp only [one_div]; ring)

lemma β_eps'_contDiff {ε : ℝ} : ContDiff ℝ ∞ (β_eps' ε) :=
  contDiff_const.mul (contDiff_const.mul (β1D'_contDiff.comp (contDiff_id.div_const ε)))

lemma β_eps''_contDiff {ε : ℝ} : ContDiff ℝ ∞ (β_eps'' ε) :=
  contDiff_const.mul (contDiff_const.mul (contDiff_const.mul (β1D''_contDiff.comp (contDiff_id.div_const ε))))

lemma β_eps'_eq_zero_of_abs_gt {ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 < |s|) : β_eps' ε s = 0 := by
  unfold β_eps'
  have hnot : s / ε ∉ tsupport β1D' := by
    intro hmem
    have habs : |s / ε| ≤ 1 / 2 := abs_le.mpr (β1D'_support_subset hmem)
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at habs
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero]

lemma β_eps''_eq_zero_of_abs_gt {ε s : ℝ} (hε : 0 < ε) (hs : ε / 2 < |s|) : β_eps'' ε s = 0 := by
  unfold β_eps''
  have hnot : s / ε ∉ tsupport β1D'' := by
    intro hmem
    have habs : |s / ε| ≤ 1 / 2 := abs_le.mpr (β1D''_support_subset hmem)
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε] at habs
    linarith
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, mul_zero, mul_zero]

lemma exists_bound_of_tsupport_subset_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : tsupport f ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |f s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s => ?_⟩
  by_cases hs : s ∈ tsupport f
  · have h1 := hM s (hsupp hs)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hs, abs_zero]
    exact le_max_right _ _

lemma exists_bound_β_eps {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |β_eps ε s| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_tsupport_subset_Icc β1D_contDiff.continuous β1D_support_subset
  refine ⟨ε⁻¹ * M, mul_nonneg (inv_nonneg.mpr hε.le) hM0, fun s => ?_⟩
  unfold β_eps
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr hε.le)

lemma exists_bound_β_eps' {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |β_eps' ε s| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_tsupport_subset_Icc β1D'_contDiff.continuous β1D'_support_subset
  refine ⟨ε⁻¹ * (ε⁻¹ * M), mul_nonneg (inv_nonneg.mpr hε.le) (mul_nonneg (inv_nonneg.mpr hε.le) hM0), fun s => ?_⟩
  unfold β_eps'
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.mpr hε.le)) (inv_nonneg.mpr hε.le)

lemma exists_bound_β_eps'' {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |β_eps'' ε s| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_tsupport_subset_Icc β1D''_contDiff.continuous β1D''_support_subset
  have hi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  refine ⟨ε⁻¹ * (ε⁻¹ * (ε⁻¹ * M)), mul_nonneg hi (mul_nonneg hi (mul_nonneg hi hM0)), fun s => ?_⟩
  unfold β_eps''
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) hi) hi) hi

noncomputable def C_β1 : ℝ := ∫ s : ℝ, |β1D' s|

lemma C_β1_nonneg : 0 ≤ C_β1 := integral_nonneg fun _ => abs_nonneg _

lemma integrable_abs_β1D' : Integrable (fun s : ℝ => |β1D' s|) volume := by
  have hsupp : HasCompactSupport (fun s : ℝ => |β1D' s|) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun s hs => by
      rw [Function.mem_support] at hs
      refine β1D'_support_subset (subset_tsupport β1D' ?_)
      rw [Function.mem_support]; intro h0; exact hs (by simp [h0])
  exact (continuous_abs.comp β1D'_contDiff.continuous).integrable_of_hasCompactSupport hsupp

lemma integral_abs_β_eps' {ε : ℝ} (hε : 0 < ε) :
    (∫ s : ℝ, |β_eps' ε s|) = ε⁻¹ * C_β1 := by
  have hrew : (fun s : ℝ => |β_eps' ε s|) = fun s => (ε⁻¹ * ε⁻¹) * |β1D' (s / ε)| := by
    funext s; unfold β_eps'
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε), mul_assoc]
  rw [hrew, integral_const_mul]
  have hcomp := MeasureTheory.Measure.integral_comp_div (fun u : ℝ => |β1D' u|) ε
  simp only [smul_eq_mul, abs_of_pos hε] at hcomp
  rw [hcomp]
  unfold C_β1
  have hne : ε ≠ 0 := hε.ne'
  field_simp

noncomputable def dTime_ρ (n : ℕ) (ε : ℝ) (z : SpaceTime n) : ℝ :=
  β_eps' ε z.1 * ∏ m : Fin n, β_eps ε (z.2 m)

noncomputable def dSpace_ρ (n : ℕ) (ε : ℝ) (i : Fin n) (z : SpaceTime n) : ℝ :=
  β_eps ε z.1 * (β_eps' ε (z.2 i) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m))

noncomputable def dTime_dSpace_ρ (n : ℕ) (ε : ℝ) (i : Fin n) (z : SpaceTime n) : ℝ :=
  β_eps' ε z.1 * (β_eps' ε (z.2 i) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m))

noncomputable def dSpace_dSpace_ρ (n : ℕ) (ε : ℝ) (k i : Fin n) (z : SpaceTime n) : ℝ :=
  if k = i then
    β_eps ε z.1 * (β_eps'' ε (z.2 i) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m))
  else
    β_eps ε z.1 * (β_eps' ε (z.2 k) * (β_eps' ε (z.2 i) * ∏ m ∈ (Finset.univ.erase i).erase k, β_eps ε (z.2 m)))

lemma dSpace_dSpace_ρ_comm {n : ℕ} {ε : ℝ} (k i : Fin n) (z : SpaceTime n) :
    dSpace_dSpace_ρ n ε k i z = dSpace_dSpace_ρ n ε i k z := by
  unfold dSpace_dSpace_ρ
  by_cases h : k = i
  · subst h; simp
  · have h' : i ≠ k := Ne.symm h
    simp only [h, h', ↓reduceIte]
    rw [Finset.erase_right_comm]
    ring

lemma continuous_prod_β_eps {n : ℕ} {ε : ℝ} (s : Finset (Fin n)) :
    Continuous (fun z : SpaceTime n => ∏ m ∈ s, β_eps ε (z.2 m)) := by
  refine continuous_finsetProd s fun m _ => ?_
  have hcoord : Continuous (fun z : SpaceTime n => z.2 m) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous).comp continuous_snd
  exact β_eps_contDiff.continuous.comp hcoord

lemma dTime_ρ_continuous {n : ℕ} {ε : ℝ} : Continuous (dTime_ρ n ε) :=
  (β_eps'_contDiff.continuous.comp continuous_fst).mul (continuous_prod_β_eps Finset.univ)

lemma dSpace_ρ_continuous {n : ℕ} {ε : ℝ} (i : Fin n) : Continuous (dSpace_ρ n ε i) :=
  (β_eps_contDiff.continuous.comp continuous_fst).mul
    (((β_eps'_contDiff.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd))).mul
      (continuous_prod_β_eps (Finset.univ.erase i)))

lemma dTime_dSpace_ρ_continuous {n : ℕ} {ε : ℝ} (i : Fin n) : Continuous (dTime_dSpace_ρ n ε i) :=
  (β_eps'_contDiff.continuous.comp continuous_fst).mul
    (((β_eps'_contDiff.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd))).mul
      (continuous_prod_β_eps (Finset.univ.erase i)))

lemma dSpace_dSpace_ρ_continuous {n : ℕ} {ε : ℝ} (k i : Fin n) : Continuous (dSpace_dSpace_ρ n ε k i) := by
  unfold dSpace_dSpace_ρ
  by_cases h : k = i
  · simp only [h, ↓reduceIte]
    exact (β_eps_contDiff.continuous.comp continuous_fst).mul
      (((β_eps''_contDiff.continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd))).mul
        (continuous_prod_β_eps (Finset.univ.erase i)))
  · simp only [h, ↓reduceIte]
    exact (β_eps_contDiff.continuous.comp continuous_fst).mul
      (((β_eps'_contDiff.continuous.comp
        (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous).comp continuous_snd))).mul
        (((β_eps'_contDiff.continuous.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp continuous_snd))).mul
          (continuous_prod_β_eps ((Finset.univ.erase i).erase k))))

lemma prod_β_eps_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (s : Finset (Fin n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |∏ m ∈ s, β_eps ε (z.2 m)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_β_eps hε
  refine ⟨M ^ s.card, pow_nonneg hM0 _, fun z => ?_⟩
  rw [Finset.abs_prod]
  calc
    ∏ m ∈ s, |β_eps ε (z.2 m)| ≤ ∏ _m ∈ s, M :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun m _ => hM _)
    _ = M ^ s.card := by simp

lemma ρ_eps_exists_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |ρ_eps n ε z| ≤ M := by
  obtain ⟨M1, hM1, h1⟩ := exists_bound_β_eps hε
  obtain ⟨M2, hM2, h2⟩ := prod_β_eps_bound (n := n) hε Finset.univ
  refine ⟨M1 * M2, mul_nonneg hM1 hM2, fun z => ?_⟩
  unfold ρ_eps; rw [abs_mul]
  exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM1

lemma dTime_ρ_exists_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |dTime_ρ n ε z| ≤ M := by
  obtain ⟨M1, hM1, h1⟩ := exists_bound_β_eps' hε
  obtain ⟨M2, hM2, h2⟩ := prod_β_eps_bound (n := n) hε Finset.univ
  refine ⟨M1 * M2, mul_nonneg hM1 hM2, fun z => ?_⟩
  unfold dTime_ρ; rw [abs_mul]
  exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM1

lemma dSpace_ρ_exists_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |dSpace_ρ n ε i z| ≤ M := by
  obtain ⟨M0, hM0, h0⟩ := exists_bound_β_eps hε
  obtain ⟨M1, hM1, h1⟩ := exists_bound_β_eps' hε
  obtain ⟨M2, hM2, h2⟩ := prod_β_eps_bound (n := n) hε (Finset.univ.erase i)
  refine ⟨M0 * (M1 * M2), mul_nonneg hM0 (mul_nonneg hM1 hM2), fun z => ?_⟩
  unfold dSpace_ρ; rw [abs_mul, abs_mul]
  exact mul_le_mul (h0 _) (mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM1)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM0

lemma dTime_dSpace_ρ_exists_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |dTime_dSpace_ρ n ε i z| ≤ M := by
  obtain ⟨M1, hM1, h1⟩ := exists_bound_β_eps' hε
  obtain ⟨M2, hM2, h2⟩ := prod_β_eps_bound (n := n) hε (Finset.univ.erase i)
  refine ⟨M1 * (M1 * M2), mul_nonneg hM1 (mul_nonneg hM1 hM2), fun z => ?_⟩
  unfold dTime_dSpace_ρ; rw [abs_mul, abs_mul]
  exact mul_le_mul (h1 _) (mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM1)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM1

lemma dSpace_dSpace_ρ_exists_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε) (k i : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |dSpace_dSpace_ρ n ε k i z| ≤ M := by
  obtain ⟨M0, hM0, h0⟩ := exists_bound_β_eps hε
  obtain ⟨M1, hM1, h1⟩ := exists_bound_β_eps' hε
  obtain ⟨M2, hM2, h2⟩ := exists_bound_β_eps'' hε
  unfold dSpace_dSpace_ρ
  by_cases h : k = i
  · obtain ⟨Mp, hMp, hp⟩ := prod_β_eps_bound (n := n) hε (Finset.univ.erase i)
    refine ⟨M0 * (M2 * Mp), mul_nonneg hM0 (mul_nonneg hM2 hMp), fun z => ?_⟩
    simp only [h, ↓reduceIte, abs_mul]
    exact mul_le_mul (h0 _) (mul_le_mul (h2 _) (hp _) (abs_nonneg _) hM2)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM0
  · obtain ⟨Mp, hMp, hp⟩ := prod_β_eps_bound (n := n) hε ((Finset.univ.erase i).erase k)
    refine ⟨M0 * (M1 * (M1 * Mp)), mul_nonneg hM0 (mul_nonneg hM1 (mul_nonneg hM1 hMp)), fun z => ?_⟩
    simp only [h, ↓reduceIte, abs_mul]
    exact mul_le_mul (h0 _)
      (mul_le_mul (h1 _) (mul_le_mul (h1 _) (hp _) (abs_nonneg _) hM1)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM1)
      (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hM0

lemma dSpace_ρ_eq_zero_of_gt {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) {z : SpaceTime n}
    (hz : ε / 2 < |z.1| ∨ ∃ m : Fin n, ε / 2 < |z.2 m|) : dSpace_ρ n ε i z = 0 := by
  unfold dSpace_ρ
  rcases hz with ht | ⟨m, hm⟩
  · rw [β_eps_eq_zero_of_abs_gt hε ht, zero_mul]
  · by_cases hmi : m = i
    · subst hmi; rw [β_eps'_eq_zero_of_abs_gt hε hm, zero_mul, mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩)
        (β_eps_eq_zero_of_abs_gt hε hm), mul_zero, mul_zero]

lemma dSpace_ρ_norm_le_of_ne_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) {z : SpaceTime n}
    (hz : dSpace_ρ n ε i z ≠ 0) :
    |z.1| ≤ ε / 2 ∧ ‖z.2‖ ≤ (n : ℝ) * (ε / 2) := by
  have ht : |z.1| ≤ ε / 2 := by
    by_contra h; push Not at h
    exact hz (dSpace_ρ_eq_zero_of_gt hε i (Or.inl h))
  have hm : ∀ m : Fin n, |z.2 m| ≤ ε / 2 := by
    intro m; by_contra h; push Not at h
    exact hz (dSpace_ρ_eq_zero_of_gt hε i (Or.inr ⟨m, h⟩))
  refine ⟨ht, ?_⟩
  have hsq : ‖z.2‖ ^ 2 ≤ ((n : ℝ) * (ε / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ m : Fin n, ‖z.2 m‖ ^ 2 ≤ ∑ _m : Fin n, (ε / 2) ^ 2 := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hm m) 2
      _ = (n : ℝ) * (ε / 2) ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * (ε / 2) ^ 2 := by
        have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · norm_num
          · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
            nlinarith
        exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = ((n : ℝ) * (ε / 2)) ^ 2 := by ring
  nlinarith [norm_nonneg z.2, mul_nonneg (Nat.cast_nonneg n) (half_pos hε).le]

lemma ρ_eps_hasDerivAt_time {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => ρ_eps n ε (z.1 + s, z.2)) (dTime_ρ n ε z) 0 := by
  unfold ρ_eps dTime_ρ
  have h1 : HasDerivAt (fun s : ℝ => β_eps ε (z.1 + s)) (β_eps' ε z.1) 0 := by
    have ha : HasDerivAt (fun s : ℝ => z.1 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z.1
    have hc := (β_eps_hasDerivAt hε (z.1 + 0)).comp (0 : ℝ) ha
    simpa [Function.comp_def] using hc
  simpa using h1.mul_const (∏ m : Fin n, β_eps ε (z.2 m))

lemma ρ_eps_hasDerivAt_space {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => ρ_eps n ε (z.1, z.2 + s • EuclideanSpace.single i 1)) (dSpace_ρ n ε i z) 0 := by
  have heq : (fun s : ℝ => ρ_eps n ε (z.1, z.2 + s • EuclideanSpace.single i 1)) =
      fun s : ℝ => β_eps ε z.1 * (β_eps ε (z.2 i + s) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m)) := by
    funext s; unfold ρ_eps
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (z.2 + s • EuclideanSpace.single i (1 : ℝ)) i = z.2 i + s := by
      simp [EuclideanSpace.single_apply]
    rw [hi]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ i := (Finset.mem_erase.mp hm).1
    have hm_val : (z.2 + s • EuclideanSpace.single i (1 : ℝ)) m = z.2 m := by
      simp [EuclideanSpace.single_apply, hne]
    rw [hm_val]
  rw [heq]
  unfold dSpace_ρ
  have h1 : HasDerivAt (fun s : ℝ => β_eps ε (z.2 i + s)) (β_eps' ε (z.2 i)) 0 := by
    have ha : HasDerivAt (fun s : ℝ => z.2 i + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 i)
    have hc := (β_eps_hasDerivAt hε (z.2 i + 0)).comp (0 : ℝ) ha
    simpa [Function.comp_def] using hc
  exact (h1.mul_const _).const_mul _

lemma dTime_ρ_hasDerivAt_space {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dTime_ρ n ε (z.1, z.2 + s • EuclideanSpace.single i 1)) (dTime_dSpace_ρ n ε i z) 0 := by
  have heq : (fun s : ℝ => dTime_ρ n ε (z.1, z.2 + s • EuclideanSpace.single i 1)) =
      fun s : ℝ => β_eps' ε z.1 * (β_eps ε (z.2 i + s) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m)) := by
    funext s; unfold dTime_ρ
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (z.2 + s • EuclideanSpace.single i (1 : ℝ)) i = z.2 i + s := by
      simp [EuclideanSpace.single_apply]
    rw [hi]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ i := (Finset.mem_erase.mp hm).1
    have hm_val : (z.2 + s • EuclideanSpace.single i (1 : ℝ)) m = z.2 m := by
      simp [EuclideanSpace.single_apply, hne]
    rw [hm_val]
  rw [heq]
  unfold dTime_dSpace_ρ
  have h1 : HasDerivAt (fun s : ℝ => β_eps ε (z.2 i + s)) (β_eps' ε (z.2 i)) 0 := by
    have ha : HasDerivAt (fun s : ℝ => z.2 i + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 i)
    have hc := (β_eps_hasDerivAt hε (z.2 i + 0)).comp (0 : ℝ) ha
    simpa [Function.comp_def] using hc
  exact (h1.mul_const _).const_mul _

lemma dSpace_ρ_hasDerivAt_time {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dSpace_ρ n ε i (z.1 + s, z.2)) (dTime_dSpace_ρ n ε i z) 0 := by
  unfold dSpace_ρ dTime_dSpace_ρ
  have h1 : HasDerivAt (fun s : ℝ => β_eps ε (z.1 + s)) (β_eps' ε z.1) 0 := by
    have ha : HasDerivAt (fun s : ℝ => z.1 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z.1
    have hc := (β_eps_hasDerivAt hε (z.1 + 0)).comp (0 : ℝ) ha
    simpa [Function.comp_def] using hc
  simpa using h1.mul_const (β_eps' ε (z.2 i) * ∏ m ∈ Finset.univ.erase i, β_eps ε (z.2 m))

lemma dSpace_ρ_hasDerivAt_space {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (k i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dSpace_ρ n ε i (z.1, z.2 + s • EuclideanSpace.single k 1))
      (dSpace_dSpace_ρ n ε k i z) 0 := by
  unfold dSpace_ρ dSpace_dSpace_ρ
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    have heq : (fun s : ℝ => β_eps ε z.1 *
        (β_eps' ε ((z.2 + s • EuclideanSpace.single k (1 : ℝ)) k) *
          ∏ m ∈ Finset.univ.erase k, β_eps ε ((z.2 + s • EuclideanSpace.single k (1 : ℝ)) m))) =
        fun s : ℝ => β_eps ε z.1 * (β_eps' ε (z.2 k + s) * ∏ m ∈ Finset.univ.erase k, β_eps ε (z.2 m)) := by
      funext s; congr 1
      have hk : (z.2 + s • EuclideanSpace.single k (1 : ℝ)) k = z.2 k + s := by
        simp [EuclideanSpace.single_apply]
      rw [hk]; congr 1
      refine Finset.prod_congr rfl fun m hm => ?_
      have hne : m ≠ k := (Finset.mem_erase.mp hm).1
      simp [EuclideanSpace.single_apply, hne]
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => β_eps' ε (z.2 k + s)) (β_eps'' ε (z.2 k)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => z.2 k + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 k)
      have hc := (β_eps'_hasDerivAt hε (z.2 k + 0)).comp (0 : ℝ) ha
      simpa [Function.comp_def] using hc
    exact (h1.mul_const _).const_mul _
  · simp only [hki, ↓reduceIte]
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    have heq : (fun s : ℝ => β_eps ε z.1 *
        (β_eps' ε ((z.2 + s • EuclideanSpace.single k (1 : ℝ)) i) *
          ∏ m ∈ Finset.univ.erase i, β_eps ε ((z.2 + s • EuclideanSpace.single k (1 : ℝ)) m))) =
        fun s : ℝ => β_eps ε z.1 * (β_eps ε (z.2 k + s) *
          (β_eps' ε (z.2 i) * ∏ m ∈ (Finset.univ.erase i).erase k, β_eps ε (z.2 m))) := by
      funext s
      have hi_val : (z.2 + s • EuclideanSpace.single k (1 : ℝ)) i = z.2 i := by
        simp [EuclideanSpace.single_apply, Ne.symm hki]
      rw [hi_val, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hk_mem]
      have hk_val : (z.2 + s • EuclideanSpace.single k (1 : ℝ)) k = z.2 k + s := by
        simp [EuclideanSpace.single_apply]
      rw [hk_val]
      have hprod : ∏ m ∈ (Finset.univ.erase i).erase k, β_eps ε ((z.2 + s • EuclideanSpace.single k (1 : ℝ)) m) =
          ∏ m ∈ (Finset.univ.erase i).erase k, β_eps ε (z.2 m) := by
        refine Finset.prod_congr rfl fun m hm => ?_
        have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
        simp [EuclideanSpace.single_apply, hmk]
      rw [hprod]; ring
    rw [heq]
    have h1 : HasDerivAt (fun s : ℝ => β_eps ε (z.2 k + s)) (β_eps' ε (z.2 k)) 0 := by
      have ha : HasDerivAt (fun s : ℝ => z.2 k + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.2 k)
      have hc := (β_eps_hasDerivAt hε (z.2 k + 0)).comp (0 : ℝ) ha
      simpa [Function.comp_def] using hc
    exact (h1.mul_const _).const_mul _

lemma integral_abs_dSpace_ρ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    (∫ z : SpaceTime n, |dSpace_ρ n ε i z|) = ε⁻¹ * C_β1 := by
  have heq : (fun z : SpaceTime n => |dSpace_ρ n ε i z|) =
      fun z : SpaceTime n => β_eps ε z.1 *
        ∏ m : Fin n, (if m = i then |β_eps' ε (z.2 m)| else β_eps ε (z.2 m)) := by
    funext z; unfold dSpace_ρ
    rw [abs_mul, abs_mul, abs_of_nonneg (β_eps_nonneg hε z.1), Finset.abs_prod]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    have hne : m ≠ i := (Finset.mem_erase.mp hm).1
    simp [hne, abs_of_nonneg (β_eps_nonneg hε _)]
  rw [heq]
  have hprod_mul := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Space n)))
    (f := fun t : ℝ => β_eps ε t)
    (g := fun x : Space n => ∏ m : Fin n, (if m = i then |β_eps' ε (x m)| else β_eps ε (x m)))
  change (∫ z : ℝ × Space n, β_eps ε z.1 *
      ∏ m : Fin n, (if m = i then |β_eps' ε (z.2 m)| else β_eps ε (z.2 m)) ∂(volume.prod volume)) = _
  rw [hprod_mul, integral_β_eps_eq_one hε, one_mul]
  let f : Fin n → ℝ → ℝ := fun m s => if m = i then |β_eps' ε s| else β_eps ε s
  have heq_pi : (∫ x : Space n, ∏ m : Fin n, f m (x m)) =
      ∫ y : Fin n → ℝ, ∏ m : Fin n, f m (y m) ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
    change _ = ∫ y : Fin n → ℝ, ∏ m : Fin n, f m (y m)
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
    rfl
  change (∫ x : Space n, ∏ m : Fin n, f m (x m)) = _
  rw [heq_pi, MeasureTheory.integral_fintype_prod_eq_prod f]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hfi : (∫ s : ℝ, f i s) = ε⁻¹ * C_β1 := by
    simp only [f, ↓reduceIte]; exact integral_abs_β_eps' hε
  rw [hfi]
  have h1 : ∏ m ∈ Finset.univ.erase i, (∫ s : ℝ, f m s) = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    have hne : m ≠ i := (Finset.mem_erase.mp hm).1
    simp only [f, hne, ↓reduceIte]; exact integral_β_eps_eq_one hε
  rw [h1, mul_one]

lemma integrable_abs_dSpace_ρ {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    Integrable (fun z : SpaceTime n => |dSpace_ρ n ε i z|) volume := by
  have hsupp : HasCompactSupport (fun z : SpaceTime n => |dSpace_ρ n ε i z|) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : SpaceTime n) (((n : ℝ) + 1) * ε)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    have hne : dSpace_ρ n ε i z ≠ 0 := fun h0 => hz (by simp [h0])
    have ⟨h1, h2⟩ := dSpace_ρ_norm_le_of_ne_zero hε i hne
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (continuous_abs.comp (dSpace_ρ_continuous i)).integrable_of_hasCompactSupport hsupp

-- Section 6: Convolution calculus, mollification derivatives, and L^2 convergence

noncomputable def conv {n : ℕ} (K w : SpaceTime n → ℝ) (z : SpaceTime n) : ℝ :=
  ∫ y : SpaceTime n, K (z - y) * w y

noncomputable def mollify (n : ℕ) (ε : ℝ) (w : SpaceTime n → ℝ) (z : SpaceTime n) : ℝ :=
  conv (ρ_eps n ε) w z

lemma conv_continuous {n : ℕ} {K w : SpaceTime n → ℝ} {M : ℝ}
    (hK_cont : Continuous K) (hM : ∀ u : SpaceTime n, |K u| ≤ M)
    (hw_int : Integrable w volume) :
    Continuous (conv K w) := by
  unfold conv
  refine MeasureTheory.continuous_of_dominated (bound := fun y : SpaceTime n => M * |w y|) ?_ ?_ ?_ ?_
  · intro z
    exact ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      hw_int.aestronglyMeasurable
  · intro z
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  · exact hw_int.abs.const_mul M
  · refine ae_of_all _ fun y => ?_
    exact (hK_cont.comp (continuous_id.sub continuous_const)).mul continuous_const

lemma conv_hasDerivAt_time {n : ℕ} {K K' w : SpaceTime n → ℝ} {M M' : ℝ}
    (hK_cont : Continuous K) (hM : ∀ u : SpaceTime n, |K u| ≤ M)
    (hK'_cont : Continuous K') (hM' : ∀ u : SpaceTime n, |K' u| ≤ M')
    (hderiv : ∀ u : SpaceTime n, HasDerivAt (fun s : ℝ => K (u.1 + s, u.2)) (K' u) 0)
    (hw_int : Integrable w volume) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => conv K w (z.1 + s, z.2)) (conv K' w z) 0 := by
  unfold conv
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun (s : ℝ) (y : SpaceTime n) => K ((z.1 + s, z.2) - y) * w y)
    (F' := fun (s : ℝ) (y : SpaceTime n) => K' ((z.1 + s, z.2) - y) * w y)
    (bound := fun y : SpaceTime n => M' * |w y|)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun s => by
      have hm : AEStronglyMeasurable (fun y : SpaceTime n => K ((z.1 + s, z.2) - y) * w y) volume :=
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      exact hm)
    (by
      have hm : AEStronglyMeasurable (fun y : SpaceTime n => K ((z.1 + (0 : ℝ), z.2) - y) * w y) volume :=
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      refine (hw_int.abs.const_mul M).mono' hm (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    (by
      have hm : AEStronglyMeasurable (fun y : SpaceTime n => K' ((z.1 + (0 : ℝ), z.2) - y) * w y) volume :=
        (hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      exact hm)
    (ae_of_all _ fun y s _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' _) (abs_nonneg _))
    (hw_int.abs.const_mul M')
    (ae_of_all _ fun y s _ => by
      have hd0 := hderiv ((z.1 + s, z.2) - y)
      have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
      have hd0' : HasDerivAt (fun u : ℝ => K (((z.1 + s, z.2) - y).1 + u, ((z.1 + s, z.2) - y).2))
          (K' ((z.1 + s, z.2) - y)) (s - s) := by rwa [sub_self]
      have hcomp := HasDerivAt.comp
        (h₂ := fun u : ℝ => K (((z.1 + s, z.2) - y).1 + u, ((z.1 + s, z.2) - y).2))
        (h := fun r : ℝ => r - s) s hd0' hsub
      rw [mul_one] at hcomp
      have hcongr : HasDerivAt (fun r : ℝ => K ((z.1 + r, z.2) - y)) (K' ((z.1 + s, z.2) - y)) s := by
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        dsimp only [Function.comp_def, Prod.fst_sub, Prod.snd_sub]
        congr 1; ext
        · dsimp only [Prod.fst_sub]; ring
        · rfl
      exact hcongr.mul_const (w y))
  have h2 := hres.2
  simpa using h2

lemma conv_hasDerivAt_space {n : ℕ} {K K' w : SpaceTime n → ℝ} {M M' : ℝ} (i : Fin n)
    (hK_cont : Continuous K) (hM : ∀ u : SpaceTime n, |K u| ≤ M)
    (hK'_cont : Continuous K') (hM' : ∀ u : SpaceTime n, |K' u| ≤ M')
    (hderiv : ∀ u : SpaceTime n,
      HasDerivAt (fun s : ℝ => K (u.1, u.2 + s • EuclideanSpace.single i 1)) (K' u) 0)
    (hw_int : Integrable w volume) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => conv K w (z.1, z.2 + s • EuclideanSpace.single i 1)) (conv K' w z) 0 := by
  unfold conv
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := (0 : ℝ)) (s := Set.univ)
    (F := fun (s : ℝ) (y : SpaceTime n) => K ((z.1, z.2 + s • EuclideanSpace.single i 1) - y) * w y)
    (F' := fun (s : ℝ) (y : SpaceTime n) => K' ((z.1, z.2 + s • EuclideanSpace.single i 1) - y) * w y)
    (bound := fun y : SpaceTime n => M' * |w y|)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun s => by
      have hm : AEStronglyMeasurable
          (fun y : SpaceTime n => K ((z.1, z.2 + s • EuclideanSpace.single i 1) - y) * w y) volume :=
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      exact hm)
    (by
      have hm : AEStronglyMeasurable
          (fun y : SpaceTime n => K ((z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i 1) - y) * w y) volume :=
        (hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      refine (hw_int.abs.const_mul M).mono' hm (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    (by
      have hm : AEStronglyMeasurable
          (fun y : SpaceTime n => K' ((z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i 1) - y) * w y) volume :=
        (hK'_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hw_int.aestronglyMeasurable
      exact hm)
    (ae_of_all _ fun y s _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM' _) (abs_nonneg _))
    (hw_int.abs.const_mul M')
    (ae_of_all _ fun y s _ => by
      have hd0 := hderiv ((z.1, z.2 + s • EuclideanSpace.single i 1) - y)
      have hsub : HasDerivAt (fun r : ℝ => r - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
      have hd0' : HasDerivAt (fun u : ℝ => K (((z.1, z.2 + s • EuclideanSpace.single i 1) - y).1,
          ((z.1, z.2 + s • EuclideanSpace.single i 1) - y).2 + u • EuclideanSpace.single i 1))
          (K' ((z.1, z.2 + s • EuclideanSpace.single i 1) - y)) (s - s) := by rwa [sub_self]
      have hcomp := HasDerivAt.comp
        (h₂ := fun u : ℝ => K (((z.1, z.2 + s • EuclideanSpace.single i 1) - y).1,
          ((z.1, z.2 + s • EuclideanSpace.single i 1) - y).2 + u • EuclideanSpace.single i 1))
        (h := fun r : ℝ => r - s) s hd0' hsub
      rw [mul_one] at hcomp
      have hcongr : HasDerivAt (fun r : ℝ => K ((z.1, z.2 + r • EuclideanSpace.single i 1) - y))
          (K' ((z.1, z.2 + s • EuclideanSpace.single i 1) - y)) s := by
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
        dsimp only [Function.comp_def, Prod.fst_sub, Prod.snd_sub]
        congr 1; ext
        · rfl
        · dsimp only [Prod.snd_sub]
          simp [sub_smul]; abel
      exact hcongr.mul_const (w y))
  have h2 := hres.2
  simpa using h2

lemma mollify_continuous {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) : Continuous (mollify n ε w) := by
  obtain ⟨M, _, hM⟩ := ρ_eps_exists_bound (n := n) hε
  exact conv_continuous ρ_eps_contDiff.continuous hM hw

lemma mollify_hasDerivAt_time {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => mollify n ε w (z.1 + s, z.2)) (conv (dTime_ρ n ε) w z) 0 := by
  obtain ⟨M, _, hM⟩ := ρ_eps_exists_bound (n := n) hε
  obtain ⟨M', _, hM'⟩ := dTime_ρ_exists_bound (n := n) hε
  exact conv_hasDerivAt_time ρ_eps_contDiff.continuous hM dTime_ρ_continuous hM'
    (ρ_eps_hasDerivAt_time hε.ne') hw z

lemma mollify_hasDerivAt_space {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => mollify n ε w (z.1, z.2 + s • EuclideanSpace.single i 1))
      (conv (dSpace_ρ n ε i) w z) 0 := by
  obtain ⟨M, _, hM⟩ := ρ_eps_exists_bound (n := n) hε
  obtain ⟨M', _, hM'⟩ := dSpace_ρ_exists_bound (n := n) hε i
  exact conv_hasDerivAt_space i ρ_eps_contDiff.continuous hM (dSpace_ρ_continuous i) hM'
    (ρ_eps_hasDerivAt_space hε.ne' i) hw z

lemma dTime_mollify_eq {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (z : SpaceTime n) :
    dTime (mollify n ε w) z = conv (dTime_ρ n ε) w z :=
  (mollify_hasDerivAt_time hε hw z).deriv

lemma dSpace_mollify_eq {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) (z : SpaceTime n) :
    dSpace i (mollify n ε w) z = conv (dSpace_ρ n ε i) w z :=
  (mollify_hasDerivAt_space hε hw i z).deriv

lemma dTime_mollify_continuous {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) : Continuous (dTime (mollify n ε w)) := by
  have heq : dTime (mollify n ε w) = conv (dTime_ρ n ε) w := funext (dTime_mollify_eq hε hw)
  rw [heq]
  obtain ⟨M, _, hM⟩ := dTime_ρ_exists_bound (n := n) hε
  exact conv_continuous dTime_ρ_continuous hM hw

lemma dSpace_mollify_continuous {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) :
    Continuous (dSpace i (mollify n ε w)) := by
  have heq : dSpace i (mollify n ε w) = conv (dSpace_ρ n ε i) w := funext (dSpace_mollify_eq hε hw i)
  rw [heq]
  obtain ⟨M, _, hM⟩ := dSpace_ρ_exists_bound (n := n) hε i
  exact conv_continuous (dSpace_ρ_continuous i) hM hw

lemma dTime_mollify_hasDerivAt_space {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dTime (mollify n ε w) (z.1, z.2 + s • EuclideanSpace.single i 1))
      (conv (dTime_dSpace_ρ n ε i) w z) 0 := by
  have heq : dTime (mollify n ε w) = conv (dTime_ρ n ε) w := funext (dTime_mollify_eq hε hw)
  rw [heq]
  obtain ⟨M, _, hM⟩ := dTime_ρ_exists_bound (n := n) hε
  obtain ⟨M', _, hM'⟩ := dTime_dSpace_ρ_exists_bound (n := n) hε i
  exact conv_hasDerivAt_space i dTime_ρ_continuous hM (dTime_dSpace_ρ_continuous i) hM'
    (dTime_ρ_hasDerivAt_space hε.ne' i) hw z

lemma dSpace_mollify_hasDerivAt_time {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dSpace i (mollify n ε w) (z.1 + s, z.2))
      (conv (dTime_dSpace_ρ n ε i) w z) 0 := by
  have heq : dSpace i (mollify n ε w) = conv (dSpace_ρ n ε i) w := funext (dSpace_mollify_eq hε hw i)
  rw [heq]
  obtain ⟨M, _, hM⟩ := dSpace_ρ_exists_bound (n := n) hε i
  obtain ⟨M', _, hM'⟩ := dTime_dSpace_ρ_exists_bound (n := n) hε i
  exact conv_hasDerivAt_time (dSpace_ρ_continuous i) hM (dTime_dSpace_ρ_continuous i) hM'
    (dSpace_ρ_hasDerivAt_time hε.ne' i) hw z

lemma dSpace_mollify_hasDerivAt_space {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (k i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => dSpace i (mollify n ε w) (z.1, z.2 + s • EuclideanSpace.single k 1))
      (conv (dSpace_dSpace_ρ n ε k i) w z) 0 := by
  have heq : dSpace i (mollify n ε w) = conv (dSpace_ρ n ε i) w := funext (dSpace_mollify_eq hε hw i)
  rw [heq]
  obtain ⟨M, _, hM⟩ := dSpace_ρ_exists_bound (n := n) hε i
  obtain ⟨M', _, hM'⟩ := dSpace_dSpace_ρ_exists_bound (n := n) hε k i
  exact conv_hasDerivAt_space k (dSpace_ρ_continuous i) hM (dSpace_dSpace_ρ_continuous k i) hM'
    (dSpace_ρ_hasDerivAt_space hε.ne' k i) hw z

lemma dTime_dSpace_mollify_comm {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) (z : SpaceTime n) :
    dTime (dSpace i (mollify n ε w)) z = dSpace i (dTime (mollify n ε w)) z := by
  change deriv (fun s : ℝ => dSpace i (mollify n ε w) (z.1 + s, z.2)) 0 =
    deriv (fun s : ℝ => dTime (mollify n ε w) (z.1, z.2 + s • EuclideanSpace.single i 1)) 0
  rw [(dSpace_mollify_hasDerivAt_time hε hw i z).deriv,
      (dTime_mollify_hasDerivAt_space hε hw i z).deriv]

lemma dSpace_dSpace_mollify_comm {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (k i : Fin n) (z : SpaceTime n) :
    dSpace k (dSpace i (mollify n ε w)) z = dSpace i (dSpace k (mollify n ε w)) z := by
  change deriv (fun s : ℝ => dSpace i (mollify n ε w) (z.1, z.2 + s • EuclideanSpace.single k 1)) 0 =
    deriv (fun s : ℝ => dSpace k (mollify n ε w) (z.1, z.2 + s • EuclideanSpace.single i 1)) 0
  rw [(dSpace_mollify_hasDerivAt_space hε hw k i z).deriv,
      (dSpace_mollify_hasDerivAt_space hε hw i k z).deriv]
  unfold conv
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [dSpace_dSpace_ρ_comm]

lemma dTime_dSpace_mollify_continuous {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (i : Fin n) :
    Continuous (dTime (dSpace i (mollify n ε w))) := by
  have heq : dTime (dSpace i (mollify n ε w)) = conv (dTime_dSpace_ρ n ε i) w :=
    funext fun z => (dSpace_mollify_hasDerivAt_time hε hw i z).deriv
  rw [heq]
  obtain ⟨M, _, hM⟩ := dTime_dSpace_ρ_exists_bound (n := n) hε i
  exact conv_continuous (dTime_dSpace_ρ_continuous i) hM hw

lemma dSpace_dSpace_mollify_continuous {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : Integrable w volume) (k i : Fin n) :
    Continuous (dSpace k (dSpace i (mollify n ε w))) := by
  have heq : dSpace k (dSpace i (mollify n ε w)) = conv (dSpace_dSpace_ρ n ε k i) w :=
    funext fun z => (dSpace_mollify_hasDerivAt_space hε hw k i z).deriv
  rw [heq]
  obtain ⟨M, _, hM⟩ := dSpace_dSpace_ρ_exists_bound (n := n) hε k i
  exact conv_continuous (dSpace_dSpace_ρ_continuous k i) hM hw

lemma mollify_L2_le {n : ℕ} {ε : ℝ} {w : SpaceTime n → ℝ}
    (hε : 0 < ε) (hw : MemLp w 2 volume) :
    MemLp (mollify n ε w) 2 volume ∧
      (∫ z : SpaceTime n, (mollify n ε w z) ^ 2) ≤ ∫ z : SpaceTime n, (w z) ^ 2 := by
  have hK_int : Integrable (ρ_eps n ε) volume := by
    have hsupp : HasCompactSupport (ρ_eps n ε) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : SpaceTime n) (((n : ℝ) + 1) * ε)) ?_
      intro u hu
      rw [Function.mem_support] at hu
      have ⟨h1, h2⟩ := ρ_eps_norm_le_of_ne_zero hε hu
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact ρ_eps_contDiff.continuous.integrable_of_hasCompactSupport hsupp
  have hK_norm : (∫ u : SpaceTime n, |ρ_eps n ε u|) ≤ 1 := by
    have habs : (fun u : SpaceTime n => |ρ_eps n ε u|) = ρ_eps n ε :=
      funext fun u => abs_of_nonneg (ρ_eps_nonneg hε u)
    rw [habs, integral_ρ_eps_eq_one hε]
  have ⟨hmem, hle⟩ := young_L1_L2 (K := ρ_eps n ε) (w := w) (M := 1)
    ρ_eps_contDiff.continuous hK_int hK_norm (by norm_num) hw
  rw [one_pow, one_mul] at hle
  exact ⟨hmem, hle⟩

lemma mollify_tendsto_L2 {n : ℕ} {w : SpaceTime n → ℝ}
    (hw_lp : MemLp w 2 volume) :
    Tendsto (fun ε : ℝ => ∫ z : SpaceTime n, (mollify n ε w z - w z) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη_pos : 0 < Real.sqrt (δ / 2) / 3 := div_pos (Real.sqrt_pos.mpr (half_pos hδ)) (by norm_num)
  let η : ℝ := Real.sqrt (δ / 2) / 3
  have hη_ne : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨ψ, hψ_supp, hψ_dist, hψ_cont, hψ_lp⟩ :=
    hw_lp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤) hη_ne
  have hdiff_lp : MemLp (w - ψ) 2 volume := hw_lp.sub hψ_lp
  have hdiff_sq : (∫ z : SpaceTime n, (w z - ψ z) ^ 2) ≤ η ^ 2 := by
    have h1 : eLpNorm (w - ψ) 2 volume ^ 2 ≤ (ENNReal.ofReal η) ^ 2 :=
      pow_le_pow_left' hψ_dist 2
    have hsq_eq : ∫ z : SpaceTime n, (w z - ψ z) ^ 2 =
        (eLpNorm (w - ψ) 2 volume).toReal ^ 2 := by
      have h2 := hdiff_lp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      simp only [ENNReal.toReal_ofNat] at h2
      have hnn : 0 ≤ ∫ z : SpaceTime n, (w z - ψ z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hr : (eLpNorm (w - ψ) 2 volume).toReal = (∫ z : SpaceTime n, (w z - ψ z) ^ 2) ^ ((1 : ℝ) / 2) := by
        have hint_eq : (∫ a : SpaceTime n, ‖(w - ψ) a‖ ^ (2 : ℝ)) = ∫ z : SpaceTime n, (w z - ψ z) ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun a => ?_)
          simp [Real.norm_eq_abs, Real.rpow_two, sq_abs]
        rw [h2, hint_eq, ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), one_div]
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    rw [hsq_eq]
    have htoReal : (eLpNorm (w - ψ) 2 volume).toReal ≤ η := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_dist
      rwa [ENNReal.toReal_ofReal hη_pos.le] at hle
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
  obtain ⟨R, hR⟩ := hψ_supp.isBounded.subset_ball (0 : SpaceTime n)
  let R' : ℝ := max R 0 + ((n : ℝ) + 1)
  let B : Set (SpaceTime n) := Metric.closedBall (0 : SpaceTime n) R'
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hB_fin : volume B < ⊤ := hB_comp.measure_lt_top
  have hψ_uc : UniformContinuous ψ := hψ_supp.uniformContinuous_of_continuous hψ_cont
  let τ : ℝ := η / Real.sqrt (volume.real B + 1)
  have hτ_pos : 0 < τ := div_pos hη_pos (Real.sqrt_pos.mpr (by linarith [MeasureTheory.measureReal_nonneg (μ := volume) (s := B)]))
  rw [Metric.uniformContinuous_iff] at hψ_uc
  obtain ⟨γ, hγ_pos, hγ⟩ := hψ_uc τ hτ_pos
  let ε₁ : ℝ := min 1 (γ / ((n : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (div_pos hγ_pos (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε₁_pos] with ε ⟨hε_pos, hε_lt⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hε_le1 : ε ≤ 1 := (hε_lt.trans_le (min_le_left _ _)).le
  have hε_lt_γ : ((n : ℝ) + 1) * ε < γ := by
    have h1 : ε < γ / ((n : ℝ) + 1) := hε_lt.trans_le (min_le_right _ _)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rwa [lt_div_iff₀ hpos, mul_comm] at h1
  -- Pointwise decomposition: mollify ε w z - w z = mollify ε (w - ψ) z + (mollify ε ψ z - ψ z) + (ψ z - w z)
  have hlin : ∀ z : SpaceTime n,
      mollify n ε w z - w z =
        mollify n ε (w - ψ) z + (mollify n ε ψ z - ψ z) + (ψ z - w z) := by
    intro z
    have hρ_lp : MemLp (fun y : SpaceTime n => ρ_eps n ε (z - y)) 2 volume := by
      have hsupp_z : HasCompactSupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall z (((n : ℝ) + 1) * ε)) ?_
        intro y hy
        rw [Function.mem_support] at hy
        have ⟨h1, h2⟩ := ρ_eps_norm_le_of_ne_zero hε_pos hy
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, Prod.norm_def]
        exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      exact (ρ_eps_contDiff.continuous.comp (continuous_const.sub continuous_id :
        Continuous (fun y : SpaceTime n => z - y))).memLp_of_hasCompactSupport hsupp_z
    have hint_w : Integrable (fun y : SpaceTime n => ρ_eps n ε (z - y) * w y) volume :=
      hρ_lp.integrable_mul hw_lp
    have hint_ψ : Integrable (fun y : SpaceTime n => ρ_eps n ε (z - y) * ψ y) volume :=
      hρ_lp.integrable_mul hψ_lp
    have hsub : mollify n ε (w - ψ) z = mollify n ε w z - mollify n ε ψ z := by
      unfold mollify conv
      simp_rw [Pi.sub_apply, mul_sub]
      exact integral_sub hint_w hint_ψ
    linarith
  -- Term 1: L^2 bound on mollify ε (w - ψ)
  have ⟨h1_lp, h1_le⟩ := mollify_L2_le hε_pos hdiff_lp
  -- Term 2: pointwise bound on mollify ε ψ z - ψ z
  have hψ_diff_zero : ∀ z : SpaceTime n, z ∉ B → mollify n ε ψ z - ψ z = 0 := by
    intro z hz
    have hz_gt : R' < ‖z‖ := by
      by_contra hle; push Not at hle
      exact hz (by rw [Metric.mem_closedBall, dist_zero_right]; exact hle)
    have hψz : ψ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hlt := hR hmem
      rw [Metric.mem_ball, dist_zero_right] at hlt
      have : R' ≥ R := by dsimp only [R']; linarith [le_max_left R 0, Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hmz : mollify n ε ψ z = 0 := by
      unfold mollify conv
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      by_cases hρ : ρ_eps n ε (z - y) = 0
      · simp [hρ]
      · have ⟨ht, hx⟩ := ρ_eps_norm_le_of_ne_zero hε_pos hρ
        have hzy_le : ‖z - y‖ ≤ ((n : ℝ) + 1) * ε := by
          rw [Prod.norm_def]
          exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
            (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        have hy_gt : R < ‖y‖ := by
          have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_le_norm_sub_add z y
          have h1 : ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          dsimp only [R'] at hz_gt
          linarith [le_max_left R 0]
        have hψy : ψ y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          have hlt := hR hmem
          rw [Metric.mem_ball, dist_zero_right] at hlt
          linarith
        simp [hψy]
    rw [hmz, hψz, sub_zero]
  have hψ_diff_bd : ∀ z : SpaceTime n, |mollify n ε ψ z - ψ z| ≤ τ := by
    intro z
    have hch : mollify n ε ψ z = ∫ u : SpaceTime n, ρ_eps n ε u * ψ (z - u) := by
      unfold mollify conv
      haveI := spaceTime_isNegInvariant n
      haveI := spaceTime_isAddLeftInvariant n
      have h1 := MeasureTheory.integral_sub_left_eq_self (μ := volume)
        (fun u : SpaceTime n => ρ_eps n ε u * ψ (z - u)) z
      simpa [sub_sub_cancel] using h1
    have hsub_eq : mollify n ε ψ z - ψ z = ∫ u : SpaceTime n, ρ_eps n ε u * (ψ (z - u) - ψ z) := by
      rw [hch]
      have hρ_int : Integrable (ρ_eps n ε) volume := by
        have hsupp_ρ : HasCompactSupport (ρ_eps n ε) := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_closedBall (0 : SpaceTime n) (((n : ℝ) + 1) * ε)) ?_
          intro u hu; rw [Function.mem_support] at hu
          have ⟨h1, h2⟩ := ρ_eps_norm_le_of_ne_zero hε_pos hu
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
          exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
            (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        exact ρ_eps_contDiff.continuous.integrable_of_hasCompactSupport hsupp_ρ
      obtain ⟨Mψ, hMψ⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ_cont.continuousOn
      have hψ_bd : ∀ u : SpaceTime n, |ψ u| ≤ max Mψ 0 := fun u => by
        by_cases hu : u ∈ tsupport ψ
        · have h1 := hMψ u hu; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hu, abs_zero]; exact le_max_right _ _
      have hint1 : Integrable (fun u : SpaceTime n => ρ_eps n ε u * ψ (z - u)) volume := by
        refine (hρ_int.const_mul (max Mψ 0)).mono'
          ((ρ_eps_contDiff.continuous.mul (hψ_cont.comp (continuous_const.sub continuous_id :
            Continuous (fun u : SpaceTime n => z - u)))).aestronglyMeasurable)
          (ae_of_all _ fun u => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ_eps_nonneg hε_pos u), mul_comm (ρ_eps n ε u)]
        exact mul_le_mul_of_nonneg_right (hψ_bd _) (ρ_eps_nonneg hε_pos u)
      have hint2 : Integrable (fun u : SpaceTime n => ρ_eps n ε u * ψ z) volume := hρ_int.mul_const _
      have hconst : (∫ u : SpaceTime n, ρ_eps n ε u * ψ z) = ψ z := by
        rw [integral_mul_const, integral_ρ_eps_eq_one hε_pos, one_mul]
      have hsub2 := (integral_sub hint1 hint2).symm
      rw [hconst] at hsub2
      rw [hsub2]
      refine integral_congr_ae (ae_of_all _ fun u => by ring)
    rw [hsub_eq]
    have hρ_int : Integrable (ρ_eps n ε) volume := by
      have hsupp_ρ : HasCompactSupport (ρ_eps n ε) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : SpaceTime n) (((n : ℝ) + 1) * ε)) ?_
        intro u hu; rw [Function.mem_support] at hu
        have ⟨h1, h2⟩ := ρ_eps_norm_le_of_ne_zero hε_pos hu
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
          (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      exact ρ_eps_contDiff.continuous.integrable_of_hasCompactSupport hsupp_ρ
    calc
      |∫ u : SpaceTime n, ρ_eps n ε u * (ψ (z - u) - ψ z)|
        ≤ ∫ u : SpaceTime n, |ρ_eps n ε u * (ψ (z - u) - ψ z)| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u : SpaceTime n => ρ_eps n ε u * (ψ (z - u) - ψ z))
      _ ≤ ∫ u : SpaceTime n, ρ_eps n ε u * τ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hρ_int.mul_const τ)
            (ae_of_all _ fun u => ?_)
          by_cases hρ : ρ_eps n ε u = 0
          · simp [hρ]
          · dsimp only
            rw [abs_mul, abs_of_nonneg (ρ_eps_nonneg hε_pos u)]
            have ⟨ht, hx⟩ := ρ_eps_norm_le_of_ne_zero hε_pos hρ
            have hu_lt : dist (z - u) z < γ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Prod.norm_def]
              have hle : max ‖u.1‖ ‖u.2‖ ≤ ((n : ℝ) + 1) * ε :=
                max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
              linarith
            have hdiff_lt := hγ hu_lt
            rw [Real.dist_eq] at hdiff_lt
            exact mul_le_mul_of_nonneg_left hdiff_lt.le (ρ_eps_nonneg hε_pos u)
      _ = τ := by rw [integral_mul_const, integral_ρ_eps_eq_one hε_pos, one_mul]
  have h2_lp : MemLp (fun z : SpaceTime n => mollify n ε ψ z - ψ z) 2 volume :=
    (mollify_L2_le hε_pos hψ_lp).1.sub hψ_lp
  have h2_le : (∫ z : SpaceTime n, (mollify n ε ψ z - ψ z) ^ 2) ≤ η ^ 2 := by
    have hpt : ∀ z : SpaceTime n, (mollify n ε ψ z - ψ z) ^ 2 ≤ B.indicator (fun _ => τ ^ 2) z := by
      intro z
      by_cases hz : z ∈ B
      · simp only [Set.indicator_of_mem hz]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hψ_diff_bd z) 2
      · simp only [Set.indicator_of_notMem hz, hψ_diff_zero z hz, sq, mul_zero, le_refl]
    have hint_ind : Integrable (B.indicator (fun _ : SpaceTime n => τ ^ 2)) volume :=
      integrable_indicator_iff hB_comp.measurableSet |>.mpr (integrableOn_const hB_fin.ne)
    have hint_lhs : Integrable (fun z : SpaceTime n => (mollify n ε ψ z - ψ z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq h2_lp.aestronglyMeasurable).mp h2_lp
    have hle := integral_mono hint_lhs hint_ind hpt
    rw [MeasureTheory.integral_indicator_const _ hB_comp.measurableSet, smul_eq_mul] at hle
    have hτ_sq : volume.real B * τ ^ 2 ≤ η ^ 2 := by
      dsimp only [τ]
      have hpos : (0 : ℝ) < volume.real B + 1 := by linarith [MeasureTheory.measureReal_nonneg (μ := volume) (s := B)]
      rw [div_pow, Real.sq_sqrt hpos.le]
      rw [mul_div_assoc', div_le_iff₀ hpos]
      nlinarith [sq_nonneg η]
    exact hle.trans hτ_sq
  -- Combine all 3 terms
  have h_lhs_lp : MemLp (fun z : SpaceTime n => mollify n ε w z - w z) 2 volume :=
    (mollify_L2_le hε_pos hw_lp).1.sub hw_lp
  have hint_lhs : Integrable (fun z : SpaceTime n => (mollify n ε w z - w z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq h_lhs_lp.aestronglyMeasurable).mp h_lhs_lp
  have hint1 : Integrable (fun z : SpaceTime n => (mollify n ε (w - ψ) z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq h1_lp.aestronglyMeasurable).mp h1_lp
  have hint2 : Integrable (fun z : SpaceTime n => (mollify n ε ψ z - ψ z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq h2_lp.aestronglyMeasurable).mp h2_lp
  have hint3 : Integrable (fun z : SpaceTime n => (ψ z - w z) ^ 2) volume := by
    have h3_lp : MemLp (fun z : SpaceTime n => ψ z - w z) 2 volume := hψ_lp.sub hw_lp
    exact (memLp_two_iff_integrable_sq h3_lp.aestronglyMeasurable).mp h3_lp
  have hpt3 : ∀ z : SpaceTime n,
      (mollify n ε w z - w z) ^ 2 ≤
        3 * ((mollify n ε (w - ψ) z) ^ 2 + (mollify n ε ψ z - ψ z) ^ 2 + (ψ z - w z) ^ 2) := by
    intro z; rw [hlin z]
    nlinarith [sq_nonneg (mollify n ε (w - ψ) z - (mollify n ε ψ z - ψ z)),
               sq_nonneg (mollify n ε (w - ψ) z - (ψ z - w z)),
               sq_nonneg ((mollify n ε ψ z - ψ z) - (ψ z - w z))]
  have hint12 : Integrable (fun z : SpaceTime n => (mollify n ε (w - ψ) z) ^ 2 + (mollify n ε ψ z - ψ z) ^ 2) volume :=
    hint1.add hint2
  have hint123 : Integrable (fun z : SpaceTime n =>
      3 * ((mollify n ε (w - ψ) z) ^ 2 + (mollify n ε ψ z - ψ z) ^ 2 + (ψ z - w z) ^ 2)) volume :=
    (hint12.add hint3).const_mul 3
  have hle3 := integral_mono hint_lhs hint123 hpt3
  rw [integral_const_mul, integral_add hint12 hint3, integral_add hint1 hint2] at hle3
  have h3_eq : (∫ z : SpaceTime n, (ψ z - w z) ^ 2) = ∫ z : SpaceTime n, (w z - ψ z) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [h3_eq] at hle3
  have hsum : 3 * ((∫ z, (mollify n ε (w - ψ) z) ^ 2) + (∫ z, (mollify n ε ψ z - ψ z) ^ 2) +
      (∫ z, (w z - ψ z) ^ 2)) ≤ 9 * η ^ 2 := by
    have h1_le' : (∫ z : SpaceTime n, (mollify n ε (w - ψ) z) ^ 2) ≤ η ^ 2 :=
      h1_le.trans hdiff_sq
    linarith
  have h9 : 9 * η ^ 2 = δ / 2 := by
    dsimp only [η]
    rw [div_pow, Real.sq_sqrt (half_pos hδ).le]
    ring
  linarith [h9, hle3.trans hsum, hδ]

-- Section 7: Nested layers, coefficient bounds, smooth PDE identity, and Friedrichs commutator

lemma exists_compact_layer_between {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (V K' : Set E) (r : ℝ), IsOpen V ∧ IsCompact K' ∧ 0 < r ∧
      K ⊆ V ∧ V ⊆ K' ∧ K' ⊆ U ∧ ∀ x ∈ K', Metric.closedBall x r ⊆ U := by
  by_cases hne : K.Nonempty
  · have hrad : ∀ x ∈ K, ∃ rx : ℝ, 0 < rx ∧ Metric.closedBall x (2 * rx) ⊆ U := by
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      refine ⟨δ / 3, by linarith, fun y hy => hball ?_⟩
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      linarith
    choose rx hrx_pos hrx_sub using hrad
    have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (rx x.1 x.2) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx_pos x hx)⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (rx x.1 x.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hx_mem := hs hx₀
      simp only [Set.mem_iUnion] at hx_mem
      obtain ⟨a, ha, _⟩ := hx_mem
      exact ⟨a, ha⟩
    let V : Set E := ⋃ a ∈ s, Metric.ball a.1 (rx a.1 a.2)
    let K' : Set E := ⋃ a ∈ s, Metric.closedBall a.1 (rx a.1 a.2)
    let r : ℝ := s.inf' hs_ne (fun a => rx a.1 a.2)
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun a _ => hrx_pos a.1 a.2
    refine ⟨V, K', r, ?_, ?_, hr_pos, ?_, ?_, ?_, ?_⟩
    · exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
    · exact s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
    · intro x hx
      have h1 := hs hx
      simpa [V] using h1
    · intro x hx
      simp only [V, K', Set.mem_iUnion] at hx ⊢
      obtain ⟨a, ha, hball⟩ := hx
      exact ⟨a, ha, Metric.ball_subset_closedBall hball⟩
    · intro x hx
      simp only [K', Set.mem_iUnion] at hx
      obtain ⟨a, ha, hcb⟩ := hx
      refine hrx_sub a.1 a.2 ?_
      rw [Metric.mem_closedBall] at hcb ⊢
      linarith [hrx_pos a.1 a.2]
    · intro x hx y hy
      simp only [K', Set.mem_iUnion] at hx
      obtain ⟨a, ha, hcb⟩ := hx
      refine hrx_sub a.1 a.2 ?_
      rw [Metric.mem_closedBall] at hcb hy ⊢
      have hr_le : r ≤ rx a.1 a.2 := Finset.inf'_le (fun b : K => rx b.1 b.2) ha
      calc
        dist y a.1 ≤ dist y x + dist x a.1 := dist_triangle y x a.1
        _ ≤ r + rx a.1 a.2 := add_le_add hy hcb
        _ ≤ 2 * rx a.1 a.2 := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, ∅, 1, isOpen_empty, isCompact_empty, zero_lt_one,
      Set.Subset.refl _, Set.Subset.refl _, Set.empty_subset _, fun _ hx => False.elim hx⟩

lemma elliptic_entry_bound {n : ℕ} {ell : ℝ} (hell : 0 < ell)
    {M : Fin n → Fin n → ℝ}
    (hsym : ∀ i j, M i j = M j i)
    (hell_lo : ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, M i j * ξ i * ξ j)
    (hell_hi : ∀ ξ : Fin n → ℝ, (∑ i, ∑ j, M i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i) ^ 2))
    (i j : Fin n) : |M i j| ≤ ell⁻¹ := by
  have hdiag : ∀ k : Fin n, ell ≤ M k k ∧ M k k ≤ ell⁻¹ := by
    intro k
    let ξ : Fin n → ℝ := fun m => if m = k then 1 else 0
    have hsum_sq : (∑ m : Fin n, (ξ m) ^ 2) = 1 := by
      rw [Finset.sum_eq_single k]
      · simp [ξ]
      · intro m _ hm; simp [ξ, hm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hq : (∑ a : Fin n, ∑ b : Fin n, M a b * ξ a * ξ b) = M k k := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp [ξ]
        · intro b _ hb; simp [ξ, hb]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => by simp [ξ, ha]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hlo := hell_lo ξ
    have hhi := hell_hi ξ
    rw [hsum_sq, hq, mul_one] at hlo hhi
    exact ⟨hlo, hhi⟩
  by_cases hij : i = j
  · subst hij
    have ⟨hlo, hhi⟩ := hdiag i
    rw [abs_of_nonneg (hell.le.trans hlo)]
    exact hhi
  · let ξp : Fin n → ℝ := fun m => (if m = i then 1 else 0) + (if m = j then 1 else 0)
    let ξm : Fin n → ℝ := fun m => (if m = i then 1 else 0) - (if m = j then 1 else 0)
    have hsq_p : (∑ m : Fin n, (ξp m) ^ 2) = 2 := by
      have h1 : ∑ m : Fin n, (ξp m) ^ 2 = (ξp i) ^ 2 + (ξp j) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_eq_single j]
        · intro m hm hmj
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp [ξp, hmi, hmj]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) h
      rw [h1]; simp [ξp, hij, Ne.symm hij]; norm_num
    have hsq_m : (∑ m : Fin n, (ξm m) ^ 2) = 2 := by
      have h1 : ∑ m : Fin n, (ξm m) ^ 2 = (ξm i) ^ 2 + (ξm j) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        rw [Finset.sum_eq_single j]
        · intro m hm hmj
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp [ξm, hmi, hmj]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) h
      rw [h1]; simp [ξm, hij, Ne.symm hij]; norm_num
    have hquad_eval : ∀ (α β : ℝ),
        let ξ : Fin n → ℝ := fun m => (if m = i then α else 0) + (if m = j then β else 0)
        (∑ a : Fin n, ∑ b : Fin n, M a b * ξ a * ξ b) =
          α ^ 2 * M i i + 2 * α * β * M i j + β ^ 2 * M j j := by
      intro α β ξ
      have hinner : ∀ a : Fin n, (∑ b : Fin n, M a b * ξ a * ξ b) =
          M a i * ξ a * α + M a j * ξ a * β := by
        intro a
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have h2 : ∑ b ∈ Finset.univ.erase i, M a b * ξ a * ξ b = M a j * ξ a * β := by
          rw [Finset.sum_eq_single j]
          · simp [ξ, Ne.symm hij]
          · intro b hb hbj
            have hbi : b ≠ i := (Finset.mem_erase.mp hb).1
            simp [ξ, hbi, hbj]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) h
        rw [h2]; simp [ξ, hij]
      simp_rw [hinner]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h3 : ∑ a ∈ Finset.univ.erase i, (M a i * ξ a * α + M a j * ξ a * β) =
          M j i * β * α + M j j * β * β := by
        rw [Finset.sum_eq_single j]
        · simp [ξ, Ne.symm hij]
        · intro a ha haj
          have hai : a ≠ i := (Finset.mem_erase.mp ha).1
          simp [ξ, hai, haj]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) h
      rw [h3]
      have hξi : ξ i = α := by simp [ξ, hij]
      rw [hξi, hsym j i]
      ring
    have hqp : (∑ a : Fin n, ∑ b : Fin n, M a b * ξp a * ξp b) = M i i + 2 * M i j + M j j := by
      have := hquad_eval 1 1
      simpa [ξp] using this
    have hqm : (∑ a : Fin n, ∑ b : Fin n, M a b * ξm a * ξm b) = M i i - 2 * M i j + M j j := by
      have h1 := hquad_eval 1 (-1)
      have hξm_eq : ξm = fun m => (if m = i then (1 : ℝ) else 0) + (if m = j then (-1 : ℝ) else 0) := by
        funext m; simp [ξm, sub_eq_add_neg]; split_ifs <;> ring
      rw [hξm_eq]
      linarith [h1]
    have hp_lo := hell_lo ξp; have hp_hi := hell_hi ξp
    have hm_lo := hell_lo ξm; have hm_hi := hell_hi ξm
    rw [hsq_p, hqp] at hp_lo hp_hi
    rw [hsq_m, hqm] at hm_lo hm_hi
    rw [abs_le]
    constructor <;> linarith

noncomputable def dSpaceA {n : ℕ} (k : Fin n) (F : Space n → ℝ) (x : Space n) : ℝ :=
  deriv (fun s : ℝ => F (x + s • EuclideanSpace.single k 1)) 0

lemma fderiv_eq_dSpaceA {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {x : Space n} (hx : x ∈ Ω) (k : Fin n) :
    fderiv ℝ F x (EuclideanSpace.single k 1) = dSpaceA k F x := by
  have hdiff : DifferentiableAt ℝ F x :=
    (hF.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by decide)
  have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add x
  have hcomp : HasDerivAt (fun s : ℝ => F (x + s • EuclideanSpace.single k 1))
      (fderiv ℝ F x (EuclideanSpace.single k 1)) 0 := by
    have hfx : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    have hc := hfx.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using hc
  exact hcomp.deriv.symm

lemma continuousOn_dSpaceA {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) (k : Fin n) :
    ContinuousOn (dSpaceA k F) Ω := by
  have h1 : ContinuousOn (fderiv ℝ F) Ω := by
    have hfd : ContinuousOn (fderivWithin ℝ F Ω) Ω :=
      hF.continuousOn_fderivWithin hΩ.uniqueDiffOn (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    exact hfd.congr fun x hx => (fderivWithin_of_isOpen hΩ hx).symm
  have h2 : ContinuousOn (fun x : Space n => fderiv ℝ F x (EuclideanSpace.single k (1 : ℝ))) Ω :=
    h1.clm_apply (continuousOn_const : ContinuousOn (fun _ : Space n => EuclideanSpace.single k (1 : ℝ)) Ω)
  exact h2.congr fun x hx => (fderiv_eq_dSpaceA hΩ hF hx k).symm

lemma norm_fderiv_le_sum_dSpaceA {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {F : Space n → ℝ} (hF : ContDiffOn ℝ ∞ F Ω) {x : Space n} (hx : x ∈ Ω) :
    ‖fderiv ℝ F x‖ ≤ ∑ k : Fin n, |dSpaceA k F x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ k : Fin n, (v k) • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    change v j = EuclideanSpace.proj (𝕜 := ℝ) j (∑ k : Fin n, (v k) • EuclideanSpace.single k (1 : ℝ))
    rw [map_sum]
    simp [PiLp.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, fderiv_eq_dSpaceA hΩ hF hx]
  calc
    ‖∑ k : Fin n, v k * dSpaceA k F x‖
      ≤ ∑ k : Fin n, ‖v k * dSpaceA k F x‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, |v k| * |dSpaceA k F x| := by simp [Real.norm_eq_abs, abs_mul]
    _ ≤ ∑ k : Fin n, ‖v‖ * |dSpaceA k F x| := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk : |v k| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
        exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
    _ = (∑ k : Fin n, |dSpaceA k F x|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

lemma exists_coeff_deriv_bound {n : ℕ} {Ω K : Set (Space n)} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {A : Space n → Fin n → Fin n → ℝ}
    (hA_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω) :
    ∃ M_A : ℝ, 0 ≤ M_A ∧
      ∀ x ∈ K, ∀ i j k : Fin n, |dSpaceA k (fun y => A y i j) x| ≤ M_A := by
  have h1 : ∀ p : Fin n × Fin n × Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ K, |dSpaceA p.2.2 (fun y => A y p.1 p.2.1) x| ≤ M := by
    intro ⟨i, j, k⟩
    have hc : ContinuousOn (dSpaceA k (fun y => A y i j)) K :=
      (continuousOn_dSpaceA hΩ (hA_smooth i j) k).mono hKΩ
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
    have hbx := hM x hx; rw [Real.norm_eq_abs] at hbx
    exact hbx.trans (le_max_left _ _)
  choose M hM0 hM using h1
  refine ⟨∑ p : Fin n × Fin n × Fin n, M p, Finset.sum_nonneg fun p _ => hM0 p, fun x hx i j k => ?_⟩
  exact (hM (i, j, k) x hx).trans
    (Finset.single_le_sum (fun p _ => hM0 p) (Finset.mem_univ (i, j, k)))

lemma coeff_mvt_on_closedBall {n : ℕ} {Ω K : Set (Space n)} (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {A : Space n → Fin n → Fin n → ℝ}
    (hA_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    {M_A : ℝ} (hM_A : ∀ x ∈ K, ∀ i j k : Fin n, |dSpaceA k (fun y => A y i j) x| ≤ M_A)
    {x y : Space n} {r : ℝ} (hr : 0 ≤ r)
    (hcb : Metric.closedBall x r ⊆ K) (hy : y ∈ Metric.closedBall x r) (i j : Fin n) :
    |A y i j - A x i j| ≤ (n : ℝ) * M_A * ‖y - x‖ := by
  have hdiff : ∀ w ∈ Metric.closedBall x r, DifferentiableAt ℝ (fun z => A z i j) w := fun w hw =>
    ((hA_smooth i j).contDiffAt (hΩ.mem_nhds (hKΩ (hcb hw)))).differentiableAt (by decide)
  have hbd : ∀ w ∈ Metric.closedBall x r, ‖fderiv ℝ (fun z => A z i j) w‖ ≤ (n : ℝ) * M_A := by
    intro w hw
    calc
      ‖fderiv ℝ (fun z => A z i j) w‖
        ≤ ∑ k : Fin n, |dSpaceA k (fun z => A z i j) w| :=
          norm_fderiv_le_sum_dSpaceA hΩ (hA_smooth i j) (hKΩ (hcb hw))
      _ ≤ ∑ _k : Fin n, M_A := Finset.sum_le_sum fun k _ => hM_A w (hcb hw) i j k
      _ = (n : ℝ) * M_A := by simp
  have hres := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (convex_closedBall x r) (Metric.mem_closedBall_self hr) hy
  simpa [Real.norm_eq_abs] using hres

lemma mollify_eq_integral_on {n : ℕ} {K w : SpaceTime n → ℝ} {S : Set (SpaceTime n)}
    {z : SpaceTime n} (hS : MeasurableSet S)
    (hsupp : ∀ y : SpaceTime n, K (z - y) ≠ 0 → y ∈ S) :
    conv K (S.indicator w) z = ∫ y in S, K (z - y) * w y := by
  unfold conv
  rw [← MeasureTheory.integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ S
  · simp [Set.indicator_of_mem hy]
  · have hK0 : K (z - y) = 0 := by
      by_contra hne; exact hy (hsupp y hne)
    simp [Set.indicator_of_notMem hy, hK0]

lemma conv_indicator_congr {n : ℕ} {K w : SpaceTime n → ℝ} {S T : Set (SpaceTime n)}
    {z : SpaceTime n} (hST : S ⊆ T)
    (hsupp : ∀ y : SpaceTime n, K (z - y) ≠ 0 → y ∈ S) :
    conv K (T.indicator w) z = conv K (S.indicator w) z := by
  unfold conv
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ S
  · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hST hy)]
  · have hK0 : K (z - y) = 0 := by by_contra hne; exact hy (hsupp y hne)
    simp [hK0]

lemma isTest_ρ_eps_shift {n : ℕ} {Q : Set (SpaceTime n)} {ε : ℝ} {z : SpaceTime n}
    (hε : 0 < ε) (hsub : tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q) :
    OMA.S_mo_436545.IsTest Q (fun y : SpaceTime n => ρ_eps n ε (z - y)) := by
  refine ⟨ρ_eps_contDiff.comp (contDiff_const.sub contDiff_id), ?_, hsub⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall z (((n : ℝ) + 1) * ε)) ?_
  intro y hy
  rw [Function.mem_support] at hy
  have ⟨h1, h2⟩ := ρ_eps_norm_le_of_ne_zero hε hy
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, Prod.norm_def]
  exact max_le (by rw [Real.norm_eq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

lemma fderiv_ρ_eps_shift_time {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (z y : SpaceTime n) :
    fderiv ℝ (fun w : SpaceTime n => ρ_eps n ε (z - w)) y (OMA.S_mo_436545.timeDirection n) =
      -dTime_ρ n ε (z - y) := by
  have hcd : ContDiff ℝ ∞ (fun w : SpaceTime n => ρ_eps n ε (z - w)) :=
    ρ_eps_contDiff.comp (contDiff_const.sub contDiff_id)
  rw [fderiv_timeDirection_eq_dTime (hcd.differentiable (by decide) y)]
  unfold dTime
  have h1 := ρ_eps_hasDerivAt_time hε (z - y)
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have h1' : HasDerivAt (fun s : ℝ => ρ_eps n ε ((z - y).1 + s, (z - y).2))
      (dTime_ρ n ε (z - y)) (-0) := by simpa using h1
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ => ρ_eps n ε ((z - y).1 + s, (z - y).2))
    (h := fun s : ℝ => -s) (0 : ℝ) h1' hneg
  have hcongr : HasDerivAt (fun s : ℝ => ρ_eps n ε (z - (y.1 + s, y.2)))
      (-dTime_ρ n ε (z - y)) 0 := by
    have hmul : dTime_ρ n ε (z - y) * (-1) = -dTime_ρ n ε (z - y) := by ring
    rw [hmul] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    congr 1; ext
    · dsimp only [Prod.fst_sub]; ring
    · rfl
  exact hcongr.deriv

lemma fderiv_ρ_eps_shift_space {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (z y : SpaceTime n) :
    fderiv ℝ (fun w : SpaceTime n => ρ_eps n ε (z - w)) y (OMA.S_mo_436545.spatialDirection i) =
      -dSpace_ρ n ε i (z - y) := by
  have hcd : ContDiff ℝ ∞ (fun w : SpaceTime n => ρ_eps n ε (z - w)) :=
    ρ_eps_contDiff.comp (contDiff_const.sub contDiff_id)
  rw [fderiv_spatialDirection_eq_dSpace i (hcd.differentiable (by decide) y)]
  unfold dSpace
  have h1 := ρ_eps_hasDerivAt_space hε i (z - y)
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  have h1' : HasDerivAt (fun s : ℝ => ρ_eps n ε ((z - y).1, (z - y).2 + s • EuclideanSpace.single i 1))
      (dSpace_ρ n ε i (z - y)) (-0) := by simpa using h1
  have hcomp := HasDerivAt.comp
    (h₂ := fun s : ℝ => ρ_eps n ε ((z - y).1, (z - y).2 + s • EuclideanSpace.single i 1))
    (h := fun s : ℝ => -s) (0 : ℝ) h1' hneg
  have hcongr : HasDerivAt (fun s : ℝ => ρ_eps n ε (z - (y.1, y.2 + s • EuclideanSpace.single i 1)))
      (-dSpace_ρ n ε i (z - y)) 0 := by
    have hmul : dSpace_ρ n ε i (z - y) * (-1) = -dSpace_ρ n ε i (z - y) := by ring
    rw [hmul] at hcomp
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    congr 1; ext
    · rfl
    · dsimp only [Prod.snd_sub]
      simp [neg_smul]; abel
  exact hcongr.deriv

lemma tsupport_dSpace_ρ_shift_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin n) (z : SpaceTime n) :
    tsupport (fun y : SpaceTime n => dSpace_ρ n ε i (z - y)) ⊆
      tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  have hopen : IsOpen (tsupport (fun w : SpaceTime n => ρ_eps n ε (z - w)))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have hcont : Continuous (fun s : ℝ => (y.1, y.2 + s • EuclideanSpace.single i (1 : ℝ))) :=
    continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (y.1, y.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = y := by ext <;> simp
  have hev : (fun s : ℝ => ρ_eps n ε (z - (y.1, y.2 + s • EuclideanSpace.single i 1))) =ᶠ[nhds (0 : ℝ)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
    exact image_eq_zero_of_notMem_tsupport (f := fun w : SpaceTime n => ρ_eps n ε (z - w)) (Set.mem_preimage.mp hs)
  have hd : dSpace i (fun w : SpaceTime n => ρ_eps n ε (z - w)) y = 0 := by
    unfold dSpace; rw [hev.deriv_eq]; simp
  have hcd : ContDiff ℝ ∞ (fun w : SpaceTime n => ρ_eps n ε (z - w)) :=
    ρ_eps_contDiff.comp (contDiff_const.sub contDiff_id)
  have hfd := fderiv_spatialDirection_eq_dSpace i (hcd.differentiable (by decide) y)
  rw [fderiv_ρ_eps_shift_space hε.ne' i z y] at hfd
  exact hy (by linarith)

lemma tsupport_dTime_ρ_shift_subset {n : ℕ} {ε : ℝ} (hε : 0 < ε) (z : SpaceTime n) :
    tsupport (fun y : SpaceTime n => dTime_ρ n ε (z - y)) ⊆
      tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hnot
  have hopen : IsOpen (tsupport (fun w : SpaceTime n => ρ_eps n ε (z - w)))ᶜ :=
    (isClosed_tsupport _).isOpen_compl
  have hcont : Continuous (fun s : ℝ => (y.1 + s, y.2)) :=
    (continuous_const.add continuous_id).prodMk continuous_const
  have h0 : (y.1 + (0 : ℝ), y.2) = y := by ext <;> simp
  have hev : (fun s : ℝ => ρ_eps n ε (z - (y.1 + s, y.2))) =ᶠ[nhds (0 : ℝ)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
    exact image_eq_zero_of_notMem_tsupport (f := fun w : SpaceTime n => ρ_eps n ε (z - w)) (Set.mem_preimage.mp hs)
  have hd : dTime (fun w : SpaceTime n => ρ_eps n ε (z - w)) y = 0 := by
    unfold dTime; rw [hev.deriv_eq]; simp
  have hcd : ContDiff ℝ ∞ (fun w : SpaceTime n => ρ_eps n ε (z - w)) :=
    ρ_eps_contDiff.comp (contDiff_const.sub contDiff_id)
  have hfd := fderiv_timeDirection_eq_dTime (hcd.differentiable (by decide) y)
  rw [fderiv_ρ_eps_shift_time hε.ne' z y] at hfd
  exact hy (by linarith)

lemma mollify_weakDeriv_space {n : ℕ} {Q : Set (SpaceTime n)} {u g : SpaceTime n → ℝ}
    {ε : ℝ} {z : SpaceTime n} (i : Fin n)
    (hQ : MeasurableSet Q) (hε : 0 < ε)
    (hu_int : Integrable (Q.indicator u) volume)
    (hwd : OMA.S_mo_436545.WeakDerivative Q (OMA.S_mo_436545.spatialDirection i) u g)
    (hsub : tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q) :
    dSpace i (mollify n ε (Q.indicator u)) z = mollify n ε (Q.indicator g) z := by
  rw [dSpace_mollify_eq hε hu_int i z]
  have h1 := mollify_eq_integral_on (K := dSpace_ρ n ε i) (w := u) hQ (fun y hy =>
    hsub (tsupport_dSpace_ρ_shift_subset hε i z (subset_tsupport _ hy)))
  have h2 := mollify_eq_integral_on (K := ρ_eps n ε) (w := g) hQ (fun y hy =>
    hsub (subset_tsupport _ hy))
  unfold mollify
  rw [h1, h2]
  have hw := hwd (fun y : SpaceTime n => ρ_eps n ε (z - y)) (isTest_ρ_eps_shift hε hsub)
  simp_rw [fderiv_ρ_eps_shift_space hε.ne' i z] at hw
  have hrhs : (-(∫ y in Q, u y * -dSpace_ρ n ε i (z - y))) = ∫ y in Q, dSpace_ρ n ε i (z - y) * u y := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  have hlhs : (∫ y in Q, g y * ρ_eps n ε (z - y)) = ∫ y in Q, ρ_eps n ε (z - y) * g y :=
    integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hrhs, hlhs] at hw
  exact hw.symm

lemma mollify_pde {n : ℕ} {Q Q₅ : Set (SpaceTime n)}
    {A : Space n → Fin n → Fin n → ℝ} {u f : SpaceTime n → ℝ} {g : Fin n → SpaceTime n → ℝ}
    {ε : ℝ} {z : SpaceTime n}
    (hQ : MeasurableSet Q) (hQ₅ : MeasurableSet Q₅) (hQ₅Q : Q₅ ⊆ Q) (hε : 0 < ε)
    (hu_int : Integrable (Q.indicator u) volume)
    (hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume)
    (hsol : OMA.S_mo_436545.IsSolution Q A u f g)
    (hsub : tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₅) :
    dTime (mollify n ε (Q.indicator u)) z -
      ∑ i : Fin n, dSpace i (mollify n ε (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y))) z =
      mollify n ε (Q.indicator f) z := by
  let F₀ : Fin n → SpaceTime n → ℝ := fun i =>
    Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)
  have hsubQ : tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q := hsub.trans hQ₅Q
  rw [dTime_mollify_eq hε hu_int z]
  simp_rw [dSpace_mollify_eq hε (hF_int _)]
  have ht := mollify_eq_integral_on (K := dTime_ρ n ε) (w := u) hQ (fun y hy =>
    hsubQ (tsupport_dTime_ρ_shift_subset hε z (subset_tsupport _ hy)))
  have hf := mollify_eq_integral_on (K := ρ_eps n ε) (w := f) hQ (fun y hy =>
    hsubQ (subset_tsupport _ hy))
  have hF_eq : ∀ i : Fin n,
      conv (dSpace_ρ n ε i) (F₀ i) z = ∫ y in Q, dSpace_ρ n ε i (z - y) * (∑ j, A y.2 i j * g j y) := by
    intro i
    have h1 := mollify_eq_integral_on (K := dSpace_ρ n ε i)
      (w := fun y : SpaceTime n => ∑ j, A y.2 i j * g j y) hQ₅
      (fun y hy => hsub (tsupport_dSpace_ρ_shift_subset hε i z (subset_tsupport _ hy)))
    rw [h1, ← MeasureTheory.integral_indicator hQ₅, ← MeasureTheory.integral_indicator hQ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Q₅
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hQ₅Q hy)]
    · have h0 : dSpace_ρ n ε i (z - y) = 0 := by
        by_contra hne
        exact hy (hsub (tsupport_dSpace_ρ_shift_subset hε i z (subset_tsupport _ hne)))
      by_cases hyQ : y ∈ Q
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hyQ, h0, zero_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyQ]
  change conv (dTime_ρ n ε) (Q.indicator u) z - ∑ i : Fin n, conv (dSpace_ρ n ε i) (F₀ i) z =
    conv (ρ_eps n ε) (Q.indicator f) z
  rw [ht, hf]
  simp_rw [hF_eq]
  have htest := hsol (fun y : SpaceTime n => ρ_eps n ε (z - y)) (isTest_ρ_eps_shift hε hsubQ)
  simp_rw [fderiv_ρ_eps_shift_time hε.ne' z, fderiv_ρ_eps_shift_space hε.ne' _ z] at htest
  have hrhs : (∫ y in Q, f y * ρ_eps n ε (z - y)) = ∫ y in Q, ρ_eps n ε (z - y) * f y :=
    integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hrhs] at htest
  rw [← htest]
  -- Split the integral on the RHS into time term minus sum of space terms
  have hint_t : IntegrableOn (fun y : SpaceTime n => dTime_ρ n ε (z - y) * u y) Q volume := by
    obtain ⟨M, _, hM⟩ := dTime_ρ_exists_bound (n := n) hε
    have hu_on : IntegrableOn u Q volume := (integrable_indicator_iff hQ).mp hu_int
    refine (hu_on.abs.const_mul M).mono'
      (((dTime_ρ_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hu_on.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hint_s : ∀ i : Fin n,
      IntegrableOn (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (∑ j, A y.2 i j * g j y)) Q volume := by
    intro i
    obtain ⟨M, _, hM⟩ := dSpace_ρ_exists_bound (n := n) hε i
    have hF_on : Integrable (F₀ i) volume := hF_int i
    have hcongr_fn : (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (∑ j, A y.2 i j * g j y)) =ᵐ[volume.restrict Q]
        (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * F₀ i y) := by
      refine ae_of_all _ fun y => ?_
      by_cases hy : y ∈ Q₅
      · simp [F₀, Set.indicator_of_mem hy]
      · have h0 : dSpace_ρ n ε i (z - y) = 0 := by
          by_contra hne
          exact hy (hsub (tsupport_dSpace_ρ_shift_subset hε i z (subset_tsupport _ hne)))
        simp [h0]
    refine Integrable.congr ?_ hcongr_fn.symm
    refine ((hF_on.integrableOn (s := Q)).abs.const_mul M).mono'
      (((dSpace_ρ_continuous i |>.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        (hF_on.integrableOn (s := Q)).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  rw [← MeasureTheory.integral_finset_sum Finset.univ (fun i _ => hint_s i),
      ← integral_sub hint_t (integrable_finset_sum Finset.univ (fun i _ => hint_s i))]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, A y.2 i j * g j y * -dSpace_ρ n ε i (z - y)) =
      -(∑ i : Fin n, dSpace_ρ n ε i (z - y) * (∑ j : Fin n, A y.2 i j * g j y)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp only
  rw [hsum_eq]; ring

lemma friedrichs_commutator_bound {n : ℕ}
    {Ω U₂ U₃ K₃ : Set (Space n)} {I₂ I₃ : Set ℝ} {Q Q₃ Q₅ : Set (SpaceTime n)}
    {A : Space n → Fin n → Fin n → ℝ} {g : Fin n → SpaceTime n → ℝ}
    {M_A r ε : ℝ}
    (hΩ : IsOpen Ω) (hI₂ : IsOpen I₂) (hU₂ : IsOpen U₂) (hK₃Ω : K₃ ⊆ Ω) (hU₃K₃ : U₃ ⊆ K₃)
    (hQ₃_eq : Q₃ = I₃ ×ˢ U₃) (hQ₂_sub_Q₃ : I₂ ×ˢ U₂ ⊆ Q₃)
    (hQ₃_meas : MeasurableSet Q₃) (hQ₃Q₅ : Q₃ ⊆ Q₅) (hQ₅Q : Q₅ ⊆ Q)
    (hr : 0 < r) (hε : 0 < ε) (hε_r : (n : ℝ) * (ε / 2) ≤ r)
    (hcb : ∀ x ∈ U₂, Metric.closedBall x r ⊆ U₃)
    (hbuf : ∀ z ∈ I₂ ×ˢ U₂, ∀ y : SpaceTime n,
      (ρ_eps n ε (z - y) ≠ 0 ∨ ∃ i : Fin n, dSpace_ρ n ε i (z - y) ≠ 0) → y ∈ Q₃)
    (hA_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hM_A0 : 0 ≤ M_A)
    (hM_A : ∀ x ∈ K₃, ∀ i j k : Fin n, |dSpaceA k (fun y => A y i j) x| ≤ M_A)
    (hg_lp : ∀ j : Fin n, MemLp (Q.indicator (g j)) 2 volume)
    (hg_int : ∀ j : Fin n, Integrable (Q.indicator (g j)) volume)
    (hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume)
    (i : Fin n) :
    let F₀ : SpaceTime n → ℝ := Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)
    let R_i : SpaceTime n → ℝ := fun z =>
      mollify n ε F₀ z - ∑ j : Fin n, A z.2 i j * mollify n ε (Q.indicator (g j)) z
    let dR_i : SpaceTime n → ℝ := fun z =>
      dSpace i (mollify n ε F₀) z -
        ∑ j : Fin n, (dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q.indicator (g j)) z +
          A z.2 i j * dSpace i (mollify n ε (Q.indicator (g j))) z)
    (∀ z ∈ I₂ ×ˢ U₂,
      HasDerivAt (fun s : ℝ => R_i (z.1, z.2 + s • EuclideanSpace.single i 1)) (dR_i z) 0) ∧
    IntegrableOn (fun z : SpaceTime n => (dR_i z) ^ 2) (I₂ ×ˢ U₂) volume ∧
    (∫ z in I₂ ×ˢ U₂, (dR_i z) ^ 2) ≤
      (2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)) *
        ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
  intro F₀ R_i dR_i
  have hderiv : ∀ z ∈ I₂ ×ˢ U₂,
      HasDerivAt (fun s : ℝ => R_i (z.1, z.2 + s • EuclideanSpace.single i 1)) (dR_i z) 0 := by
    intro z hz
    have hF_d : HasDerivAt (fun s : ℝ => mollify n ε F₀ (z.1, z.2 + s • EuclideanSpace.single i 1))
        (dSpace i (mollify n ε F₀) z) 0 := by
      rw [dSpace_mollify_eq hε (hF_int i) i z]
      exact mollify_hasDerivAt_space hε (hF_int i) i z
    have hsum_d : HasDerivAt
        (fun s : ℝ => ∑ j : Fin n, A (z.2 + s • EuclideanSpace.single i 1) i j *
          mollify n ε (Q.indicator (g j)) (z.1, z.2 + s • EuclideanSpace.single i 1))
        (∑ j : Fin n, (dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q.indicator (g j)) z +
          A z.2 i j * dSpace i (mollify n ε (Q.indicator (g j))) z)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hA_d : HasDerivAt (fun s : ℝ => A (z.2 + s • EuclideanSpace.single i 1) i j)
          (dSpaceA i (fun x => A x i j) z.2) 0 := by
        have hzΩ : z.2 ∈ Ω := hK₃Ω (hU₃K₃ (hcb z.2 hz.2 (Metric.mem_closedBall_self hr.le)))
        have hdiff : DifferentiableAt ℝ (fun x => A x i j) z.2 :=
          ((hA_smooth i j).contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by decide)
        have hline : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z.2
        have hfx : HasFDerivAt (fun x => A x i j) (fderiv ℝ (fun x => A x i j) z.2)
            (z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
          simpa using hdiff.hasFDerivAt
        have hcomp := hfx.comp_hasDerivAt (0 : ℝ) hline
        rw [fderiv_eq_dSpaceA hΩ (hA_smooth i j) hzΩ i] at hcomp
        simpa [Function.comp_def] using hcomp
      have hg_d : HasDerivAt
          (fun s : ℝ => mollify n ε (Q.indicator (g j)) (z.1, z.2 + s • EuclideanSpace.single i 1))
          (dSpace i (mollify n ε (Q.indicator (g j))) z) 0 := by
        rw [dSpace_mollify_eq hε (hg_int j) i z]
        exact mollify_hasDerivAt_space hε (hg_int j) i z
      simpa [Pi.mul_def] using hA_d.mul hg_d
    exact hF_d.sub hsum_d
  refine ⟨hderiv, ?_⟩
  -- Pointwise bound on |dR_i z| for z ∈ I₂ ×ˢ U₂
  let K_F : SpaceTime n → ℝ := fun u => ((n : ℝ) ^ 2 * M_A * (ε / 2)) * |dSpace_ρ n ε i u|
  let G_abs : Fin n → SpaceTime n → ℝ := fun j y => |Q₃.indicator (g j) y|
  have hG_lp : ∀ j : Fin n, MemLp (G_abs j) 2 volume := by
    intro j
    have h1 : MemLp (Q₃.indicator (g j)) 2 volume := by
      have hsubQ : Q₃ ⊆ Q := hQ₃Q₅.trans hQ₅Q
      have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
        funext y; by_cases hy : y ∈ Q₃
        · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubQ hy)]
        · simp [Set.indicator_of_notMem hy]
      rw [hrew]
      exact (hg_lp j).indicator hQ₃_meas
    exact h1.abs
  have hKF_cont : Continuous K_F := continuous_const.mul (continuous_abs.comp (dSpace_ρ_continuous i))
  have hKF_c0 : 0 ≤ (n : ℝ) ^ 2 * M_A * (ε / 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hM_A0) (half_pos hε).le
  have hKF_int : Integrable K_F volume :=
    (integrable_abs_dSpace_ρ hε i).const_mul _
  have hKF_L1 : (∫ u : SpaceTime n, |K_F u|) ≤ (n : ℝ) ^ 2 * M_A * C_β1 / 2 := by
    have heq : (fun u : SpaceTime n => |K_F u|) = K_F := funext fun u =>
      abs_of_nonneg (mul_nonneg hKF_c0 (abs_nonneg _))
    rw [heq]
    dsimp only [K_F]
    rw [integral_const_mul, integral_abs_dSpace_ρ hε i]
    have hne : ε ≠ 0 := hε.ne'
    have hval : (n : ℝ) ^ 2 * M_A * (ε / 2) * (ε⁻¹ * C_β1) = (n : ℝ) ^ 2 * M_A * C_β1 / 2 := by field_simp
    rw [hval]
  have hpt_bd : ∀ z ∈ I₂ ×ˢ U₂,
      (dR_i z) ^ 2 ≤
        2 * (n : ℝ) *
          (∑ j : Fin n, (conv K_F (G_abs j) z) ^ 2 +
            ∑ j : Fin n, (M_A * mollify n ε (G_abs j) z) ^ 2) := by
    intro z hz
    have hF_rw : dSpace i (mollify n ε F₀) z =
        ∑ j : Fin n, ∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y) := by
      rw [dSpace_mollify_eq hε (hF_int i) i z]
      unfold conv
      have hterm_int : ∀ j : Fin n,
          Integrable (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) volume := by
        intro j
        obtain ⟨Md, _, hMd⟩ := dSpace_ρ_exists_bound (n := n) hε i
        have hA_cont_K₃ : ContinuousOn (fun x => A x i j) K₃ :=
          (hA_smooth i j).continuousOn.mono hK₃Ω
        obtain ⟨MA0, hMA0⟩ := (isCompact_closedBall z.2 r).exists_bound_of_continuousOn
          (hA_cont_K₃.mono (fun x hx => hU₃K₃ (hcb z.2 hz.2 hx)))
        have hgQ₃_int : Integrable (Q₃.indicator (g j)) volume := by
          have hsubQ : Q₃ ⊆ Q := hQ₃Q₅.trans hQ₅Q
          have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
            funext y; by_cases hy : y ∈ Q₃
            · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubQ hy)]
            · simp [Set.indicator_of_notMem hy]
          rw [hrew]; exact (hg_int j).indicator hQ₃_meas
        have hmeas : AEStronglyMeasurable
            (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) volume := by
          have hA_meas : AEStronglyMeasurable (fun y : SpaceTime n => Q₃.indicator (fun w : SpaceTime n => A w.2 i j) y) volume := by
            have hc : ContinuousOn (fun w : SpaceTime n => A w.2 i j) Q₃ :=
              (hA_smooth i j).continuousOn.comp continuousOn_snd (fun w hw =>
                hK₃Ω (hU₃K₃ (by rw [hQ₃_eq] at hw; exact hw.2)))
            exact (aestronglyMeasurable_indicator_iff hQ₃_meas).mpr (hc.aestronglyMeasurable hQ₃_meas)
          have hrew2 : (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) =
              fun y => dSpace_ρ n ε i (z - y) * (Q₃.indicator (fun w : SpaceTime n => A w.2 i j) y * Q₃.indicator (g j) y) := by
            funext y; by_cases hy : y ∈ Q₃ <;> simp [hy]
          rw [hrew2]
          exact ((dSpace_ρ_continuous i |>.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            (hA_meas.mul hgQ₃_int.aestronglyMeasurable)
        refine (hgQ₃_int.abs.const_mul (Md * max MA0 0)).mono' hmeas (ae_of_all _ fun y => ?_)
        by_cases h0 : dSpace_ρ n ε i (z - y) = 0
        · simp [h0]
          exact mul_nonneg (mul_nonneg (by have := hMd (z - y); linarith [abs_nonneg (dSpace_ρ n ε i (z - y))])
            (le_max_right _ _)) (abs_nonneg _)
        · have ⟨_, hx⟩ := dSpace_ρ_norm_le_of_ne_zero hε i h0
          have hy_cb : y.2 ∈ Metric.closedBall z.2 r := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
            exact hx.trans hε_r
          have hA_bd : |A y.2 i j| ≤ max MA0 0 := by
            have := hMA0 y.2 hy_cb; rw [Real.norm_eq_abs] at this
            exact this.trans (le_max_left _ _)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul (hMd _) (mul_le_mul_of_nonneg_right hA_bd (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (by have := hMd (z - y); linarith [abs_nonneg (dSpace_ρ n ε i (z - y))])
      rw [← MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hterm_int j)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases h0 : dSpace_ρ n ε i (z - y) = 0
      · simp [h0]
      · have hy3 : y ∈ Q₃ := hbuf z hz y (Or.inr ⟨i, h0⟩)
        have hy5 : y ∈ Q₅ := hQ₃Q₅ hy3
        simp only [F₀, Set.indicator_of_mem hy5, Set.indicator_of_mem hy3, Finset.mul_sum]
    have hg_d_rw : ∀ j : Fin n,
        A z.2 i j * dSpace i (mollify n ε (Q.indicator (g j))) z =
          ∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * (A z.2 i j * Q₃.indicator (g j) y) := by
      intro j
      rw [dSpace_mollify_eq hε (hg_int j) i z,
          conv_indicator_congr (hQ₃Q₅.trans hQ₅Q) (fun y hy => hbuf z hz y (Or.inr ⟨i, hy⟩))]
      unfold conv
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => by ring)
    have hdiff_rw : dR_i z =
        (∑ j : Fin n, ∫ y : SpaceTime n,
            dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)) -
          ∑ j : Fin n, dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q₃.indicator (g j)) z := by
      dsimp only [dR_i]
      rw [hF_rw, Finset.sum_add_distrib]
      have hterm1 : ∀ j : Fin n,
          (∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) -
            A z.2 i j * dSpace i (mollify n ε (Q.indicator (g j))) z =
            ∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y) := by
        intro j
        rw [hg_d_rw j]
        have hgQ₃_int : Integrable (Q₃.indicator (g j)) volume := by
          have hsubQ : Q₃ ⊆ Q := hQ₃Q₅.trans hQ₅Q
          have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
            funext y; by_cases hy : y ∈ Q₃
            · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubQ hy)]
            · simp [Set.indicator_of_notMem hy]
          rw [hrew]; exact (hg_int j).indicator hQ₃_meas
        obtain ⟨Md, _, hMd⟩ := dSpace_ρ_exists_bound (n := n) hε i
        have hint2 : Integrable (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A z.2 i j * Q₃.indicator (g j) y)) volume := by
          refine (hgQ₃_int.abs.const_mul (Md * |A z.2 i j|)).mono'
            (((dSpace_ρ_continuous i |>.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
              (hgQ₃_int.const_mul _).aestronglyMeasurable)
            (ae_of_all _ fun y => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul (hMd _) (mul_le_mul_of_nonneg_right le_rfl (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (by have := hMd (z - y); linarith [abs_nonneg (dSpace_ρ n ε i (z - y))])
        have hA_cont_K₃ : ContinuousOn (fun x => A x i j) K₃ :=
          (hA_smooth i j).continuousOn.mono hK₃Ω
        obtain ⟨MA0, hMA0⟩ := (isCompact_closedBall z.2 r).exists_bound_of_continuousOn
          (hA_cont_K₃.mono (fun x hx => hU₃K₃ (hcb z.2 hz.2 hx)))
        have hint1 : Integrable (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) volume := by
          have hA_meas : AEStronglyMeasurable (fun y : SpaceTime n => Q₃.indicator (fun w : SpaceTime n => A w.2 i j) y) volume := by
            have hc : ContinuousOn (fun w : SpaceTime n => A w.2 i j) Q₃ :=
              (hA_smooth i j).continuousOn.comp continuousOn_snd (fun w hw =>
                hK₃Ω (hU₃K₃ (by rw [hQ₃_eq] at hw; exact hw.2)))
            exact (aestronglyMeasurable_indicator_iff hQ₃_meas).mpr (hc.aestronglyMeasurable hQ₃_meas)
          have hrew2 : (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) =
              fun y => dSpace_ρ n ε i (z - y) * (Q₃.indicator (fun w : SpaceTime n => A w.2 i j) y * Q₃.indicator (g j) y) := by
            funext y; by_cases hy : y ∈ Q₃ <;> simp [hy]
          rw [hrew2]
          refine (hgQ₃_int.abs.const_mul (Md * max MA0 0)).mono'
            (((dSpace_ρ_continuous i |>.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
              (hA_meas.mul hgQ₃_int.aestronglyMeasurable))
            (ae_of_all _ fun y => ?_)
          by_cases h0 : dSpace_ρ n ε i (z - y) = 0
          · simp [h0]
            exact mul_nonneg (mul_nonneg (by have := hMd (z - y); linarith [abs_nonneg (dSpace_ρ n ε i (z - y))])
              (le_max_right _ _)) (abs_nonneg _)
          · have hy3 : y ∈ Q₃ := hbuf z hz y (Or.inr ⟨i, h0⟩)
            have ⟨_, hx⟩ := dSpace_ρ_norm_le_of_ne_zero hε i h0
            have hy_cb : y.2 ∈ Metric.closedBall z.2 r := by
              rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hx.trans hε_r
            have hA_bd : |A y.2 i j| ≤ max MA0 0 := by
              have := hMA0 y.2 hy_cb; rw [Real.norm_eq_abs] at this
              exact this.trans (le_max_left _ _)
            simp only [Set.indicator_of_mem hy3]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
            exact mul_le_mul (hMd _) (mul_le_mul_of_nonneg_right hA_bd (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (by have := hMd (z - y); linarith [abs_nonneg (dSpace_ρ n ε i (z - y))])
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (ae_of_all _ fun y => by ring)
      have hm_eq : ∀ j : Fin n,
          mollify n ε (Q.indicator (g j)) z = mollify n ε (Q₃.indicator (g j)) z := fun j =>
        conv_indicator_congr (hQ₃Q₅.trans hQ₅Q) (fun y hy => hbuf z hz y (Or.inl hy))
      simp_rw [hm_eq]
      have hsub_sum : (∑ j : Fin n, ∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * (A y.2 i j * Q₃.indicator (g j) y)) -
          (∑ j : Fin n, A z.2 i j * dSpace i (mollify n ε (Q.indicator (g j))) z) =
          ∑ j : Fin n, ∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => hterm1 j
      linarith
    -- Bound each term by conv K_F (G_abs j) z and M_A * mollify n ε (G_abs j) z
    have hbd1 : ∀ j : Fin n,
        |∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)| ≤
          conv K_F (G_abs j) z := by
      intro j
      have hG_int : Integrable (G_abs j) volume := by
        have hsubQ : Q₃ ⊆ Q := hQ₃Q₅.trans hQ₅Q
        have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
          funext y; by_cases hy : y ∈ Q₃
          · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubQ hy)]
          · simp [Set.indicator_of_notMem hy]
        dsimp only [G_abs]; rw [hrew]; exact ((hg_int j).indicator hQ₃_meas).abs
      obtain ⟨Md, _, hMd⟩ := dSpace_ρ_exists_bound (n := n) hε i
      have hKF_G_int : Integrable (fun y : SpaceTime n => K_F (z - y) * G_abs j y) volume := by
        refine (hG_int.const_mul (((n : ℝ) ^ 2 * M_A * (ε / 2)) * Md)).mono'
          (((hKF_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            hG_int.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        have hnn : 0 ≤ K_F (z - y) * G_abs j y :=
          mul_nonneg (mul_nonneg hKF_c0 (abs_nonneg _)) (abs_nonneg _)
        rw [Real.norm_of_nonneg hnn]
        dsimp only [K_F]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMd _) hKF_c0) (abs_nonneg _)
      calc
        |∫ y : SpaceTime n, dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)|
          ≤ ∫ y : SpaceTime n, |dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y : SpaceTime n => dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y))
        _ ≤ ∫ y : SpaceTime n, K_F (z - y) * G_abs j y := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hKF_G_int
              (ae_of_all _ fun y => ?_)
            by_cases h0 : dSpace_ρ n ε i (z - y) = 0
            · simp [h0, K_F]
            · have ⟨_, hx⟩ := dSpace_ρ_norm_le_of_ne_zero hε i h0
              have hy_cb : y.2 ∈ Metric.closedBall z.2 r := by
                rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hx.trans hε_r
              have hmvt := coeff_mvt_on_closedBall hΩ hK₃Ω hA_smooth hM_A hr.le
                (fun x hx' => hU₃K₃ (hcb z.2 hz.2 hx')) hy_cb i j
              have hdist : ‖y.2 - z.2‖ ≤ (n : ℝ) * (ε / 2) := by rwa [norm_sub_rev]
              have hA_le : |A y.2 i j - A z.2 i j| ≤ (n : ℝ) ^ 2 * M_A * (ε / 2) := by
                calc
                  |A y.2 i j - A z.2 i j| ≤ (n : ℝ) * M_A * ‖y.2 - z.2‖ := hmvt
                  _ ≤ (n : ℝ) * M_A * ((n : ℝ) * (ε / 2)) :=
                    mul_le_mul_of_nonneg_left hdist (mul_nonneg (Nat.cast_nonneg n) hM_A0)
                  _ = (n : ℝ) ^ 2 * M_A * (ε / 2) := by ring
              dsimp only [K_F, G_abs]
              rw [abs_mul, abs_mul]
              calc
                |dSpace_ρ n ε i (z - y)| * (|A y.2 i j - A z.2 i j| * |Q₃.indicator (g j) y|)
                  ≤ |dSpace_ρ n ε i (z - y)| * (((n : ℝ) ^ 2 * M_A * (ε / 2)) * |Q₃.indicator (g j) y|) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hA_le (abs_nonneg _)) (abs_nonneg _)
                _ = ((n : ℝ) ^ 2 * M_A * (ε / 2)) * |dSpace_ρ n ε i (z - y)| * |Q₃.indicator (g j) y| := by ring
    have hbd2 : ∀ j : Fin n,
        |dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q₃.indicator (g j)) z| ≤
          M_A * mollify n ε (G_abs j) z := by
      intro j
      have hzK₃ : z.2 ∈ K₃ := hU₃K₃ (hcb z.2 hz.2 (Metric.mem_closedBall_self hr.le))
      have hG_int : Integrable (G_abs j) volume := by
        have hsubQ : Q₃ ⊆ Q := hQ₃Q₅.trans hQ₅Q
        have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
          funext y; by_cases hy : y ∈ Q₃
          · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hsubQ hy)]
          · simp [Set.indicator_of_notMem hy]
        dsimp only [G_abs]; rw [hrew]; exact ((hg_int j).indicator hQ₃_meas).abs
      obtain ⟨Mρ, _, hMρ⟩ := ρ_eps_exists_bound (n := n) hε
      have hρG_int : Integrable (fun y : SpaceTime n => ρ_eps n ε (z - y) * G_abs j y) volume := by
        refine (hG_int.const_mul Mρ).mono'
          (((ρ_eps_contDiff.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            hG_int.aestronglyMeasurable)
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (ρ_eps_nonneg hε _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (by simpa [abs_of_nonneg (ρ_eps_nonneg hε _)] using hMρ (z - y))
          (abs_nonneg _)
      have hm_le : |mollify n ε (Q₃.indicator (g j)) z| ≤ mollify n ε (G_abs j) z := by
        unfold mollify conv
        calc
          |∫ y : SpaceTime n, ρ_eps n ε (z - y) * Q₃.indicator (g j) y|
            ≤ ∫ y : SpaceTime n, |ρ_eps n ε (z - y) * Q₃.indicator (g j) y| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y : SpaceTime n => ρ_eps n ε (z - y) * Q₃.indicator (g j) y)
          _ = ∫ y : SpaceTime n, ρ_eps n ε (z - y) * G_abs j y := by
              refine integral_congr_ae (ae_of_all _ fun y => ?_)
              dsimp only [G_abs]
              rw [abs_mul, abs_of_nonneg (ρ_eps_nonneg hε _)]
      rw [abs_mul]
      exact mul_le_mul (hM_A z.2 hzK₃ i j i) hm_le (abs_nonneg _) hM_A0
    have habs_R : |dR_i z| ≤
        (∑ j : Fin n, conv K_F (G_abs j) z) + ∑ j : Fin n, M_A * mollify n ε (G_abs j) z := by
      rw [hdiff_rw]
      calc
        |(∑ j : Fin n, ∫ y : SpaceTime n,
            dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)) -
          ∑ j : Fin n, dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q₃.indicator (g j)) z|
          ≤ |∑ j : Fin n, ∫ y : SpaceTime n,
              dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)| +
            |∑ j : Fin n, dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q₃.indicator (g j)) z| :=
              abs_sub _ _
        _ ≤ (∑ j : Fin n, |∫ y : SpaceTime n,
              dSpace_ρ n ε i (z - y) * ((A y.2 i j - A z.2 i j) * Q₃.indicator (g j) y)|) +
            (∑ j : Fin n, |dSpaceA i (fun x => A x i j) z.2 * mollify n ε (Q₃.indicator (g j)) z|) :=
              add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ j : Fin n, conv K_F (G_abs j) z) + ∑ j : Fin n, M_A * mollify n ε (G_abs j) z :=
              add_le_add (Finset.sum_le_sum fun j _ => hbd1 j) (Finset.sum_le_sum fun j _ => hbd2 j)
    -- Square using (a + b)^2 ≤ 2(a^2 + b^2) and Cauchy-Schwarz (∑_j c_j)^2 ≤ n * ∑_j c_j^2
    have hcs_fin : ∀ c : Fin n → ℝ, (∑ j : Fin n, c j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (c j) ^ 2 := by
      intro c
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := c)
      simpa using this
    have hsq1 : (dR_i z) ^ 2 ≤
        ((∑ j : Fin n, conv K_F (G_abs j) z) + ∑ j : Fin n, M_A * mollify n ε (G_abs j) z) ^ 2 := by
      rw [← sq_abs (dR_i z)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_R 2
    have hsq2 : ((∑ j : Fin n, conv K_F (G_abs j) z) + ∑ j : Fin n, M_A * mollify n ε (G_abs j) z) ^ 2 ≤
        2 * ((∑ j : Fin n, conv K_F (G_abs j) z) ^ 2 + (∑ j : Fin n, M_A * mollify n ε (G_abs j) z) ^ 2) := by
      nlinarith [sq_nonneg ((∑ j : Fin n, conv K_F (G_abs j) z) - ∑ j : Fin n, M_A * mollify n ε (G_abs j) z)]
    have hcs1 := hcs_fin (fun j => conv K_F (G_abs j) z)
    have hcs2 := hcs_fin (fun j => M_A * mollify n ε (G_abs j) z)
    nlinarith
  -- Apply Young's inequality to each term and integrate over I₂ ×ˢ U₂
  have hy1 : ∀ j : Fin n, MemLp (conv K_F (G_abs j)) 2 volume ∧
      (∫ z : SpaceTime n, (conv K_F (G_abs j) z) ^ 2) ≤
        ((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 * ∫ z : SpaceTime n, (G_abs j z) ^ 2 := by
    intro j
    exact young_L1_L2 hKF_cont hKF_int hKF_L1
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hM_A0) C_β1_nonneg) (by norm_num))
      (hG_lp j)
  have hy2 : ∀ j : Fin n, MemLp (mollify n ε (G_abs j)) 2 volume ∧
      (∫ z : SpaceTime n, (mollify n ε (G_abs j) z) ^ 2) ≤ ∫ z : SpaceTime n, (G_abs j z) ^ 2 :=
    fun j => mollify_L2_le hε (hG_lp j)
  have hrhs_int : Integrable (fun z : SpaceTime n =>
      2 * (n : ℝ) * (∑ j : Fin n, (conv K_F (G_abs j) z) ^ 2 +
        ∑ j : Fin n, (M_A * mollify n ε (G_abs j) z) ^ 2)) volume := by
    refine Integrable.const_mul ?_ _
    refine Integrable.add ?_ ?_
    · refine integrable_finset_sum Finset.univ fun j _ => ?_
      exact (memLp_two_iff_integrable_sq (hy1 j).1.aestronglyMeasurable).mp (hy1 j).1
    · refine integrable_finset_sum Finset.univ fun j _ => ?_
      have hsq : (fun z : SpaceTime n => (M_A * mollify n ε (G_abs j) z) ^ 2) =
          fun z => M_A ^ 2 * (mollify n ε (G_abs j) z) ^ 2 := funext fun z => by ring
      rw [hsq]
      exact ((memLp_two_iff_integrable_sq (hy2 j).1.aestronglyMeasurable).mp (hy2 j).1).const_mul _
  have hdR_cont : ContinuousOn dR_i (I₂ ×ˢ U₂) := by
    have h1 : ContinuousOn (dSpace i (mollify n ε F₀)) (I₂ ×ˢ U₂) :=
      (dSpace_mollify_continuous hε (hF_int i) i).continuousOn
    refine h1.sub (continuousOn_finset_sum Finset.univ fun j _ => ?_)
    have hU₂Ω : ∀ z ∈ I₂ ×ˢ U₂, z.2 ∈ Ω := fun z hz =>
      hK₃Ω (hU₃K₃ (hcb z.2 hz.2 (Metric.mem_closedBall_self hr.le)))
    have hdA : ContinuousOn (fun z : SpaceTime n => dSpaceA i (fun x => A x i j) z.2) (I₂ ×ˢ U₂) :=
      (continuousOn_dSpaceA hΩ (hA_smooth i j) i).comp continuousOn_snd hU₂Ω
    have hA : ContinuousOn (fun z : SpaceTime n => A z.2 i j) (I₂ ×ˢ U₂) :=
      (hA_smooth i j).continuousOn.comp continuousOn_snd hU₂Ω
    exact (hdA.mul (mollify_continuous hε (hg_int j)).continuousOn).add
      (hA.mul (dSpace_mollify_continuous hε (hg_int j) i).continuousOn)
  have hQ₂_open : IsOpen (I₂ ×ˢ U₂) := hI₂.prod hU₂
  have hdR_meas : AEStronglyMeasurable (fun z : SpaceTime n => (dR_i z) ^ 2) (volume.restrict (I₂ ×ˢ U₂)) := by
    have h1 : ContinuousOn (fun z : SpaceTime n => (dR_i z) ^ 2) (I₂ ×ˢ U₂) := hdR_cont.pow 2
    exact h1.aestronglyMeasurable hQ₂_open.measurableSet
  have hdR_int : IntegrableOn (fun z : SpaceTime n => (dR_i z) ^ 2) (I₂ ×ˢ U₂) volume := by
    refine (hrhs_int.integrableOn (s := I₂ ×ˢ U₂)).mono' hdR_meas ?_
    filter_upwards [ae_restrict_mem hQ₂_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_bd z hz
  have hmono : (∫ z in I₂ ×ˢ U₂, (dR_i z) ^ 2) ≤
      ∫ z : SpaceTime n, 2 * (n : ℝ) * (∑ j : Fin n, (conv K_F (G_abs j) z) ^ 2 +
        ∑ j : Fin n, (M_A * mollify n ε (G_abs j) z) ^ 2) := by
    have hle1 : (∫ z in I₂ ×ˢ U₂, (dR_i z) ^ 2) ≤
        ∫ z in I₂ ×ˢ U₂, 2 * (n : ℝ) * (∑ j : Fin n, (conv K_F (G_abs j) z) ^ 2 +
          ∑ j : Fin n, (M_A * mollify n ε (G_abs j) z) ^ 2) := by
      refine setIntegral_mono_on hdR_int hrhs_int.integrableOn hQ₂_open.measurableSet hpt_bd
    have hle2 := setIntegral_le_integral (s := I₂ ×ˢ U₂) hrhs_int
      (ae_of_all _ fun z => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
        (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    exact hle1.trans hle2
  have hrhs_eval :
      (∫ z : SpaceTime n, 2 * (n : ℝ) * (∑ j : Fin n, (conv K_F (G_abs j) z) ^ 2 +
        ∑ j : Fin n, (M_A * mollify n ε (G_abs j) z) ^ 2)) ≤
      (2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)) *
        ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
    have hint_s1 : ∀ j : Fin n, Integrable (fun z : SpaceTime n => (conv K_F (G_abs j) z) ^ 2) volume :=
      fun j => (memLp_two_iff_integrable_sq (hy1 j).1.aestronglyMeasurable).mp (hy1 j).1
    have hint_s2 : ∀ j : Fin n, Integrable (fun z : SpaceTime n => (M_A * mollify n ε (G_abs j) z) ^ 2) volume := by
      intro j
      have hsq : (fun z : SpaceTime n => (M_A * mollify n ε (G_abs j) z) ^ 2) =
          fun z => M_A ^ 2 * (mollify n ε (G_abs j) z) ^ 2 := funext fun z => by ring
      rw [hsq]
      exact ((memLp_two_iff_integrable_sq (hy2 j).1.aestronglyMeasurable).mp (hy2 j).1).const_mul _
    rw [integral_const_mul,
        integral_add (integrable_finset_sum Finset.univ fun j _ => hint_s1 j)
          (integrable_finset_sum Finset.univ fun j _ => hint_s2 j),
        MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hint_s1 j),
        MeasureTheory.integral_finset_sum Finset.univ (fun j _ => hint_s2 j)]
    have hG_sq : ∀ j : Fin n, (∫ z : SpaceTime n, (G_abs j z) ^ 2) = ∫ z in Q₃, (g j z) ^ 2 := by
      intro j
      rw [← MeasureTheory.integral_indicator hQ₃_meas]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [G_abs]
      by_cases hz : z ∈ Q₃
      · simp [Set.indicator_of_mem hz, sq_abs]
      · simp [Set.indicator_of_notMem hz]
    have hsum1 : (∑ j : Fin n, ∫ z : SpaceTime n, (conv K_F (G_abs j) z) ^ 2) ≤
        ((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by rw [← hG_sq j]; exact (hy1 j).2
    have hsum2 : (∑ j : Fin n, ∫ z : SpaceTime n, (M_A * mollify n ε (G_abs j) z) ^ 2) ≤
        M_A ^ 2 * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq : (fun z : SpaceTime n => (M_A * mollify n ε (G_abs j) z) ^ 2) =
          fun z => M_A ^ 2 * (mollify n ε (G_abs j) z) ^ 2 := funext fun z => by ring
      rw [hsq, integral_const_mul, ← hG_sq j]
      exact mul_le_mul_of_nonneg_left (hy2 j).2 (sq_nonneg M_A)
    have hadd : (∑ j : Fin n, ∫ z : SpaceTime n, (conv K_F (G_abs j) z) ^ 2) +
        (∑ j : Fin n, ∫ z : SpaceTime n, (M_A * mollify n ε (G_abs j) z) ^ 2) ≤
        (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2) * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
      linarith
    calc
      2 * (n : ℝ) * ((∑ j : Fin n, ∫ z : SpaceTime n, (conv K_F (G_abs j) z) ^ 2) +
          (∑ j : Fin n, ∫ z : SpaceTime n, (M_A * mollify n ε (G_abs j) z) ^ 2))
        ≤ 2 * (n : ℝ) * ((((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2) *
            ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) :=
          mul_le_mul_of_nonneg_left hadd (mul_nonneg (by norm_num) (Nat.cast_nonneg n))
      _ = (2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)) *
            ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by ring
  exact ⟨hdR_int, hmono.trans hrhs_eval⟩

-- Section 8: Smooth cutoff helpers and the three parabolic energy estimates

lemma tendsto_integral_mul_of_L2 {n : ℕ}
    {b : SpaceTime n → ℝ} {B : ℝ}
    (hb_cont : Continuous b) (hb_bd : ∀ z, |b z| ≤ B) (hB : 0 ≤ B)
    {w v : SpaceTime n → ℝ} {w_seq v_seq : ℝ → SpaceTime n → ℝ}
    (hw_lp : MemLp w 2 volume) (hv_lp : MemLp v 2 volume)
    (hw_seq_lp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (w_seq ε) 2 volume)
    (hv_seq_lp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (v_seq ε) 2 volume)
    (hw_tend : Tendsto (fun ε : ℝ => ∫ z : SpaceTime n, (w_seq ε z - w z) ^ 2) (𝓝[>] 0) (𝓝 0))
    (hv_tend : Tendsto (fun ε : ℝ => ∫ z : SpaceTime n, (v_seq ε z - v z) ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ z : SpaceTime n, b z * w_seq ε z * v_seq ε z)
      (𝓝[>] 0) (𝓝 (∫ z : SpaceTime n, b z * w z * v z)) := by
  have hint_prod : ∀ {p q : SpaceTime n → ℝ}, MemLp p 2 volume → MemLp q 2 volume →
      Integrable (fun z : SpaceTime n => b z * p z * q z) volume := by
    intro p q hp hq
    have hpq : Integrable (fun z : SpaceTime n => p z * q z) volume := hp.integrable_mul hq
    refine (hpq.abs.const_mul B).mono'
      ((hb_cont.aestronglyMeasurable.mul hp.aestronglyMeasurable).mul hq.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul (p z) (q z), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb_bd z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs : ∀ {p q : SpaceTime n → ℝ}, MemLp p 2 volume → MemLp q 2 volume →
      |∫ z : SpaceTime n, b z * p z * q z| ≤
        B * Real.sqrt (∫ z : SpaceTime n, (p z) ^ 2) * Real.sqrt (∫ z : SpaceTime n, (q z) ^ 2) := by
    intro p q hp hq
    have hp_sq : Integrable (fun z : SpaceTime n => (p z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
    have hq_sq : Integrable (fun z : SpaceTime n => (q z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hq.aestronglyMeasurable).mp hq
    have hnn_p : 0 ≤ ∫ z : SpaceTime n, (p z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hnn_q : 0 ≤ ∫ z : SpaceTime n, (q z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hcs_raw : (∫ z : SpaceTime n, |p z| * |q z|) ^ 2 ≤
        (∫ z : SpaceTime n, (p z) ^ 2) * (∫ z : SpaceTime n, (q z) ^ 2) := by
      have hpq_abs : Integrable (fun z : SpaceTime n => |p z| * |q z|) volume :=
        hp.abs.integrable_mul hq.abs
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ z, (p z) ^ 2) + 2 * t * (∫ z, |p z| * |q z|) + (∫ z, (q z) ^ 2) := by
        intro t
        have hint_t : Integrable (fun z : SpaceTime n => (t * |p z| + |q z|) ^ 2) volume := by
          have heq : (fun z : SpaceTime n => (t * |p z| + |q z|) ^ 2) =
              fun z => t ^ 2 * (p z) ^ 2 + 2 * t * (|p z| * |q z|) + (q z) ^ 2 := by
            funext z; ring_nf; rw [sq_abs, sq_abs]
          rw [heq]
          exact ((hp_sq.const_mul (t ^ 2)).add (hpq_abs.const_mul (2 * t))).add hq_sq
        have h0 : 0 ≤ ∫ z : SpaceTime n, (t * |p z| + |q z|) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have heq : (fun z : SpaceTime n => (t * |p z| + |q z|) ^ 2) =
            fun z => t ^ 2 * (p z) ^ 2 + 2 * t * (|p z| * |q z|) + (q z) ^ 2 := by
          funext z; ring_nf; rw [sq_abs, sq_abs]
        rw [heq] at h0
        have hint12 : Integrable (fun z : SpaceTime n => t ^ 2 * (p z) ^ 2 + 2 * t * (|p z| * |q z|)) volume :=
          (hp_sq.const_mul (t ^ 2)).add (hpq_abs.const_mul (2 * t))
        rw [integral_add hint12 hq_sq, integral_add (hp_sq.const_mul _) (hpq_abs.const_mul _),
            integral_const_mul, integral_const_mul] at h0
        exact h0
      by_cases hA : (∫ z : SpaceTime n, (p z) ^ 2) = 0
      · have h0 := hquad (-((∫ z, |p z| * |q z|) + 1))
        rw [hA, mul_zero, zero_add] at h0
        have hpos_int : 0 ≤ ∫ z : SpaceTime n, |p z| * |q z| :=
          integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have h_all : ∀ s : ℝ, 0 ≤ 2 * s * (∫ z, |p z| * |q z|) + (∫ z, (q z) ^ 2) := fun s => by
          have hs := hquad s; rw [hA, mul_zero, zero_add] at hs; exact hs
        have hzero : (∫ z : SpaceTime n, |p z| * |q z|) = 0 := by
          by_contra hne
          have hgt : 0 < ∫ z : SpaceTime n, |p z| * |q z| := lt_of_le_of_ne hpos_int (Ne.symm hne)
          have hbad := h_all (-((∫ z, (q z) ^ 2) + 1) / (2 * ∫ z, |p z| * |q z|))
          have hsimp : 2 * (-((∫ z, (q z) ^ 2) + 1) / (2 * ∫ z, |p z| * |q z|)) * (∫ z, |p z| * |q z|) =
              -((∫ z, (q z) ^ 2) + 1) := by field_simp [hgt.ne']
          rw [hsimp] at hbad; linarith
        rw [hzero, hA]; norm_num
      · have hA_pos : 0 < ∫ z : SpaceTime n, (p z) ^ 2 := lt_of_le_of_ne hnn_p (Ne.symm hA)
        have ht := hquad (-(∫ z, |p z| * |q z|) / (∫ z, (p z) ^ 2))
        have hsimp : (-(∫ z, |p z| * |q z|) / (∫ z, (p z) ^ 2)) ^ 2 * (∫ z, (p z) ^ 2) +
            2 * (-(∫ z, |p z| * |q z|) / (∫ z, (p z) ^ 2)) * (∫ z, |p z| * |q z|) =
            -((∫ z, |p z| * |q z|) ^ 2) / (∫ z, (p z) ^ 2) := by
          field_simp [hA_pos.ne']; ring
        rw [hsimp, neg_div] at ht
        have hdiv : (∫ z, |p z| * |q z|) ^ 2 / (∫ z, (p z) ^ 2) ≤ ∫ z, (q z) ^ 2 := by linarith
        simpa [mul_comm] using (div_le_iff₀ hA_pos).mp hdiv
    have hcs_sqrt : (∫ z : SpaceTime n, |p z| * |q z|) ≤
        Real.sqrt (∫ z : SpaceTime n, (p z) ^ 2) * Real.sqrt (∫ z : SpaceTime n, (q z) ^ 2) := by
      rw [← Real.sqrt_mul hnn_p]
      exact Real.le_sqrt_of_sq_le hcs_raw
    calc
      |∫ z : SpaceTime n, b z * p z * q z|
        ≤ ∫ z : SpaceTime n, |b z * p z * q z| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z : SpaceTime n => b z * p z * q z)
      _ ≤ ∫ z : SpaceTime n, B * (|p z| * |q z|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((hp.abs.integrable_mul hq.abs).const_mul B) (ae_of_all _ fun z => ?_)
          dsimp only
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hb_bd z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = B * ∫ z : SpaceTime n, |p z| * |q z| := integral_const_mul _ _
      _ ≤ B * (Real.sqrt (∫ z : SpaceTime n, (p z) ^ 2) * Real.sqrt (∫ z : SpaceTime n, (q z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_sqrt hB
      _ = B * Real.sqrt (∫ z : SpaceTime n, (p z) ^ 2) * Real.sqrt (∫ z : SpaceTime n, (q z) ^ 2) := by ring
  -- Now squeeze |∫ b w_ε v_ε - ∫ b w v| → 0
  let Mv : ℝ := Real.sqrt (2 * (∫ z : SpaceTime n, (v z) ^ 2) + 2)
  have hMv0 : 0 ≤ Mv := Real.sqrt_nonneg _
  have hnorm_v : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.sqrt (∫ z : SpaceTime n, (v_seq ε z) ^ 2) ≤ Mv := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∫ z : SpaceTime n, (v_seq ε z - v z) ^ 2) < 1 :=
      hv_tend.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hv_seq_lp, h1] with ε hvε hlt
    have hv_sq : Integrable (fun z : SpaceTime n => (v z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hv_lp.aestronglyMeasurable).mp hv_lp
    have hvε_sq : Integrable (fun z : SpaceTime n => (v_seq ε z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hvε.aestronglyMeasurable).mp hvε
    have hd_lp : MemLp (fun z : SpaceTime n => v_seq ε z - v z) 2 volume := hvε.sub hv_lp
    have hd_sq : Integrable (fun z : SpaceTime n => (v_seq ε z - v z) ^ 2) volume :=
      (memLp_two_iff_integrable_sq hd_lp.aestronglyMeasurable).mp hd_lp
    have hpt : ∀ z : SpaceTime n, (v_seq ε z) ^ 2 ≤ 2 * (v z) ^ 2 + 2 * (v_seq ε z - v z) ^ 2 := fun z => by
      nlinarith [sq_nonneg (v z - (v_seq ε z - v z))]
    have hle := integral_mono hvε_sq ((hv_sq.const_mul 2).add (hd_sq.const_mul 2)) hpt
    simp only [Pi.add_apply] at hle
    rw [integral_add (hv_sq.const_mul 2) (hd_sq.const_mul 2), integral_const_mul, integral_const_mul] at hle
    exact Real.sqrt_le_sqrt (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun ε : ℝ =>
      B * Real.sqrt (∫ z : SpaceTime n, (w_seq ε z - w z) ^ 2) * Mv +
      B * Real.sqrt (∫ z : SpaceTime n, (w z) ^ 2) *
        Real.sqrt (∫ z : SpaceTime n, (v_seq ε z - v z) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun ε : ℝ => Real.sqrt (∫ z : SpaceTime n, (w_seq ε z - w z) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hw_tend
    have ht2 : Tendsto (fun ε : ℝ => Real.sqrt (∫ z : SpaceTime n, (v_seq ε z - v z) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv_tend
    have ha : Tendsto (fun ε : ℝ => B * Real.sqrt (∫ z : SpaceTime n, (w_seq ε z - w z) ^ 2) * Mv)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (ht1.const_mul B).mul_const Mv
    have hb : Tendsto (fun ε : ℝ => B * Real.sqrt (∫ z : SpaceTime n, (w z) ^ 2) *
        Real.sqrt (∫ z : SpaceTime n, (v_seq ε z - v z) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht2.const_mul (B * Real.sqrt (∫ z : SpaceTime n, (w z) ^ 2))
    simpa using ha.add hb
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hupper
  filter_upwards [hw_seq_lp, hv_seq_lp, hnorm_v] with ε hwε hvε hvbd
  rw [Real.norm_eq_abs]
  have hsplit : (∫ z : SpaceTime n, b z * w_seq ε z * v_seq ε z) -
      (∫ z : SpaceTime n, b z * w z * v z) =
      (∫ z : SpaceTime n, b z * (w_seq ε z - w z) * v_seq ε z) +
      (∫ z : SpaceTime n, b z * w z * (v_seq ε z - v z)) := by
    have h1 := hint_prod hwε hvε
    have h2 := hint_prod hw_lp hv_lp
    have h3 : Integrable (fun z : SpaceTime n => b z * (w_seq ε z - w z) * v_seq ε z) volume :=
      hint_prod (hwε.sub hw_lp) hvε
    have h4 : Integrable (fun z : SpaceTime n => b z * w z * (v_seq ε z - v z)) volume :=
      hint_prod hw_lp (hvε.sub hv_lp)
    rw [← integral_sub h1 h2, ← integral_add h3 h4]
    refine integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [hsplit]
  have hc1 := hcs (hwε.sub hw_lp) hvε
  have hc2 := hcs hw_lp (hvε.sub hv_lp)
  have hc1' : |∫ z : SpaceTime n, b z * (w_seq ε z - w z) * v_seq ε z| ≤
      B * Real.sqrt (∫ z : SpaceTime n, (w_seq ε z - w z) ^ 2) * Mv :=
    hc1.trans (mul_le_mul_of_nonneg_left hvbd (mul_nonneg hB (Real.sqrt_nonneg _)))
  exact (abs_add_le _ _).trans (add_le_add hc1' hc2)

lemma dSpace_dSpace_comm_contDiff {n : ℕ} {φ : SpaceTime n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i k : Fin n) (z : SpaceTime n) :
    dSpace i (dSpace k φ) z = dSpace k (dSpace i φ) z := by
  have heq : ∀ a b : Fin n,
      dSpace a (dSpace b φ) z =
        fderiv ℝ (fderiv ℝ φ) z (OMA.S_mo_436545.spatialDirection a) (OMA.S_mo_436545.spatialDirection b) := by
    intro a b
    have hdb : dSpace b φ = fun w => fderiv ℝ φ w (OMA.S_mo_436545.spatialDirection b) := by
      funext w; exact (fderiv_spatialDirection_eq_dSpace b (hφ.differentiable (by decide) w)).symm
    rw [hdb]
    have hfd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) z) z :=
      ((hφ.fderiv_right (by decide : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by decide) z).hasFDerivAt
    have hclm := hfd.clm_apply (hasFDerivAt_const (OMA.S_mo_436545.spatialDirection b) z)
    have hline : HasDerivAt (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single a (1 : ℝ)))
        (OMA.S_mo_436545.spatialDirection a) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => z.1) (0 : ℝ) 0 := hasDerivAt_const (0 : ℝ) z.1
      have h2 : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single a (1 : ℝ))
          (EuclideanSpace.single a (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add z.2
      exact h1.prodMk h2
    have hclm' := hclm
    have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) = z := by ext <;> simp
    rw [← h0] at hclm'
    have hcomp := hclm'.comp_hasDerivAt (0 : ℝ) hline
    simpa [dSpace, Function.comp_def, ContinuousLinearMap.flip_apply] using hcomp.deriv
  rw [heq i k, heq k i]
  have hsymm := (hφ.contDiffAt (x := z)).isSymmSndFDerivAt
    ((minSmoothness_of_isRCLikeNormedField (𝕜 := ℝ) (n := 2)).le.trans (by decide))
  exact hsymm.eq (OMA.S_mo_436545.spatialDirection i) (OMA.S_mo_436545.spatialDirection k)

lemma integral_dSpace_mul_dSpace_swap {n : ℕ} {U : Set (SpaceTime n)} (hU : IsOpen U)
    (i k : Fin n)
    {V V_i V_k W_i W_k W_ik : SpaceTime n → ℝ}
    (hV_cont : ContinuousOn V U) (hVi_cont : ContinuousOn V_i U) (hVk_cont : ContinuousOn V_k U)
    (hV_di : ∀ z ∈ U, HasDerivAt (fun s : ℝ => V (z.1, z.2 + s • EuclideanSpace.single i 1)) (V_i z) 0)
    (hV_dk : ∀ z ∈ U, HasDerivAt (fun s : ℝ => V (z.1, z.2 + s • EuclideanSpace.single k 1)) (V_k z) 0)
    (hWi_cont : Continuous W_i) (hWk_cont : Continuous W_k) (hWik_cont : Continuous W_ik)
    (hWi_supp : HasCompactSupport W_i) (hWk_supp : HasCompactSupport W_k)
    (hWi_sub : tsupport W_i ⊆ U) (hWk_sub : tsupport W_k ⊆ U)
    (hWk_di : ∀ z : SpaceTime n, HasDerivAt (fun s : ℝ => W_k (z.1, z.2 + s • EuclideanSpace.single i 1)) (W_ik z) 0)
    (hWi_dk : ∀ z : SpaceTime n, HasDerivAt (fun s : ℝ => W_i (z.1, z.2 + s • EuclideanSpace.single k 1)) (W_ik z) 0) :
    (∫ z : SpaceTime n, V_i z * W_k z) = ∫ z : SpaceTime n, V_k z * W_i z := by
  have h1 := integral_mul_dSpace_eq_neg i hU hV_cont hVi_cont hV_di hWk_cont hWik_cont hWk_supp hWk_sub hWk_di
  have h2 := integral_mul_dSpace_eq_neg k hU hV_cont hVk_cont hV_dk hWi_cont hWik_cont hWi_supp hWi_sub hWi_dk
  linarith

lemma hasCompactSupport_and_tsupport_subset {n : ℕ} {ζ f : SpaceTime n → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hvan : ∀ z : SpaceTime n, ζ z = 0 → f z = 0) :
    HasCompactSupport f ∧ tsupport f ⊆ tsupport ζ := by
  have hsub : tsupport f ⊆ tsupport ζ := by
    refine closure_minimal (fun z hz => subset_tsupport ζ ?_) (isClosed_tsupport ζ)
    rw [Function.mem_support] at hz ⊢
    intro h0; exact hz (hvan z h0)
  exact ⟨HasCompactSupport.of_support_subset_isCompact hζ_supp.isCompact
    ((subset_tsupport f).trans hsub), hsub⟩

lemma cutoff_exists_deriv_bounds {n : ℕ} {φ : SpaceTime n → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) :
    (tsupport (dTime φ) ⊆ tsupport φ) ∧
    (∀ i : Fin n, tsupport (dSpace i φ) ⊆ tsupport φ) ∧
    (∀ i k : Fin n, tsupport (dSpace i (dSpace k φ)) ⊆ tsupport φ) ∧
    (Continuous (dTime φ)) ∧
    (∀ i : Fin n, Continuous (dSpace i φ)) ∧
    (∀ i k : Fin n, Continuous (dSpace i (dSpace k φ))) ∧
    ∃ M : ℝ, 0 ≤ M ∧ (∀ z, |dTime φ z| ≤ M) ∧ (∀ i z, |dSpace i φ z| ≤ M) := by
  have hdt_eq : dTime φ = fun z => fderiv ℝ φ z (OMA.S_mo_436545.timeDirection n) :=
    funext fun z => (fderiv_timeDirection_eq_dTime (hφ_cd.differentiable (by decide) z)).symm
  have hds_eq : ∀ i : Fin n, dSpace i φ = fun z => fderiv ℝ φ z (OMA.S_mo_436545.spatialDirection i) :=
    fun i => funext fun z => (fderiv_spatialDirection_eq_dSpace i (hφ_cd.differentiable (by decide) z)).symm
  have hdt_cd : ContDiff ℝ ∞ (dTime φ) := by
    rw [hdt_eq]
    have hfd := hφ_cd.fderiv_right (by decide : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    exact hfd.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime n => OMA.S_mo_436545.timeDirection n))
  have hds_cd : ∀ i : Fin n, ContDiff ℝ ∞ (dSpace i φ) := by
    intro i; rw [hds_eq i]
    have hfd := hφ_cd.fderiv_right (by decide : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    exact hfd.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime n => OMA.S_mo_436545.spatialDirection i))
  have hds2_cd : ∀ i k : Fin n, ContDiff ℝ ∞ (dSpace i (dSpace k φ)) := by
    intro i k
    have heq : dSpace i (dSpace k φ) = fun z => fderiv ℝ (dSpace k φ) z (OMA.S_mo_436545.spatialDirection i) :=
      funext fun z => (fderiv_spatialDirection_eq_dSpace i ((hds_cd k).differentiable (by decide) z)).symm
    rw [heq]
    have hfd := (hds_cd k).fderiv_right (by decide : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
    exact hfd.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime n => OMA.S_mo_436545.spatialDirection i))
  have hdt_sub : tsupport (dTime φ) ⊆ tsupport φ := by
    refine closure_minimal ?_ (isClosed_tsupport φ)
    intro z hz; rw [Function.mem_support] at hz
    by_contra hnot
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hcont : Continuous (fun s : ℝ => (z.1 + s, z.2)) :=
      (continuous_const.add continuous_id).prodMk continuous_const
    have h0 : (z.1 + (0 : ℝ), z.2) = z := by ext <;> simp
    have hev : (fun s : ℝ => φ (z.1 + s, z.2)) =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport (Set.mem_preimage.mp hs)
    have hd : dTime φ z = 0 := by unfold dTime; rw [hev.deriv_eq]; simp
    exact hz hd
  have hds_sub_gen : ∀ {ψ : SpaceTime n → ℝ} (i : Fin n), tsupport (dSpace i ψ) ⊆ tsupport ψ := by
    intro ψ i
    refine closure_minimal ?_ (isClosed_tsupport ψ)
    intro z hz; rw [Function.mem_support] at hz
    by_contra hnot
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hcont : Continuous (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ))) :=
      continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) = z := by ext <;> simp
    have hev : (fun s : ℝ => ψ (z.1, z.2 + s • EuclideanSpace.single i 1)) =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hopen.mem_nhds hnot)] with s hs
      exact image_eq_zero_of_notMem_tsupport (Set.mem_preimage.mp hs)
    have hd : dSpace i ψ z = 0 := by unfold dSpace; rw [hev.deriv_eq]; simp
    exact hz hd
  have hds_sub : ∀ i : Fin n, tsupport (dSpace i φ) ⊆ tsupport φ := fun i => hds_sub_gen i
  have hds2_sub : ∀ i k : Fin n, tsupport (dSpace i (dSpace k φ)) ⊆ tsupport φ :=
    fun i k => (hds_sub_gen i).trans (hds_sub k)
  obtain ⟨Mt, hMt⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hdt_cd.continuous.continuousOn
  have hMs_ex : ∀ i : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : SpaceTime n, |dSpace i φ z| ≤ M := by
    intro i
    obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn (hds_cd i).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ tsupport φ
    · have h1 := hM z hz; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hds_sub i h)), abs_zero]
      exact le_max_right _ _
  choose Ms hMs0 hMs using hMs_ex
  let M : ℝ := max Mt 0 + ∑ i : Fin n, Ms i
  have hM0 : 0 ≤ M := add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun i _ => hMs0 i)
  refine ⟨hdt_sub, hds_sub, hds2_sub, hdt_cd.continuous, fun i => (hds_cd i).continuous,
    fun i k => (hds2_cd i k).continuous, M, hM0, ?_, ?_⟩
  · intro z
    have h1 : |dTime φ z| ≤ max Mt 0 := by
      by_cases hz : z ∈ tsupport φ
      · have hb := hMt z hz; rw [Real.norm_eq_abs] at hb; exact hb.trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hdt_sub h)), abs_zero]
        exact le_max_right _ _
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hMs0 i]
  · intro i z
    have h1 := hMs i z
    have h2 : Ms i ≤ ∑ j : Fin n, Ms j := Finset.single_le_sum (fun j _ => hMs0 j) (Finset.mem_univ i)
    linarith [le_max_right Mt 0]

lemma contDiff_hasDerivAt_time {n : ℕ} {φ : SpaceTime n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => φ (z.1 + s, z.2)) (dTime φ z) 0 := by
  have hdiff := (hφ.differentiable (by decide) z).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (z.1 + s, z.2)) (OMA.S_mo_436545.timeDirection n) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add z.1).prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hdiff' : HasFDerivAt φ (fderiv ℝ φ z) (z.1 + (0 : ℝ), z.2) := by simpa using hdiff
  have hc := hdiff'.comp_hasDerivAt (0 : ℝ) hline
  rw [fderiv_timeDirection_eq_dTime (hφ.differentiable (by decide) z)] at hc
  exact hc

lemma contDiff_hasDerivAt_space {n : ℕ} {φ : SpaceTime n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin n) (z : SpaceTime n) :
    HasDerivAt (fun s : ℝ => φ (z.1, z.2 + s • EuclideanSpace.single i 1)) (dSpace i φ z) 0 := by
  have hdiff := (hφ.differentiable (by decide) z).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single i (1 : ℝ)))
      (OMA.S_mo_436545.spatialDirection i) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => z.1) (0 : ℝ) 0 := hasDerivAt_const (0 : ℝ) z.1
    have h2 : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z.2
    exact h1.prodMk h2
  have hdiff' : HasFDerivAt φ (fderiv ℝ φ z) (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hdiff
  have hc := hdiff'.comp_hasDerivAt (0 : ℝ) hline
  rw [fderiv_spatialDirection_eq_dSpace i (hφ.differentiable (by decide) z)] at hc
  exact hc

lemma hasDerivAt_time_of_zero {n : ℕ} {F : SpaceTime n → ℝ} {F' : ℝ} {z : SpaceTime n}
    (h : HasDerivAt (fun s : ℝ => F (z.1 + s, z.2)) F' 0) :
    HasDerivAt (fun s : ℝ => F (s, z.2)) F' z.1 := by
  have hsub : HasDerivAt (fun u : ℝ => u - z.1) 1 z.1 := by simpa using (hasDerivAt_id z.1).sub_const z.1
  have h0 : HasDerivAt (fun s : ℝ => F (z.1 + s, z.2)) F' (z.1 - z.1) := by rwa [sub_self]
  have hc := HasDerivAt.comp (h₂ := fun s : ℝ => F (z.1 + s, z.2)) (h := fun u : ℝ => u - z.1) z.1 h0 hsub
  rw [mul_one] at hc
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [Function.comp_def]
  rw [add_sub_cancel]

lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => (f s) ^ 2) (2 * f x * f') x :=
  ((h.mul h).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)).congr_deriv
    (by ring)

lemma two_mul_le_young {α a b : ℝ} (hα : 0 < α) :
    2 * a * b ≤ α * a ^ 2 + (1 / α) * b ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt α * a - b / Real.sqrt α) ^ 2 := sq_nonneg _
  have hrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hexp : (Real.sqrt α * a - b / Real.sqrt α) ^ 2 = α * a ^ 2 - 2 * a * b + (1 / α) * b ^ 2 := by
    rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hα.le]
    have hmid : 2 * (Real.sqrt α * a) * (b / Real.sqrt α) = 2 * a * b := by field_simp [hrt.ne']
    rw [hmid]; ring
  linarith

-- Energy Estimate 1: Caccioppoli gradient estimate
lemma caccioppoli_gradient_estimate {n : ℕ}
    {Ω : Set (Space n)} {Q Q₃ Q₄ Q₅ : Set (SpaceTime n)}
    {A : Space n → Fin n → Fin n → ℝ} {u f : SpaceTime n → ℝ} {g : Fin n → SpaceTime n → ℝ}
    {ζ : SpaceTime n → ℝ} {ell M_ζ ε₀ : ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hε₀ : 0 < ε₀) (hM_ζ0 : 0 ≤ M_ζ)
    (hQ_open : IsOpen Q) (hQ₃_meas : MeasurableSet Q₃) (hQ₄_open : IsOpen Q₄) (hQ₅_meas : MeasurableSet Q₅)
    (hQ₃Q₄ : Q₃ ⊆ Q₄) (hQ₄Q₅ : Q₄ ⊆ Q₅) (hQ₅Q : Q₅ ⊆ Q)
    (hQ_snd : ∀ z ∈ Q, z.2 ∈ Ω)
    (hA_symm : ∀ x ∈ Ω, ∀ i j, A x i j = A x j i)
    (hA_lo : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j)
    (hA_hi : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i) ^ 2))
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : HasCompactSupport ζ) (hζ_sub : tsupport ζ ⊆ Q₄)
    (hζ_01 : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) (hζ_one : ∀ z ∈ Q₃, ζ z = 1)
    (hζ_dt : ∀ z, |dTime ζ z| ≤ M_ζ) (hζ_ds : ∀ i z, |dSpace i ζ z| ≤ M_ζ)
    (hbuf : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ Q₄, tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₅)
    (hu_lp : MemLp (Q.indicator u) 2 volume) (hu_int : Integrable (Q.indicator u) volume)
    (hf_lp : MemLp (Q.indicator f) 2 volume) (hf_int : Integrable (Q.indicator f) volume)
    (hg_lp : ∀ i : Fin n, MemLp (Q.indicator (g i)) 2 volume)
    (hg_int : ∀ i : Fin n, Integrable (Q.indicator (g i)) volume)
    (hF_lp : ∀ i : Fin n, MemLp (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) 2 volume)
    (hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume)
    (hwd : ∀ i : Fin n, OMA.S_mo_436545.WeakDerivative Q (OMA.S_mo_436545.spatialDirection i) u (g i))
    (hsol : OMA.S_mo_436545.IsSolution Q A u f g) :
    (∑ i : Fin n, ∫ z in Q₃, (g i z) ^ 2) ≤
      (2 / ell) * (M_ζ + 1 / 2 + 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) *
        ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
  let u₀ := Q.indicator u
  let f₀ := Q.indicator f
  let g₀ : Fin n → SpaceTime n → ℝ := fun i => Q.indicator (g i)
  let F₀ : Fin n → SpaceTime n → ℝ := fun i => Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)
  have ⟨hζ_dt_sub, hζ_ds_sub, _, hζ_dt_cont, hζ_ds_cont, _, _⟩ :=
    cutoff_exists_deriv_bounds hζ_cd hζ_supp
  -- Identity for each 0 < ε < ε₀
  have hid_eps : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * mollify n ε u₀ z * mollify n ε u₀ z) +
        ∑ i : Fin n,
          ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * mollify n ε u₀ z * mollify n ε (F₀ i) z) +
           (∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε (g₀ i) z * mollify n ε (F₀ i) z)) =
        ∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε u₀ z * mollify n ε f₀ z := by
    intro ε hε hε_lt
    let uε := mollify n ε u₀
    let fε := mollify n ε f₀
    let gε : Fin n → SpaceTime n → ℝ := fun i => mollify n ε (g₀ i)
    let Fε : Fin n → SpaceTime n → ℝ := fun i => mollify n ε (F₀ i)
    have huε_cont : Continuous uε := mollify_continuous hε hu_int
    have hfε_cont : Continuous fε := mollify_continuous hε hf_int
    have hgε_cont : ∀ i, Continuous (gε i) := fun i => mollify_continuous hε (hg_int i)
    have hFε_cont : ∀ i, Continuous (Fε i) := fun i => mollify_continuous hε (hF_int i)
    have hdt_u_cont : Continuous (dTime uε) := dTime_mollify_continuous hε hu_int
    have hds_F_cont : ∀ i, Continuous (dSpace i (Fε i)) := fun i => dSpace_mollify_continuous hε (hF_int i) i
    have hpt_pde : ∀ z : SpaceTime n,
        (ζ z) ^ 2 * uε z * dTime uε z - ∑ i : Fin n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z =
          (ζ z) ^ 2 * uε z * fε z := by
      intro z
      by_cases hz : z ∈ Q₄
      · have hpde := mollify_pde hQ_open.measurableSet hQ₅_meas hQ₅Q hε hu_int hF_int hsol (hbuf ε hε hε_lt z hz)
        have hmul := congrArg (fun t => (ζ z) ^ 2 * uε z * t) hpde
        rw [mul_sub, Finset.mul_sum] at hmul
        exact hmul
      · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hζ_sub h))
        simp [hζ0]
    have hint_t : Integrable (fun z : SpaceTime n => (ζ z) ^ 2 * uε z * dTime uε z) volume :=
      (((hζ_cd.continuous.pow 2).mul huε_cont).mul hdt_u_cont).integrable_of_hasCompactSupport
        (hasCompactSupport_and_tsupport_subset hζ_supp (fun z h0 => by simp [h0])).1
    have hint_s : ∀ i : Fin n, Integrable (fun z : SpaceTime n => (ζ z) ^ 2 * uε z * dSpace i (Fε i) z) volume :=
      fun i => (((hζ_cd.continuous.pow 2).mul huε_cont).mul (hds_F_cont i)).integrable_of_hasCompactSupport
        (hasCompactSupport_and_tsupport_subset hζ_supp (fun z h0 => by simp [h0])).1
    have hint_eq : (∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dTime uε z) -
        ∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z =
        ∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * fε z := by
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_s i),
          ← integral_sub hint_t (integrable_finsetSum Finset.univ (fun i _ => hint_s i))]
      exact integral_congr_ae (ae_of_all _ hpt_pde)
    -- Time IBP: ∫ ζ^2 u_ε (dTime u_ε) = -∫ ζ (dTime ζ) u_ε^2
    have htime_ibp : (∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dTime uε z) =
        -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * uε z * uε z) := by
      have ⟨hG_supp_t, hG_sub_t⟩ := hasCompactSupport_and_tsupport_subset hζ_supp
        (f := fun z => (1 / 2 : ℝ) * (ζ z) ^ 2) (fun z h0 => by simp [h0])
      have hibp := integral_mul_dTime_eq_neg hQ₄_open
        (F := fun z => (uε z) ^ 2) (F' := fun z => 2 * uε z * dTime uε z)
        (G := fun z => (1 / 2 : ℝ) * (ζ z) ^ 2) (G' := fun z => ζ z * dTime ζ z)
        (huε_cont.pow 2).continuousOn ((continuous_const.mul huε_cont).mul hdt_u_cont).continuousOn
        (fun z _ => by
          have hd : HasDerivAt (fun s => uε (z.1 + s, z.2)) (dTime uε z) 0 := by
            dsimp only [uε]; rw [dTime_mollify_eq hε hu_int z]; exact mollify_hasDerivAt_time hε hu_int z
          have hp : HasDerivAt (fun s => (uε (z.1 + s, z.2)) ^ 2) (2 * uε z * dTime uε z) 0 :=
            (hasDerivAt_sq_fun hd).congr_deriv (by simp only [add_zero, Prod.mk.eta])
          exact hasDerivAt_time_of_zero (F := fun w => (uε w) ^ 2) hp)
        (continuous_const.mul (hζ_cd.continuous.pow 2))
        (hζ_cd.continuous.mul hζ_dt_cont)
        hG_supp_t (hG_sub_t.trans hζ_sub)
        (fun z => by
          have hd0 := contDiff_hasDerivAt_time hζ_cd z
          have hd : HasDerivAt (fun s => (1 / 2 : ℝ) * (ζ (z.1 + s, z.2)) ^ 2) (ζ z * dTime ζ z) 0 :=
            ((hasDerivAt_sq_fun hd0).const_mul (1 / 2 : ℝ)).congr_deriv (by simp only [add_zero, Prod.mk.eta]; ring)
          exact hasDerivAt_time_of_zero (F := fun w => (1 / 2 : ℝ) * (ζ w) ^ 2) hd)
      have hlhs : (∫ z : SpaceTime n, (2 * uε z * dTime uε z) * ((1 / 2 : ℝ) * (ζ z) ^ 2)) =
          ∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dTime uε z :=
        integral_congr_ae (ae_of_all _ fun z => by ring)
      have hrhs : (∫ z : SpaceTime n, (uε z) ^ 2 * (ζ z * dTime ζ z)) =
          ∫ z : SpaceTime n, (ζ z * dTime ζ z) * uε z * uε z :=
        integral_congr_ae (ae_of_all _ fun z => by ring)
      rw [hlhs, hrhs] at hibp
      exact hibp
    -- Space IBP for each i
    have hspace_ibp : ∀ i : Fin n,
        -(∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z) =
          (∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * uε z * Fε i z) +
          (∫ z : SpaceTime n, ((ζ z) ^ 2) * gε i z * Fε i z) := by
      intro i
      let G : SpaceTime n → ℝ := fun z => (ζ z) ^ 2 * uε z
      let G' : SpaceTime n → ℝ := fun z => 2 * ζ z * dSpace i ζ z * uε z + (ζ z) ^ 2 * dSpace i uε z
      have ⟨hG_supp, hG_sub0⟩ := hasCompactSupport_and_tsupport_subset hζ_supp (f := G) (fun z h0 => by simp [G, h0])
      have hG_sub : tsupport G ⊆ Q₄ := hG_sub0.trans hζ_sub
      have hG_deriv : ∀ z : SpaceTime n,
          HasDerivAt (fun s : ℝ => G (z.1, z.2 + s • EuclideanSpace.single i 1)) (G' z) 0 := by
        intro z
        have hd0 := contDiff_hasDerivAt_space hζ_cd i z
        have hd1 : HasDerivAt (fun s : ℝ => (ζ (z.1, z.2 + s • EuclideanSpace.single i 1)) ^ 2)
            (2 * ζ z * dSpace i ζ z) 0 :=
          (hasDerivAt_sq_fun hd0).congr_deriv (by simp only [zero_smul, add_zero, Prod.mk.eta])
        have hd2 : HasDerivAt (fun s : ℝ => uε (z.1, z.2 + s • EuclideanSpace.single i 1))
            (dSpace i uε z) 0 := by
          change HasDerivAt (fun s : ℝ => mollify n ε u₀ (z.1, z.2 + s • EuclideanSpace.single i 1))
            (dSpace i (mollify n ε u₀) z) 0
          rw [dSpace_mollify_eq hε hu_int i z]
          exact mollify_hasDerivAt_space hε hu_int i z
        exact ((hd1.mul hd2).congr_deriv (by simp [G'])).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => rfl)
      have hibp := integral_mul_dSpace_eq_neg i hQ₄_open
        (F := Fε i) (F' := dSpace i (Fε i)) (G := G) (G' := G')
        (hFε_cont i).continuousOn (hds_F_cont i).continuousOn
        (fun z _ => by
          dsimp only [Fε]; rw [dSpace_mollify_eq hε (hF_int i) i z]; exact mollify_hasDerivAt_space hε (hF_int i) i z)
        ((hζ_cd.continuous.pow 2).mul huε_cont)
        (((continuous_const.mul hζ_cd.continuous).mul (hζ_ds_cont i)).mul huε_cont |>.add
          ((hζ_cd.continuous.pow 2).mul (dSpace_mollify_continuous hε hu_int i)))
        hG_supp hG_sub hG_deriv
      have hlhs : (∫ z : SpaceTime n, dSpace i (Fε i) z * G z) =
          ∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z :=
        integral_congr_ae (ae_of_all _ fun z => by dsimp only [G]; ring)
      rw [hlhs] at hibp
      have hneg : -(∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z) =
          ∫ z : SpaceTime n, Fε i z * G' z := by linarith
      rw [hneg]
      have hint1 : Integrable (fun z : SpaceTime n => (2 * ζ z * dSpace i ζ z) * uε z * Fε i z) volume :=
        ((((continuous_const.mul hζ_cd.continuous).mul (hζ_ds_cont i)).mul huε_cont).mul (hFε_cont i)).integrable_of_hasCompactSupport
          (hasCompactSupport_and_tsupport_subset hζ_supp (fun z h0 => by simp [h0])).1
      have hint2 : Integrable (fun z : SpaceTime n => ((ζ z) ^ 2) * gε i z * Fε i z) volume :=
        (((hζ_cd.continuous.pow 2).mul (hgε_cont i)).mul (hFε_cont i)).integrable_of_hasCompactSupport
          (hasCompactSupport_and_tsupport_subset hζ_supp (fun z h0 => by simp [h0])).1
      rw [← integral_add hint1 hint2]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [G']
      by_cases hz : z ∈ Q₄
      · have hds_eq : dSpace i uε z = gε i z :=
          mollify_weakDeriv_space i hQ_open.measurableSet hε hu_int (hwd i)
            ((hbuf ε hε hε_lt z hz).trans hQ₅Q)
        rw [hds_eq]; ring
      · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hζ_sub h))
        simp [hζ0]
    rw [htime_ibp] at hint_eq
    have hsum_neg : -(∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * uε z * dSpace i (Fε i) z) =
        ∑ i : Fin n, ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * uε z * Fε i z) +
          (∫ z : SpaceTime n, ((ζ z) ^ 2) * gε i z * Fε i z)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hspace_ibp i
    linarith
  -- Pass to the limit ε → 0+
  have hlim_eq :
      -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * u₀ z * u₀ z) +
        ∑ i : Fin n,
          ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z) +
           (∫ z : SpaceTime n, ((ζ z) ^ 2) * g₀ i z * F₀ i z)) =
        ∫ z : SpaceTime n, ((ζ z) ^ 2) * u₀ z * f₀ z := by
    have h_ev_u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (mollify n ε u₀) 2 volume := by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε hu_lp).1
    have h_ev_f : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (mollify n ε f₀) 2 volume := by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε hf_lp).1
    have h_ev_g : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (mollify n ε (g₀ i)) 2 volume := fun i => by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε (hg_lp i)).1
    have h_ev_F : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (mollify n ε (F₀ i)) 2 volume := fun i => by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε (hF_lp i)).1
    have hζ_abs : ∀ z, |ζ z| ≤ 1 := fun z => by rw [abs_of_nonneg (hζ_01 z).1]; exact (hζ_01 z).2
    have ht_lhs1 : Tendsto (fun ε : ℝ => -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * mollify n ε u₀ z * mollify n ε u₀ z))
        (𝓝[>] 0) (𝓝 (-(∫ z : SpaceTime n, (ζ z * dTime ζ z) * u₀ z * u₀ z))) := by
      refine Tendsto.neg (tendsto_integral_mul_of_L2 (b := fun z => ζ z * dTime ζ z) (B := M_ζ)
        (hζ_cd.continuous.mul hζ_dt_cont)
        (fun z => by rw [abs_mul]; exact (mul_le_mul (hζ_abs z) (hζ_dt z) (abs_nonneg _) zero_le_one).trans (by linarith))
        hM_ζ0 hu_lp hu_lp h_ev_u h_ev_u (mollify_tendsto_L2 hu_lp) (mollify_tendsto_L2 hu_lp))
    have ht_lhs2 : Tendsto (fun ε : ℝ => ∑ i : Fin n,
          ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * mollify n ε u₀ z * mollify n ε (F₀ i) z) +
           (∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε (g₀ i) z * mollify n ε (F₀ i) z)))
        (𝓝[>] 0) (𝓝 (∑ i : Fin n,
          ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z) +
           (∫ z : SpaceTime n, ((ζ z) ^ 2) * g₀ i z * F₀ i z)))) := by
      refine tendsto_finset_sum Finset.univ fun i _ => Tendsto.add ?_ ?_
      · exact tendsto_integral_mul_of_L2 (b := fun z => 2 * ζ z * dSpace i ζ z) (B := 2 * M_ζ)
          ((continuous_const.mul hζ_cd.continuous).mul (hζ_ds_cont i))
          (fun z => by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : 2 * |ζ z| ≤ 2 := by linarith [hζ_abs z]
            exact (mul_le_mul h1 (hζ_ds i z) (abs_nonneg _) (by norm_num)).trans (by linarith))
          (by linarith) hu_lp (hF_lp i) h_ev_u (h_ev_F i)
          (mollify_tendsto_L2 hu_lp) (mollify_tendsto_L2 (hF_lp i))
      · exact tendsto_integral_mul_of_L2 (b := fun z => (ζ z) ^ 2) (B := 1) (hζ_cd.continuous.pow 2)
          (fun z => by
            rw [abs_of_nonneg (sq_nonneg _)]
            nlinarith [(hζ_01 z).1, (hζ_01 z).2])
          zero_le_one (hg_lp i) (hF_lp i) (h_ev_g i) (h_ev_F i)
          (mollify_tendsto_L2 (hg_lp i)) (mollify_tendsto_L2 (hF_lp i))
    have ht_rhs : Tendsto (fun ε : ℝ => ∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε u₀ z * mollify n ε f₀ z)
        (𝓝[>] 0) (𝓝 (∫ z : SpaceTime n, ((ζ z) ^ 2) * u₀ z * f₀ z)) :=
      tendsto_integral_mul_of_L2 (b := fun z => (ζ z) ^ 2) (B := 1) (hζ_cd.continuous.pow 2)
        (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hζ_01 z).1, (hζ_01 z).2])
        zero_le_one hu_lp hf_lp h_ev_u h_ev_f (mollify_tendsto_L2 hu_lp) (mollify_tendsto_L2 hf_lp)
    have hev_eq : (fun ε : ℝ =>
        -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * mollify n ε u₀ z * mollify n ε u₀ z) +
          ∑ i : Fin n,
            ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * mollify n ε u₀ z * mollify n ε (F₀ i) z) +
             (∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε (g₀ i) z * mollify n ε (F₀ i) z))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => ∫ z : SpaceTime n, ((ζ z) ^ 2) * mollify n ε u₀ z * mollify n ε f₀ z) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε ⟨hε1, hε2⟩
      exact hid_eps ε hε1 hε2
    exact tendsto_nhds_unique ((ht_lhs1.add ht_lhs2).congr' hev_eq) ht_rhs
  -- Now algebraic absorption on the limit identity
  have hint_prod : ∀ {b p q : SpaceTime n → ℝ} {B : ℝ},
      Continuous b → (∀ z, |b z| ≤ B) → 0 ≤ B → MemLp p 2 volume → MemLp q 2 volume →
      Integrable (fun z : SpaceTime n => b z * p z * q z) volume := by
    intro b p q B hb hbd hB hp hq
    refine ((hp.integrable_mul hq).abs.const_mul B).mono'
      ((hb.aestronglyMeasurable.mul hp.aestronglyMeasurable).mul hq.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul (p z) (q z), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hζ_abs : ∀ z, |ζ z| ≤ 1 := fun z => by rw [abs_of_nonneg (hζ_01 z).1]; exact (hζ_01 z).2
  have hζ2_abs : ∀ z, |(ζ z) ^ 2| ≤ 1 := fun z => by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [(hζ_01 z).1, (hζ_01 z).2]
  have hint_A : ∀ i : Fin n, Integrable (fun z : SpaceTime n => ((ζ z) ^ 2) * g₀ i z * F₀ i z) volume :=
    fun i => hint_prod (b := fun z => (ζ z) ^ 2) (hζ_cd.continuous.pow 2) hζ2_abs zero_le_one (hg_lp i) (hF_lp i)
  have hint_B : ∀ i : Fin n, Integrable (fun z : SpaceTime n => (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z) volume :=
    fun i => hint_prod (b := fun z => 2 * ζ z * dSpace i ζ z) (B := 2 * M_ζ)
      ((continuous_const.mul hζ_cd.continuous).mul (hζ_ds_cont i))
      (fun z => by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : 2 * |ζ z| ≤ 2 := by linarith [hζ_abs z]
        exact (mul_le_mul h1 (hζ_ds i z) (abs_nonneg _) (by norm_num)))
      (mul_nonneg (by norm_num) hM_ζ0) hu_lp (hF_lp i)
  have hint_t : Integrable (fun z : SpaceTime n => (ζ z * dTime ζ z) * u₀ z * u₀ z) volume :=
    hint_prod (b := fun z => ζ z * dTime ζ z) (hζ_cd.continuous.mul hζ_dt_cont)
      (fun z => by
        rw [abs_mul]
        exact (mul_le_mul (hζ_abs z) (hζ_dt z) (abs_nonneg _) zero_le_one).trans_eq (one_mul M_ζ))
      hM_ζ0 hu_lp hu_lp
  have hint_f : Integrable (fun z : SpaceTime n => ((ζ z) ^ 2) * u₀ z * f₀ z) volume :=
    hint_prod (b := fun z => (ζ z) ^ 2) (hζ_cd.continuous.pow 2) hζ2_abs zero_le_one hu_lp hf_lp
  have hint_g2 : ∀ i : Fin n, Integrable (fun z : SpaceTime n => (ζ z) ^ 2 * (g₀ i z) ^ 2) volume := fun i => by
    have h := hint_prod (b := fun z => (ζ z) ^ 2) (hζ_cd.continuous.pow 2) hζ2_abs zero_le_one (hg_lp i) (hg_lp i)
    refine h.congr (ae_of_all _ fun z => by ring)
  have hint_u2 : Integrable (fun z : SpaceTime n => (u₀ z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_lp.aestronglyMeasurable).mp hu_lp
  have hint_f2 : Integrable (fun z : SpaceTime n => (f₀ z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hf_lp.aestronglyMeasurable).mp hf_lp
  -- Pointwise inequality at every z
  have hpt_ineq : ∀ z : SpaceTime n,
      (ell / 2) * (∑ i : Fin n, (ζ z) ^ 2 * (g₀ i z) ^ 2) ≤
        (-(ζ z * dTime ζ z) * u₀ z * u₀ z +
          ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z) -
          (ζ z) ^ 2 * u₀ z * f₀ z) +
        (M_ζ + 1 / 2 + 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * ((u₀ z) ^ 2 + (f₀ z) ^ 2) := by
    intro z
    by_cases hz : z ∈ Q₄
    · have hz5 : z ∈ Q₅ := hQ₄Q₅ hz
      have hzQ : z ∈ Q := hQ₅Q hz5
      have hzΩ : z.2 ∈ Ω := hQ_snd z hzQ
      have hF_val : ∀ i, F₀ i z = ∑ j : Fin n, A z.2 i j * g₀ j z := fun i => by
        simp only [F₀, g₀, Set.indicator_of_mem hz5, Set.indicator_of_mem hzQ]
      have hA_bd : ∀ i j, |A z.2 i j| ≤ ell⁻¹ := fun i j =>
        elliptic_entry_bound hell (hA_symm z.2 hzΩ) (hA_lo z.2 hzΩ) (hA_hi z.2 hzΩ) i j
      -- Ellipticity lower bound
      have hell_z : ell * (∑ i : Fin n, (ζ z) ^ 2 * (g₀ i z) ^ 2) ≤
          ∑ i : Fin n, (ζ z) ^ 2 * g₀ i z * F₀ i z := by
        have h1 := hA_lo z.2 hzΩ (fun i => ζ z * g₀ i z)
        have hlhs : ell * (∑ i : Fin n, (ζ z * g₀ i z) ^ 2) = ell * (∑ i : Fin n, (ζ z) ^ 2 * (g₀ i z) ^ 2) := by
          congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        have hrhs : (∑ i : Fin n, ∑ j : Fin n, A z.2 i j * (ζ z * g₀ i z) * (ζ z * g₀ j z)) =
            ∑ i : Fin n, (ζ z) ^ 2 * g₀ i z * F₀ i z := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hF_val i, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      -- Cross term bound
      have hcross_z : |∑ i : Fin n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z| ≤
          (ell / 2) * (∑ j : Fin n, (ζ z) ^ 2 * (g₀ j z) ^ 2) +
            (2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * (u₀ z) ^ 2 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hα_pos : 0 < ell / (2 * (n : ℝ)) := div_pos hell (by positivity)
        have hterm : ∀ i j : Fin n,
            |(2 * ζ z * dSpace i ζ z) * u₀ z * (A z.2 i j * g₀ j z)| ≤
              (ell / (2 * (n : ℝ))) * ((ζ z) ^ 2 * (g₀ j z) ^ 2) +
              (2 * (n : ℝ) * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * (u₀ z) ^ 2 := by
          intro i j
          have hyoung : 2 * |ζ z * g₀ j z| * |dSpace i ζ z * A z.2 i j * u₀ z| ≤
              (ell / (2 * (n : ℝ))) * |ζ z * g₀ j z| ^ 2 +
              (2 * (n : ℝ) / ell) * |dSpace i ζ z * A z.2 i j * u₀ z| ^ 2 := by
            have hy := two_mul_le_young (a := |ζ z * g₀ j z|) (b := |dSpace i ζ z * A z.2 i j * u₀ z|) hα_pos
            have hinv : 1 / (ell / (2 * (n : ℝ))) = 2 * (n : ℝ) / ell := by field_simp [hell.ne', hn_pos.ne']
            rwa [hinv] at hy
          have hlhs_eq : |(2 * ζ z * dSpace i ζ z) * u₀ z * (A z.2 i j * g₀ j z)| =
              2 * |ζ z * g₀ j z| * |dSpace i ζ z * A z.2 i j * u₀ z| := by
            have : (2 * ζ z * dSpace i ζ z) * u₀ z * (A z.2 i j * g₀ j z) =
                2 * (ζ z * g₀ j z) * (dSpace i ζ z * A z.2 i j * u₀ z) := by ring
            rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsq1 : |ζ z * g₀ j z| ^ 2 = (ζ z) ^ 2 * (g₀ j z) ^ 2 := by rw [sq_abs]; ring
          have hsq2 : |dSpace i ζ z * A z.2 i j * u₀ z| ^ 2 ≤ M_ζ ^ 2 * ell⁻¹ ^ 2 * (u₀ z) ^ 2 := by
            rw [sq_abs]
            have h1 : (dSpace i ζ z) ^ 2 ≤ M_ζ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hζ_ds i z) 2
            have h2 : (A z.2 i j) ^ 2 ≤ ell⁻¹ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA_bd i j) 2
            have h3 : (dSpace i ζ z) ^ 2 * (A z.2 i j) ^ 2 ≤ M_ζ ^ 2 * ell⁻¹ ^ 2 :=
              mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
            have heq : (dSpace i ζ z * A z.2 i j * u₀ z) ^ 2 = (dSpace i ζ z) ^ 2 * (A z.2 i j) ^ 2 * (u₀ z) ^ 2 := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          rw [hlhs_eq]
          calc
            2 * |ζ z * g₀ j z| * |dSpace i ζ z * A z.2 i j * u₀ z|
              ≤ (ell / (2 * (n : ℝ))) * ((ζ z) ^ 2 * (g₀ j z) ^ 2) +
                (2 * (n : ℝ) / ell) * (M_ζ ^ 2 * ell⁻¹ ^ 2 * (u₀ z) ^ 2) := by
                rw [← hsq1]
                exact hyoung.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq2 (by positivity)))
            _ = (ell / (2 * (n : ℝ))) * ((ζ z) ^ 2 * (g₀ j z) ^ 2) +
                (2 * (n : ℝ) * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * (u₀ z) ^ 2 := by ring
        calc
          |∑ i : Fin n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z|
            ≤ ∑ i : Fin n, |(2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(2 * ζ z * dSpace i ζ z) * u₀ z * (A z.2 i j * g₀ j z)| := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [hF_val i, Finset.mul_sum]
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n,
                ((ell / (2 * (n : ℝ))) * ((ζ z) ^ 2 * (g₀ j z) ^ 2) +
                 (2 * (n : ℝ) * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * (u₀ z) ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
          _ = (ell / 2) * (∑ j : Fin n, (ζ z) ^ 2 * (g₀ j z) ^ 2) +
                (2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * (u₀ z) ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              field_simp [hn_pos.ne']
      have htime_z : |(ζ z * dTime ζ z) * u₀ z * u₀ z| ≤ M_ζ * (u₀ z) ^ 2 := by
        have heq : (ζ z * dTime ζ z) * u₀ z * u₀ z = (ζ z * dTime ζ z) * (u₀ z) ^ 2 := by ring
        rw [heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (u₀ z))]
        have h1 : |ζ z| * |dTime ζ z| ≤ M_ζ :=
          (mul_le_mul (hζ_abs z) (hζ_dt z) (abs_nonneg _) zero_le_one).trans_eq (one_mul M_ζ)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg (u₀ z))
      have hf_z : |(ζ z) ^ 2 * u₀ z * f₀ z| ≤ (1 / 2 : ℝ) * ((u₀ z) ^ 2 + (f₀ z) ^ 2) := by
        have h1 : |(ζ z) ^ 2 * u₀ z * f₀ z| ≤ |u₀ z| * |f₀ z| := by
          rw [abs_mul, abs_mul]
          calc
            |(ζ z) ^ 2| * |u₀ z| * |f₀ z| ≤ 1 * |u₀ z| * |f₀ z| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hζ2_abs z) (abs_nonneg _)) (abs_nonneg _)
            _ = |u₀ z| * |f₀ z| := by ring
        have h2 : |u₀ z| * |f₀ z| ≤ (1 / 2 : ℝ) * ((u₀ z) ^ 2 + (f₀ z) ^ 2) := by
          nlinarith [sq_nonneg (|u₀ z| - |f₀ z|), sq_abs (u₀ z), sq_abs (f₀ z)]
        exact h1.trans h2
      have hcross_lo := (abs_le.mp hcross_z).1
      have htime_hi := (abs_le.mp htime_z).2
      have hf_hi := (abs_le.mp hf_z).2
      have hsum_split : (∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z)) =
          (∑ i : Fin n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z) + ∑ i : Fin n, (ζ z) ^ 2 * g₀ i z * F₀ i z :=
        Finset.sum_add_distrib
      rw [hsum_split]
      nlinarith [sq_nonneg (u₀ z), sq_nonneg (f₀ z),
                 show (0 : ℝ) ≤ 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell by positivity]
    · have hζ0 : ζ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hζ_sub h))
      simp [hζ0]
      exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- Integrate hpt_ineq over SpaceTime n
  have hint_lhs : Integrable (fun z : SpaceTime n => (ell / 2) * ∑ i : Fin n, (ζ z) ^ 2 * (g₀ i z) ^ 2) volume :=
    (integrable_finsetSum Finset.univ fun i _ => hint_g2 i).const_mul (ell / 2)
  have hint_mid : Integrable (fun z : SpaceTime n =>
      (-(ζ z * dTime ζ z) * u₀ z * u₀ z +
        ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z) -
        (ζ z) ^ 2 * u₀ z * f₀ z)) volume := by
    have h1 : Integrable (fun z : SpaceTime n => -(ζ z * dTime ζ z) * u₀ z * u₀ z) volume := by
      have heq : (fun z : SpaceTime n => -(ζ z * dTime ζ z) * u₀ z * u₀ z) =
          fun z => -((ζ z * dTime ζ z) * u₀ z * u₀ z) := funext fun z => by ring
      rw [heq]; exact hint_t.neg
    have h2 : Integrable (fun z : SpaceTime n =>
        ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z)) volume :=
      integrable_finsetSum Finset.univ fun i _ => (hint_B i).add (hint_A i)
    exact (h1.add h2).sub hint_f
  have hint_rhs2 : Integrable (fun z : SpaceTime n =>
      (M_ζ + 1 / 2 + 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) * ((u₀ z) ^ 2 + (f₀ z) ^ 2)) volume :=
    (hint_u2.add hint_f2).const_mul _
  have hint_mono := integral_mono hint_lhs (hint_mid.add hint_rhs2) hpt_ineq
  simp only [Pi.add_apply] at hint_mono
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_g2 i),
      integral_add hint_mid hint_rhs2] at hint_mono
  have hmid_zero : (∫ z : SpaceTime n,
      (-(ζ z * dTime ζ z) * u₀ z * u₀ z +
        ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z) -
        (ζ z) ^ 2 * u₀ z * f₀ z)) = 0 := by
    have h1 : Integrable (fun z : SpaceTime n => -(ζ z * dTime ζ z) * u₀ z * u₀ z) volume := by
      have heq : (fun z : SpaceTime n => -(ζ z * dTime ζ z) * u₀ z * u₀ z) =
          fun z => -((ζ z * dTime ζ z) * u₀ z * u₀ z) := funext fun z => by ring
      rw [heq]; exact hint_t.neg
    have hint_BA : ∀ i : Fin n, Integrable (fun z : SpaceTime n =>
        (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z) volume :=
      fun i => (hint_B i).add (hint_A i)
    have h2 : Integrable (fun z : SpaceTime n =>
        ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z)) volume :=
      integrable_finsetSum Finset.univ fun i _ => hint_BA i
    have h12 : Integrable (fun z : SpaceTime n =>
        -(ζ z * dTime ζ z) * u₀ z * u₀ z +
          ∑ i : Fin n, ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z)) volume :=
      h1.add h2
    rw [integral_sub h12 hint_f, integral_add h1 h2,
        MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_BA i)]
    have hneg_eq : (∫ z : SpaceTime n, -(ζ z * dTime ζ z) * u₀ z * u₀ z) =
        -(∫ z : SpaceTime n, (ζ z * dTime ζ z) * u₀ z * u₀ z) := by
      rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun z => by ring)
    have hsum_eq : (∑ i : Fin n, ∫ z : SpaceTime n,
        ((2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z + (ζ z) ^ 2 * g₀ i z * F₀ i z)) =
        ∑ i : Fin n, ((∫ z : SpaceTime n, (2 * ζ z * dSpace i ζ z) * u₀ z * F₀ i z) +
          (∫ z : SpaceTime n, (ζ z) ^ 2 * g₀ i z * F₀ i z)) :=
      Finset.sum_congr rfl fun i _ => integral_add (hint_B i) (hint_A i)
    rw [hneg_eq, hsum_eq]
    linarith [hlim_eq]
  rw [hmid_zero, zero_add, integral_const_mul, integral_add hint_u2 hint_f2] at hint_mono
  have hu2_eq : (∫ z : SpaceTime n, (u₀ z) ^ 2) = ∫ z in Q, (u z) ^ 2 := by
    rw [← MeasureTheory.integral_indicator hQ_open.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q <;> simp [u₀, hz])
  have hf2_eq : (∫ z : SpaceTime n, (f₀ z) ^ 2) = ∫ z in Q, (f z) ^ 2 := by
    rw [← MeasureTheory.integral_indicator hQ_open.measurableSet]
    exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q <;> simp [f₀, hz])
  have hQ₃_le : (∑ i : Fin n, ∫ z in Q₃, (g i z) ^ 2) ≤ ∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * (g₀ i z) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← MeasureTheory.integral_indicator hQ₃_meas]
    have hg3_int : Integrable (Q₃.indicator (fun z : SpaceTime n => (g i z) ^ 2)) volume := by
      have hsq : Integrable (fun z : SpaceTime n => (g₀ i z) ^ 2) volume :=
        (memLp_two_iff_integrable_sq (hg_lp i).aestronglyMeasurable).mp (hg_lp i)
      refine (hsq.indicator hQ₃_meas).congr (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q₃
      · simp [g₀, Set.indicator_of_mem hz, Set.indicator_of_mem (hQ₅Q (hQ₄Q₅ (hQ₃Q₄ hz)))]
      · simp [Set.indicator_of_notMem hz]
    refine integral_mono hg3_int (hint_g2 i) fun z => ?_
    by_cases hz : z ∈ Q₃
    · simp [g₀, Set.indicator_of_mem hz, Set.indicator_of_mem (hQ₅Q (hQ₄Q₅ (hQ₃Q₄ hz))), hζ_one z hz]
    · simp only [Set.indicator_of_notMem hz]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hu2_eq, hf2_eq] at hint_mono
  have hdiv : (∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * (g₀ i z) ^ 2) ≤
      (2 / ell) * (M_ζ + 1 / 2 + 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell) *
        ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hint_mono (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hell.le)
    have hcancel : (2 / ell) * ((ell / 2) * ∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * (g₀ i z) ^ 2) =
        ∑ i : Fin n, ∫ z : SpaceTime n, (ζ z) ^ 2 * (g₀ i z) ^ 2 := by
      field_simp [hell.ne']
    rw [hcancel] at hmul
    linarith
  exact hQ₃_le.trans hdiv

-- Pure-algebra pointwise Young inequality for Energy Estimate 2
lemma time_pointwise_young {n : ℕ} {ell M_η ηv dηt ut fv Ev : ℝ}
    {dηs gv Vv dRv : Fin n → ℝ} {M : Fin n → Fin n → ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hM_η0 : 0 ≤ M_η)
    (hη_01 : 0 ≤ ηv ∧ ηv ≤ 1) (hη_dt : |dηt| ≤ M_η) (hη_ds : ∀ i, |dηs i| ≤ M_η)
    (hM_bd : ∀ i j, |M i j| ≤ ell⁻¹)
    (hV_eq : ∀ i, Vv i = ∑ j : Fin n, M i j * gv j)
    (hE_nn : 0 ≤ Ev) (hE_hi : Ev ≤ ell⁻¹ * ∑ j : Fin n, (gv j) ^ 2) :
    (1 / 2 : ℝ) * (ηv ^ 2 * ut ^ 2) ≤
      (ηv ^ 2 * ut ^ 2 - ηv * dηt * Ev + (∑ i : Fin n, 2 * ηv * dηs i * Vv i * ut) -
        ηv ^ 2 * ut * (fv + ∑ i : Fin n, dRv i)) +
      (2 * fv ^ 2 + 2 * (n : ℝ) * (∑ i : Fin n, (dRv i) ^ 2) +
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gv j) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη_abs : |ηv| ≤ 1 := by rw [abs_of_nonneg hη_01.1]; exact hη_01.2
  have hterm_E : |ηv * dηt * Ev| ≤ M_η * ell⁻¹ * ∑ j : Fin n, (gv j) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hE_nn]
    have h1 : |ηv| * |dηt| ≤ M_η := (mul_le_mul hη_abs hη_dt (abs_nonneg _) zero_le_one).trans_eq (one_mul M_η)
    calc
      |ηv| * |dηt| * Ev ≤ M_η * (ell⁻¹ * ∑ j : Fin n, (gv j) ^ 2) := mul_le_mul h1 hE_hi hE_nn hM_η0
      _ = M_η * ell⁻¹ * ∑ j : Fin n, (gv j) ^ 2 := by ring
  have hV_sq : ∀ i : Fin n, (Vv i) ^ 2 ≤ (n : ℝ) * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2 := by
    intro i
    rw [hV_eq i]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin n => M i j * gv j)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    calc
      (∑ j : Fin n, M i j * gv j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, (M i j * gv j) ^ 2 := hcs
      _ ≤ (n : ℝ) * ∑ j : Fin n, ell⁻¹ ^ 2 * (gv j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (Nat.cast_nonneg n)
          rw [mul_pow]
          have h1 : (M i j) ^ 2 ≤ ell⁻¹ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd i j) 2
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (n : ℝ) * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2 := by rw [← Finset.mul_sum]; ring
  have hterm_V : |∑ i : Fin n, 2 * ηv * dηs i * Vv i * ut| ≤
      (1 / 4 : ℝ) * (ηv ^ 2 * ut ^ 2) +
        (4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gv j) ^ 2 := by
    have h1 : ∀ i : Fin n, |2 * ηv * dηs i * Vv i * ut| ≤
        (1 / (4 * (n : ℝ))) * (ηv ^ 2 * ut ^ 2) +
          4 * (n : ℝ) ^ 2 * M_η ^ 2 * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2 := by
      intro i
      have hy : 2 * |ηv * ut| * |dηs i * Vv i| ≤
          (1 / (4 * (n : ℝ))) * (ηv * ut) ^ 2 + (4 * (n : ℝ)) * (dηs i * Vv i) ^ 2 := by
        have hy0 := two_mul_le_young (a := |ηv * ut|) (b := |dηs i * Vv i|)
          (by positivity : (0 : ℝ) < 1 / (4 * (n : ℝ)))
        have hinv : 1 / (1 / (4 * (n : ℝ))) = 4 * (n : ℝ) := by field_simp [hn_pos.ne']
        rw [hinv, sq_abs, sq_abs] at hy0
        exact hy0
      have hlhs : |2 * ηv * dηs i * Vv i * ut| = 2 * |ηv * ut| * |dηs i * Vv i| := by
        have : 2 * ηv * dηs i * Vv i * ut = 2 * (ηv * ut) * (dηs i * Vv i) := by ring
        rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hds2 : (dηs i) ^ 2 ≤ M_η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hη_ds i) 2
      have h2 : (dηs i * Vv i) ^ 2 ≤ M_η ^ 2 * ((n : ℝ) * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2) := by
        rw [mul_pow]; exact mul_le_mul hds2 (hV_sq i) (sq_nonneg _) (sq_nonneg _)
      rw [hlhs]
      calc
        2 * |ηv * ut| * |dηs i * Vv i|
          ≤ (1 / (4 * (n : ℝ))) * (ηv * ut) ^ 2 +
            (4 * (n : ℝ)) * (M_η ^ 2 * ((n : ℝ) * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2)) :=
            hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity)))
        _ = (1 / (4 * (n : ℝ))) * (ηv ^ 2 * ut ^ 2) +
            4 * (n : ℝ) ^ 2 * M_η ^ 2 * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2 := by ring
    calc
      |∑ i : Fin n, 2 * ηv * dηs i * Vv i * ut|
        ≤ ∑ i : Fin n, |2 * ηv * dηs i * Vv i * ut| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ((1 / (4 * (n : ℝ))) * (ηv ^ 2 * ut ^ 2) +
            4 * (n : ℝ) ^ 2 * M_η ^ 2 * ell⁻¹ ^ 2 * ∑ j : Fin n, (gv j) ^ 2) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (1 / 4 : ℝ) * (ηv ^ 2 * ut ^ 2) +
            (4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gv j) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_pos.ne']
  have hterm_rhs : |ηv ^ 2 * ut * (fv + ∑ i : Fin n, dRv i)| ≤
      (1 / 4 : ℝ) * (ηv ^ 2 * ut ^ 2) + 2 * fv ^ 2 + 2 * (n : ℝ) * ∑ i : Fin n, (dRv i) ^ 2 := by
    have h1 : |ηv ^ 2 * ut * (fv + ∑ i : Fin n, dRv i)| ≤
        (1 / 4 : ℝ) * (ηv * ut) ^ 2 + (ηv * (fv + ∑ i : Fin n, dRv i)) ^ 2 := by
      have heq : ηv ^ 2 * ut * (fv + ∑ i : Fin n, dRv i) = (ηv * ut) * (ηv * (fv + ∑ i : Fin n, dRv i)) := by ring
      rw [heq, abs_mul]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * |ηv * ut| - |ηv * (fv + ∑ i : Fin n, dRv i)|),
                 sq_abs (ηv * ut), sq_abs (ηv * (fv + ∑ i : Fin n, dRv i))]
    have hη2_le : ηv ^ 2 ≤ 1 := by nlinarith [hη_01.1, hη_01.2]
    have h2 : (ηv * (fv + ∑ i : Fin n, dRv i)) ^ 2 ≤ (fv + ∑ i : Fin n, dRv i) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (fv + ∑ i : Fin n, dRv i)]
    have h3 : (fv + ∑ i : Fin n, dRv i) ^ 2 ≤ 2 * fv ^ 2 + 2 * (∑ i : Fin n, dRv i) ^ 2 := by
      nlinarith [sq_nonneg (fv - ∑ i : Fin n, dRv i)]
    have h4 : (∑ i : Fin n, dRv i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (dRv i) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := dRv)
      simpa using this
    nlinarith
  have hE_hi' := (abs_le.mp hterm_E).2
  have hV_lo := (abs_le.mp hterm_V).1
  have hR_hi := (abs_le.mp hterm_rhs).2
  linarith

-- Energy Estimate 2: Time-derivative estimate
lemma time_derivative_estimate {n : ℕ}
    {Ω U₂ U₃ K₃ : Set (Space n)} {I₂ I₃ : Set ℝ} {Q Q₁ Q₃ Q₅ : Set (SpaceTime n)}
    {A : Space n → Fin n → Fin n → ℝ} {u f : SpaceTime n → ℝ} {g : Fin n → SpaceTime n → ℝ}
    {η : SpaceTime n → ℝ} {ell M_A M_η r ε : ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hr : 0 < r) (hε : 0 < ε) (hε_r : (n : ℝ) * (ε / 2) ≤ r)
    (hM_A0 : 0 ≤ M_A) (hM_η0 : 0 ≤ M_η)
    (hΩ : IsOpen Ω) (hI₂ : IsOpen I₂) (hU₂ : IsOpen U₂)
    (hQ_open : IsOpen Q) (hQ₁_meas : MeasurableSet Q₁) (hQ₃_meas : MeasurableSet Q₃) (hQ₅_meas : MeasurableSet Q₅)
    (hK₃Ω : K₃ ⊆ Ω) (hU₃K₃ : U₃ ⊆ K₃) (hQ₃_eq : Q₃ = I₃ ×ˢ U₃)
    (hQ₁Q₂ : Q₁ ⊆ I₂ ×ˢ U₂) (hQ₂Q₃ : I₂ ×ˢ U₂ ⊆ Q₃) (hQ₃Q₅ : Q₃ ⊆ Q₅) (hQ₅Q : Q₅ ⊆ Q)
    (hcb : ∀ x ∈ U₂, Metric.closedBall x r ⊆ U₃)
    (hbuf_supp : ∀ z ∈ I₂ ×ˢ U₂, tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₃)
    (hbuf : ∀ z ∈ I₂ ×ˢ U₂, ∀ y : SpaceTime n,
      (ρ_eps n ε (z - y) ≠ 0 ∨ ∃ i : Fin n, dSpace_ρ n ε i (z - y) ≠ 0) → y ∈ Q₃)
    (hA_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hA_symm : ∀ x ∈ Ω, ∀ i j, A x i j = A x j i)
    (hA_lo : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j)
    (hA_hi : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i) ^ 2))
    (hM_A : ∀ x ∈ K₃, ∀ i j k : Fin n, |dSpaceA k (fun y => A y i j) x| ≤ M_A)
    (hη_cd : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ I₂ ×ˢ U₂)
    (hη_01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hη_one : ∀ z ∈ Q₁, η z = 1)
    (hη_dt : ∀ z, |dTime η z| ≤ M_η) (hη_ds : ∀ i z, |dSpace i η z| ≤ M_η)
    (hu_int : Integrable (Q.indicator u) volume)
    (hf_lp : MemLp (Q.indicator f) 2 volume) (hf_int : Integrable (Q.indicator f) volume)
    (hg_lp : ∀ j : Fin n, MemLp (Q.indicator (g j)) 2 volume)
    (hg_int : ∀ j : Fin n, Integrable (Q.indicator (g j)) volume)
    (hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume)
    (hwd : ∀ i : Fin n, OMA.S_mo_436545.WeakDerivative Q (OMA.S_mo_436545.spatialDirection i) u (g i))
    (hsol : OMA.S_mo_436545.IsSolution Q A u f g) :
    let C_F := 2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)
    (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2) ≤
      (4 + 2 * M_η * ell⁻¹ + 8 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2 + 4 * (n : ℝ) ^ 2 * C_F) *
        ((∫ z in Q, (f z) ^ 2) + ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) := by
  intro C_F
  let Q₂ := I₂ ×ˢ U₂
  have hQ₂_open : IsOpen Q₂ := hI₂.prod hU₂
  have hQ₂_snd : ∀ z ∈ Q₂, z.2 ∈ Ω := fun z hz =>
    hK₃Ω (hU₃K₃ (hcb z.2 hz.2 (Metric.mem_closedBall_self hr.le)))
  let u₀ := Q.indicator u
  let f₀ := Q.indicator f
  let g₀ : Fin n → SpaceTime n → ℝ := fun j => Q.indicator (g j)
  let F₀ : Fin n → SpaceTime n → ℝ := fun i => Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)
  let uε := mollify n ε u₀
  let fε := mollify n ε f₀
  let gε : Fin n → SpaceTime n → ℝ := fun j => mollify n ε (g₀ j)
  let Fε : Fin n → SpaceTime n → ℝ := fun i => mollify n ε (F₀ i)
  let V : Fin n → SpaceTime n → ℝ := fun i z => ∑ j : Fin n, A z.2 i j * gε j z
  let V' : Fin n → SpaceTime n → ℝ := fun i z =>
    ∑ j : Fin n, (dSpaceA i (fun x => A x i j) z.2 * gε j z + A z.2 i j * dSpace i (gε j) z)
  let dR : Fin n → SpaceTime n → ℝ := fun i z => dSpace i (Fε i) z - V' i z
  have ⟨_, _, _, hη_dt_cont, hη_ds_cont, _, _⟩ := cutoff_exists_deriv_bounds hη_cd hη_supp
  have hdt_u_cont : Continuous (dTime uε) := dTime_mollify_continuous hε hu_int
  have hds_u_cont : ∀ i, Continuous (dSpace i uε) := fun i => dSpace_mollify_continuous hε hu_int i
  have hdtds_u_cont : ∀ i, Continuous (dTime (dSpace i uε)) := fun i => dTime_dSpace_mollify_continuous hε hu_int i
  have hgε_cont : ∀ j, Continuous (gε j) := fun j => mollify_continuous hε (hg_int j)
  have hfε_cont : Continuous fε := mollify_continuous hε hf_int
  have hV_cont : ∀ i, ContinuousOn (V i) Q₂ := fun i =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      ((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₂_snd).mul (hgε_cont j).continuousOn
  have hV'_cont : ∀ i, ContinuousOn (V' i) Q₂ := fun i =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      (((continuousOn_dSpaceA hΩ (hA_smooth i j) i).comp continuousOn_snd hQ₂_snd).mul (hgε_cont j).continuousOn).add
      (((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₂_snd).mul
        (dSpace_mollify_continuous hε (hg_int j) i).continuousOn)
  have hV_deriv : ∀ i, ∀ z ∈ Q₂,
      HasDerivAt (fun s : ℝ => V i (z.1, z.2 + s • EuclideanSpace.single i 1)) (V' i z) 0 := by
    intro i z hz
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hzΩ : z.2 ∈ Ω := hQ₂_snd z hz
    have hA_d : HasDerivAt (fun s : ℝ => A (z.2 + s • EuclideanSpace.single i 1) i j)
        (dSpaceA i (fun x => A x i j) z.2) 0 := by
      have hdiff := ((hA_smooth i j).contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by decide)
      have hline : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z.2
      have hfx : HasFDerivAt (fun x => A x i j) (fderiv ℝ (fun x => A x i j) z.2)
          (z.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by simpa using hdiff.hasFDerivAt
      have hc := hfx.comp_hasDerivAt (0 : ℝ) hline
      rw [fderiv_eq_dSpaceA hΩ (hA_smooth i j) hzΩ i] at hc
      simpa [Function.comp_def] using hc
    have hg_d : HasDerivAt (fun s : ℝ => gε j (z.1, z.2 + s • EuclideanSpace.single i 1))
        (dSpace i (gε j) z) 0 := by
      change HasDerivAt (fun s => mollify n ε (g₀ j) (z.1, z.2 + s • EuclideanSpace.single i 1))
        (dSpace i (mollify n ε (g₀ j)) z) 0
      rw [dSpace_mollify_eq hε (hg_int j) i z]
      exact mollify_hasDerivAt_space hε (hg_int j) i z
    simpa [Pi.mul_def] using hA_d.mul hg_d
  have hgε_eq_dsu : ∀ z ∈ Q₂, ∀ j : Fin n, gε j z = dSpace j uε z := fun z hz j =>
    (mollify_weakDeriv_space j hQ_open.measurableSet hε hu_int (hwd j)
      ((hbuf_supp z hz).trans (hQ₃Q₅.trans hQ₅Q))).symm
  -- Step 1: Multiply PDE by η^2 * dTime uε and integrate
  have hpt_pde : ∀ z : SpaceTime n,
      (η z) ^ 2 * (dTime uε z) ^ 2 - ∑ i : Fin n, V' i z * ((η z) ^ 2 * dTime uε z) =
        (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z) := by
    intro z
    by_cases hz : z ∈ Q₂
    · have hpde := mollify_pde hQ_open.measurableSet hQ₅_meas hQ₅Q hε hu_int hF_int hsol
        ((hbuf_supp z hz).trans hQ₃Q₅)
      have hsum_dR : (∑ i : Fin n, dSpace i (Fε i) z) = (∑ i : Fin n, V' i z) + ∑ i : Fin n, dR i z := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [dR]; ring
      have hpde2 : dTime uε z - ∑ i : Fin n, V' i z = fε z + ∑ i : Fin n, dR i z := by
        change dTime uε z - ∑ i : Fin n, dSpace i (Fε i) z = fε z at hpde
        linarith
      have hmul := congrArg (fun t => (η z) ^ 2 * dTime uε z * t) hpde2
      rw [mul_sub, Finset.mul_sum] at hmul
      have hlhs1 : (η z) ^ 2 * dTime uε z * dTime uε z = (η z) ^ 2 * (dTime uε z) ^ 2 := by ring
      have hlhs2 : (∑ i : Fin n, (η z) ^ 2 * dTime uε z * V' i z) =
          ∑ i : Fin n, V' i z * ((η z) ^ 2 * dTime uε z) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs1, hlhs2] at hmul
      exact hmul
    · have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hη_sub h))
      simp [hη0]
  have hint_cont_van : ∀ {φ : SpaceTime n → ℝ}, ContinuousOn φ Q₂ → (∀ z, η z = 0 → φ z = 0) →
      Integrable φ volume := by
    intro φ hφ_c hvan
    have hcont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Q₂
      · exact hφ_c.continuousAt (hQ₂_open.mem_nhds hz)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hη_sub h))] with w hw
        exact (hvan w (image_eq_zero_of_notMem_tsupport hw)).symm
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_and_tsupport_subset hη_supp hvan).1
  have hint_lhs1 : Integrable (fun z : SpaceTime n => (η z) ^ 2 * (dTime uε z) ^ 2) volume :=
    hint_cont_van ((hη_cd.continuous.pow 2).mul (hdt_u_cont.pow 2)).continuousOn (fun z h0 => by simp [h0])
  have hint_Vi : ∀ i : Fin n, Integrable (fun z : SpaceTime n => V' i z * ((η z) ^ 2 * dTime uε z)) volume :=
    fun i => hint_cont_van ((hV'_cont i).mul ((hη_cd.continuous.pow 2).mul hdt_u_cont).continuousOn)
      (fun z h0 => by simp [h0])
  have hint_eq1 : (∫ z : SpaceTime n, (η z) ^ 2 * (dTime uε z) ^ 2) -
      ∑ i : Fin n, ∫ z : SpaceTime n, V' i z * ((η z) ^ 2 * dTime uε z) =
      ∫ z : SpaceTime n, (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z) := by
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_Vi i),
        ← integral_sub hint_lhs1 (integrable_finsetSum Finset.univ (fun i _ => hint_Vi i))]
    exact integral_congr_ae (ae_of_all _ hpt_pde)
  -- Step 2: Spatial IBP on each V' i z * (η^2 * dTime uε)
  have hspace_ibp : ∀ i : Fin n,
      -(∫ z : SpaceTime n, V' i z * ((η z) ^ 2 * dTime uε z)) =
        (∫ z : SpaceTime n, 2 * η z * dSpace i η z * V i z * dTime uε z) +
        (∫ z : SpaceTime n, (η z) ^ 2 * V i z * dSpace i (dTime uε) z) := by
    intro i
    let G : SpaceTime n → ℝ := fun z => (η z) ^ 2 * dTime uε z
    let G' : SpaceTime n → ℝ := fun z => 2 * η z * dSpace i η z * dTime uε z + (η z) ^ 2 * dSpace i (dTime uε) z
    have ⟨hG_supp, hG_sub0⟩ := hasCompactSupport_and_tsupport_subset hη_supp (f := G) (fun z h0 => by simp [G, h0])
    have hG_deriv : ∀ z : SpaceTime n,
        HasDerivAt (fun s : ℝ => G (z.1, z.2 + s • EuclideanSpace.single i 1)) (G' z) 0 := by
      intro z
      have hd0 := contDiff_hasDerivAt_space hη_cd i z
      have hd1 : HasDerivAt (fun s : ℝ => (η (z.1, z.2 + s • EuclideanSpace.single i 1)) ^ 2)
          (2 * η z * dSpace i η z) 0 :=
        (hasDerivAt_sq_fun hd0).congr_deriv (by simp only [zero_smul, add_zero, Prod.mk.eta])
      have hd2 : HasDerivAt (fun s : ℝ => dTime uε (z.1, z.2 + s • EuclideanSpace.single i 1))
          (dSpace i (dTime uε) z) 0 := by
        have h1 := dTime_mollify_hasDerivAt_space hε hu_int i z
        have heq : conv (dTime_dSpace_ρ n ε i) u₀ z = dSpace i (dTime uε) z := by
          change conv (dTime_dSpace_ρ n ε i) u₀ z =
            deriv (fun s : ℝ => dTime (mollify n ε u₀) (z.1, z.2 + s • EuclideanSpace.single i 1)) 0
          exact h1.deriv.symm
        rwa [heq] at h1
      exact ((hd1.mul hd2).congr_deriv (by simp [G'])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => rfl)
    have hdsdt_cont : Continuous (dSpace i (dTime uε)) := by
      have heq : dSpace i (dTime uε) = dTime (dSpace i uε) :=
        funext fun z => (dTime_dSpace_mollify_comm hε hu_int i z).symm
      rw [heq]; exact hdtds_u_cont i
    have hibp := integral_mul_dSpace_eq_neg i hQ₂_open (F := V i) (F' := V' i) (G := G) (G' := G')
      (hV_cont i) (hV'_cont i) (hV_deriv i)
      ((hη_cd.continuous.pow 2).mul hdt_u_cont)
      ((((continuous_const.mul hη_cd.continuous).mul (hη_ds_cont i)).mul hdt_u_cont).add
        ((hη_cd.continuous.pow 2).mul hdsdt_cont))
      hG_supp (hG_sub0.trans hη_sub) hG_deriv
    have hneg : -(∫ z : SpaceTime n, V' i z * ((η z) ^ 2 * dTime uε z)) =
        ∫ z : SpaceTime n, V i z * G' z := by dsimp only [G] at hibp; linarith
    rw [hneg]
    have hint1 : Integrable (fun z : SpaceTime n => 2 * η z * dSpace i η z * V i z * dTime uε z) volume :=
      hint_cont_van ((((continuous_const.mul hη_cd.continuous).mul (hη_ds_cont i)).continuousOn.mul (hV_cont i)).mul
        hdt_u_cont.continuousOn) (fun z h0 => by simp [h0])
    have hint2 : Integrable (fun z : SpaceTime n => (η z) ^ 2 * V i z * dSpace i (dTime uε) z) volume :=
      hint_cont_van (((hη_cd.continuous.pow 2).continuousOn.mul (hV_cont i)).mul hdsdt_cont.continuousOn)
        (fun z h0 => by simp [h0])
    rw [← integral_add hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [G']; ring)
  -- Step 3: Time IBP on ∑ i, (η z)^2 * V i z * dSpace i (dTime uε) z
  let E : SpaceTime n → ℝ := fun z => ∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace i uε z * dSpace j uε z
  let E' : SpaceTime n → ℝ := fun z =>
    2 * ∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace j uε z * dTime (dSpace i uε) z
  have hE_cont : ContinuousOn E Q₂ :=
    continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
      (((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₂_snd).mul (hds_u_cont i).continuousOn).mul
        (hds_u_cont j).continuousOn
  have hE'_cont : ContinuousOn E' Q₂ :=
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_finsetSum Finset.univ fun j _ =>
      (((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₂_snd).mul (hds_u_cont j).continuousOn).mul
        (hdtds_u_cont i).continuousOn)
  have hE_deriv : ∀ z ∈ Q₂, HasDerivAt (fun s : ℝ => E (s, z.2)) (E' z) z.1 := by
    intro z hz
    have hzΩ : z.2 ∈ Ω := hQ₂_snd z hz
    have hd0 : HasDerivAt (fun s : ℝ => E (z.1 + s, z.2))
        (∑ i : Fin n, ∑ j : Fin n, A z.2 i j *
          (dTime (dSpace i uε) z * dSpace j uε z + dSpace i uε z * dTime (dSpace j uε) z)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hdi : HasDerivAt (fun s : ℝ => dSpace i uε (z.1 + s, z.2)) (dTime (dSpace i uε) z) 0 := by
        have h1 := dSpace_mollify_hasDerivAt_time hε hu_int i z
        have heq : conv (dTime_dSpace_ρ n ε i) u₀ z = dTime (dSpace i uε) z := by
          change conv (dTime_dSpace_ρ n ε i) u₀ z =
            deriv (fun s : ℝ => dSpace i (mollify n ε u₀) (z.1 + s, z.2)) 0
          exact h1.deriv.symm
        rwa [heq] at h1
      have hdj : HasDerivAt (fun s : ℝ => dSpace j uε (z.1 + s, z.2)) (dTime (dSpace j uε) z) 0 := by
        have h1 := dSpace_mollify_hasDerivAt_time hε hu_int j z
        have heq : conv (dTime_dSpace_ρ n ε j) u₀ z = dTime (dSpace j uε) z := by
          change conv (dTime_dSpace_ρ n ε j) u₀ z =
            deriv (fun s : ℝ => dSpace j (mollify n ε u₀) (z.1 + s, z.2)) 0
          exact h1.deriv.symm
        rwa [heq] at h1
      have hprod := (hdi.mul hdj).const_mul (A z.2 i j)
      have hprod' : HasDerivAt (fun s : ℝ => A z.2 i j * dSpace i uε (z.1 + s, z.2) * dSpace j uε (z.1 + s, z.2))
          (A z.2 i j * (dTime (dSpace i uε) z * dSpace j uε (z.1 + 0, z.2) +
            dSpace i uε (z.1 + 0, z.2) * dTime (dSpace j uε) z)) 0 :=
        hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.mul_apply]; ring)
      exact hprod'.congr_deriv (by simp only [add_zero, Prod.mk.eta])
    have hsym_eq : (∑ i : Fin n, ∑ j : Fin n, A z.2 i j *
        (dTime (dSpace i uε) z * dSpace j uε z + dSpace i uε z * dTime (dSpace j uε) z)) = E' z := by
      have hsplit : (∑ i : Fin n, ∑ j : Fin n, A z.2 i j *
          (dTime (dSpace i uε) z * dSpace j uε z + dSpace i uε z * dTime (dSpace j uε) z)) =
          (∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace j uε z * dTime (dSpace i uε) z) +
          (∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace i uε z * dTime (dSpace j uε) z) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hswap : (∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace i uε z * dTime (dSpace j uε) z) =
          ∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace j uε z * dTime (dSpace i uε) z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hA_symm z.2 hzΩ j i]
      rw [hsplit, hswap]; dsimp only [E']; ring
    rw [hsym_eq] at hd0
    exact hasDerivAt_time_of_zero (F := E) hd0
  have htime_E_ibp :
      (∑ i : Fin n, ∫ z : SpaceTime n, (η z) ^ 2 * V i z * dSpace i (dTime uε) z) =
        -(∫ z : SpaceTime n, η z * dTime η z * E z) := by
    have ⟨hG_supp, hG_sub0⟩ := hasCompactSupport_and_tsupport_subset hη_supp
      (f := fun z => (1 / 2 : ℝ) * (η z) ^ 2) (fun z h0 => by simp [h0])
    have hibp := integral_mul_dTime_eq_neg hQ₂_open (F := E) (F' := E')
      (G := fun z => (1 / 2 : ℝ) * (η z) ^ 2) (G' := fun z => η z * dTime η z)
      hE_cont hE'_cont hE_deriv
      (continuous_const.mul (hη_cd.continuous.pow 2)) (hη_cd.continuous.mul hη_dt_cont)
      hG_supp (hG_sub0.trans hη_sub)
      (fun z => by
        have hd0 := contDiff_hasDerivAt_time hη_cd z
        have hd : HasDerivAt (fun s => (1 / 2 : ℝ) * (η (z.1 + s, z.2)) ^ 2) (η z * dTime η z) 0 :=
          ((hasDerivAt_sq_fun hd0).const_mul (1 / 2 : ℝ)).congr_deriv (by simp only [add_zero, Prod.mk.eta]; ring)
        exact hasDerivAt_time_of_zero (F := fun w => (1 / 2 : ℝ) * (η w) ^ 2) hd)
    have hint_Vds : ∀ i : Fin n, Integrable (fun z : SpaceTime n => (η z) ^ 2 * V i z * dSpace i (dTime uε) z) volume := by
      intro i
      have hdsdt_cont : Continuous (dSpace i (dTime uε)) := by
        have heq : dSpace i (dTime uε) = dTime (dSpace i uε) :=
          funext fun z => (dTime_dSpace_mollify_comm hε hu_int i z).symm
        rw [heq]; exact hdtds_u_cont i
      exact hint_cont_van (((hη_cd.continuous.pow 2).continuousOn.mul (hV_cont i)).mul hdsdt_cont.continuousOn)
        (fun z h0 => by simp [h0])
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_Vds i)]
    have hlhs_eq : (∫ z : SpaceTime n, ∑ i : Fin n, (η z) ^ 2 * V i z * dSpace i (dTime uε) z) =
        ∫ z : SpaceTime n, E' z * ((1 / 2 : ℝ) * (η z) ^ 2) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q₂
      · dsimp only [E', V]
        have h1 : (∑ i : Fin n, (η z) ^ 2 * (∑ j : Fin n, A z.2 i j * gε j z) * dSpace i (dTime uε) z) =
            (η z) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, A z.2 i j * dSpace j uε z * dTime (dSpace i uε) z := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [Finset.mul_sum, Finset.sum_mul]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgε_eq_dsu z hz j, dTime_dSpace_mollify_comm hε hu_int i z]
          ring
        rw [h1]; ring
      · have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hη_sub h))
        simp [hη0]
    have hrhs_eq : (∫ z : SpaceTime n, E z * (η z * dTime η z)) =
        ∫ z : SpaceTime n, η z * dTime η z * E z :=
      integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [hlhs_eq, hibp, hrhs_eq]
  -- Combine Steps 1-3 into master energy identity
  have hmaster : (∫ z : SpaceTime n, (η z) ^ 2 * (dTime uε z) ^ 2) =
      (∫ z : SpaceTime n, η z * dTime η z * E z) -
        (∑ i : Fin n, ∫ z : SpaceTime n, 2 * η z * dSpace i η z * V i z * dTime uε z) +
        (∫ z : SpaceTime n, (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) := by
    have hsum_neg : -(∑ i : Fin n, ∫ z : SpaceTime n, V' i z * ((η z) ^ 2 * dTime uε z)) =
        (∑ i : Fin n, ∫ z : SpaceTime n, 2 * η z * dSpace i η z * V i z * dTime uε z) +
        (∑ i : Fin n, ∫ z : SpaceTime n, (η z) ^ 2 * V i z * dSpace i (dTime uε) z) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hspace_ibp i
    linarith [hint_eq1, hsum_neg, htime_E_ibp]
  -- Step 4: Pointwise Young absorption on Q₂ (via time_pointwise_young)
  have hpt_bd : ∀ z ∈ Q₂,
      (1 / 2 : ℝ) * ((η z) ^ 2 * (dTime uε z) ^ 2) ≤
        ((η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
          (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
          (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) +
        (2 * (fε z) ^ 2 + 2 * (n : ℝ) * (∑ i : Fin n, (dR i z) ^ 2) +
          (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gε j z) ^ 2) := by
    intro z hz
    have hzΩ : z.2 ∈ Ω := hQ₂_snd z hz
    have hE_nn : 0 ≤ E z := (mul_nonneg hell.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
      (hA_lo z.2 hzΩ (fun i => dSpace i uε z))
    have hE_hi : E z ≤ ell⁻¹ * ∑ j : Fin n, (gε j z) ^ 2 := by
      have h1 := hA_hi z.2 hzΩ (fun i => dSpace i uε z)
      have h2 : (∑ i : Fin n, (dSpace i uε z) ^ 2) = ∑ j : Fin n, (gε j z) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [hgε_eq_dsu z hz j]
      rwa [h2] at h1
    exact time_pointwise_young hn hell hM_η0 (hη_01 z) (hη_dt z) (fun i => hη_ds i z)
      (fun i j => elliptic_entry_bound hell (hA_symm z.2 hzΩ) (hA_lo z.2 hzΩ) (hA_hi z.2 hzΩ) i j)
      (fun _ => rfl) hE_nn hE_hi
  -- Step 5: Integrate hpt_bd over Q₂ and apply L^2 / Friedrichs bounds
  have hQ₂_sub_Q : Q₂ ⊆ Q := hQ₂Q₃.trans (hQ₃Q₅.trans hQ₅Q)
  have hfε_lp : MemLp fε 2 volume := (mollify_L2_le hε hf_lp).1
  have hgε_lp : ∀ j, MemLp (gε j) 2 volume := fun j => (mollify_L2_le hε (hg_lp j)).1
  have hfε_int2 : IntegrableOn (fun z : SpaceTime n => (fε z) ^ 2) Q₂ volume :=
    ((memLp_two_iff_integrable_sq hfε_lp.aestronglyMeasurable).mp hfε_lp).integrableOn
  have hgε_int2 : ∀ j, IntegrableOn (fun z : SpaceTime n => (gε j z) ^ 2) Q₂ volume := fun j =>
    ((memLp_two_iff_integrable_sq (hgε_lp j).aestronglyMeasurable).mp (hgε_lp j)).integrableOn
  have hfried := fun i : Fin n =>
    friedrichs_commutator_bound hΩ hI₂ hU₂ hK₃Ω hU₃K₃ hQ₃_eq hQ₂Q₃ hQ₃_meas hQ₃Q₅ hQ₅Q
      hr hε hε_r hcb hbuf hA_smooth hM_A0 hM_A hg_lp hg_int hF_int i
  have hdR_int2 : ∀ i : Fin n, IntegrableOn (fun z : SpaceTime n => (dR i z) ^ 2) Q₂ volume :=
    fun i => (hfried i).2.1
  have hdR_bd : ∀ i : Fin n,
      (∫ z in Q₂, (dR i z) ^ 2) ≤ C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 :=
    fun i => (hfried i).2.2
  have hint_mid_all : Integrable (fun z : SpaceTime n =>
      (η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
        (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
        (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) volume := by
    refine hint_cont_van ?_ (fun z h0 => by simp [h0])
    have hc1 : ContinuousOn (fun z : SpaceTime n => (η z) ^ 2 * (dTime uε z) ^ 2) Q₂ :=
      ((hη_cd.continuous.pow 2).mul (hdt_u_cont.pow 2)).continuousOn
    have hc2 : ContinuousOn (fun z : SpaceTime n => η z * dTime η z * E z) Q₂ :=
      (hη_cd.continuous.mul hη_dt_cont).continuousOn.mul hE_cont
    have hc3 : ContinuousOn (fun z : SpaceTime n => ∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) Q₂ :=
      continuousOn_finsetSum Finset.univ fun i _ =>
        ((((continuous_const.mul hη_cd.continuous).mul (hη_ds_cont i)).continuousOn.mul (hV_cont i)).mul
          hdt_u_cont.continuousOn)
    have hc4 : ContinuousOn (fun z : SpaceTime n => (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) Q₂ :=
      ((hη_cd.continuous.pow 2).mul hdt_u_cont).continuousOn.mul
        (hfε_cont.continuousOn.add (continuousOn_finsetSum Finset.univ fun i _ =>
          (dSpace_mollify_continuous hε (hF_int i) i).continuousOn.sub (hV'_cont i)))
    exact ((hc1.sub hc2).add hc3).sub hc4
  have hmid_zero : (∫ z in Q₂,
      ((η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
        (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
        (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z))) = 0 := by
    have hvan : ∀ z : SpaceTime n, z ∉ Q₂ →
        ((η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
          (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
          (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) = 0 := fun z hz => by
      have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hη_sub h))
      simp [hη0]
    have hset_eq : (∫ z in Q₂,
        ((η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
          (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
          (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z))) =
        ∫ z : SpaceTime n,
          ((η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
            (∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) -
            (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) := by
      rw [← MeasureTheory.integral_indicator hQ₂_open.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q₂
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, hvan z hz]
    rw [hset_eq]
    have hi2 : Integrable (fun z : SpaceTime n => η z * dTime η z * E z) volume :=
      hint_cont_van ((hη_cd.continuous.mul hη_dt_cont).continuousOn.mul hE_cont) (fun z h0 => by simp [h0])
    have hi3i : ∀ i : Fin n, Integrable (fun z : SpaceTime n => 2 * η z * dSpace i η z * V i z * dTime uε z) volume :=
      fun i => hint_cont_van
        ((((continuous_const.mul hη_cd.continuous).mul (hη_ds_cont i)).continuousOn.mul (hV_cont i)).mul
          hdt_u_cont.continuousOn) (fun z h0 => by simp [h0])
    have hi3 : Integrable (fun z : SpaceTime n => ∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) volume :=
      integrable_finsetSum Finset.univ fun i _ => hi3i i
    have hi4 : Integrable (fun z : SpaceTime n => (η z) ^ 2 * dTime uε z * (fε z + ∑ i : Fin n, dR i z)) volume :=
      hint_cont_van (((hη_cd.continuous.pow 2).mul hdt_u_cont).continuousOn.mul
        (hfε_cont.continuousOn.add (continuousOn_finsetSum Finset.univ fun i _ =>
          (dSpace_mollify_continuous hε (hF_int i) i).continuousOn.sub (hV'_cont i))))
        (fun z h0 => by simp [h0])
    have hi12 : Integrable (fun z : SpaceTime n => (η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z) volume :=
      hint_lhs1.sub hi2
    have hi123 : Integrable (fun z : SpaceTime n =>
        (η z) ^ 2 * (dTime uε z) ^ 2 - η z * dTime η z * E z +
          ∑ i : Fin n, 2 * η z * dSpace i η z * V i z * dTime uε z) volume :=
      hi12.add hi3
    rw [integral_sub hi123 hi4, integral_add hi12 hi3,
        integral_sub hint_lhs1 hi2, MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi3i i)]
    linarith [hmaster]
  have hrhs_int2 : IntegrableOn (fun z : SpaceTime n =>
      2 * (fε z) ^ 2 + 2 * (n : ℝ) * (∑ i : Fin n, (dR i z) ^ 2) +
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gε j z) ^ 2) Q₂ volume :=
    ((hfε_int2.const_mul 2).add ((integrable_finsetSum Finset.univ fun i _ => hdR_int2 i).const_mul (2 * (n : ℝ)))).add
      ((integrable_finsetSum Finset.univ fun j _ => hgε_int2 j).const_mul _)
  have hint_mono := setIntegral_mono_on (hint_lhs1.const_mul (1 / 2 : ℝ)).integrableOn
    (hint_mid_all.integrableOn.add hrhs_int2) hQ₂_open.measurableSet hpt_bd
  simp only [Pi.add_apply] at hint_mono
  rw [integral_const_mul, integral_add hint_mid_all.integrableOn hrhs_int2, hmid_zero, zero_add] at hint_mono
  have hrhs_split :
      (∫ z in Q₂, (2 * (fε z) ^ 2 + 2 * (n : ℝ) * (∑ i : Fin n, (dR i z) ^ 2) +
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gε j z) ^ 2)) =
      2 * (∫ z in Q₂, (fε z) ^ 2) + 2 * (n : ℝ) * (∑ i : Fin n, ∫ z in Q₂, (dR i z) ^ 2) +
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, ∫ z in Q₂, (gε j z) ^ 2 := by
    have ha : IntegrableOn (fun z : SpaceTime n => 2 * (fε z) ^ 2) Q₂ volume := hfε_int2.const_mul 2
    have hb : IntegrableOn (fun z : SpaceTime n => 2 * (n : ℝ) * ∑ i : Fin n, (dR i z) ^ 2) Q₂ volume :=
      (integrable_finsetSum Finset.univ fun i _ => hdR_int2 i).const_mul (2 * (n : ℝ))
    have hc : IntegrableOn (fun z : SpaceTime n =>
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, (gε j z) ^ 2) Q₂ volume :=
      (integrable_finsetSum Finset.univ fun j _ => hgε_int2 j).const_mul _
    have hab : IntegrableOn (fun z : SpaceTime n => 2 * (fε z) ^ 2 + 2 * (n : ℝ) * ∑ i : Fin n, (dR i z) ^ 2) Q₂ volume :=
      ha.add hb
    rw [integral_add hab hc, integral_add ha hb,
        integral_const_mul, integral_const_mul, integral_const_mul,
        MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hdR_int2 i),
        MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hgε_int2 j)]
  rw [hrhs_split] at hint_mono
  -- Bound ∫_{Q₂} fε^2 ≤ ∫_Q f^2 and ∫_{Q₂} gε_j^2 ≤ ∫_{Q₃} g_j^2
  have hf_bound : (∫ z in Q₂, (fε z) ^ 2) ≤ ∫ z in Q, (f z) ^ 2 := by
    have h1 := setIntegral_le_integral (s := Q₂)
      ((memLp_two_iff_integrable_sq hfε_lp.aestronglyMeasurable).mp hfε_lp)
      (ae_of_all _ fun _ => sq_nonneg _)
    have h2 := (mollify_L2_le hε hf_lp).2
    have h3 : (∫ z : SpaceTime n, (f₀ z) ^ 2) = ∫ z in Q, (f z) ^ 2 := by
      rw [← MeasureTheory.integral_indicator hQ_open.measurableSet]
      exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q <;> simp [f₀, hz])
    exact (h1.trans h2).trans_eq h3
  have hg_bound : ∀ j : Fin n, (∫ z in Q₂, (gε j z) ^ 2) ≤ ∫ z in Q₃, (g j z) ^ 2 := by
    intro j
    have hg3_lp : MemLp (Q₃.indicator (g j)) 2 volume := by
      have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
        funext y; by_cases hy : y ∈ Q₃
        · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hQ₅Q (hQ₃Q₅ hy))]
        · simp [Set.indicator_of_notMem hy]
      rw [hrew]; exact (hg_lp j).indicator hQ₃_meas
    have hcongr : (∫ z in Q₂, (gε j z) ^ 2) = ∫ z in Q₂, (mollify n ε (Q₃.indicator (g j)) z) ^ 2 := by
      refine setIntegral_congr_fun hQ₂_open.measurableSet fun z hz => ?_
      have h1 : gε j z = mollify n ε (Q₃.indicator (g j)) z :=
        conv_indicator_congr (hQ₃Q₅.trans hQ₅Q) (fun y hy => hbuf z hz y (Or.inl hy))
      rw [h1]
    rw [hcongr]
    have hmg := mollify_L2_le hε hg3_lp
    have h1 := setIntegral_le_integral (s := Q₂)
      ((memLp_two_iff_integrable_sq hmg.1.aestronglyMeasurable).mp hmg.1)
      (ae_of_all _ fun _ => sq_nonneg _)
    have h3 : (∫ z : SpaceTime n, (Q₃.indicator (g j) z) ^ 2) = ∫ z in Q₃, (g j z) ^ 2 := by
      rw [← MeasureTheory.integral_indicator hQ₃_meas]
      exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q₃ <;> simp [hz])
    exact (h1.trans hmg.2).trans_eq h3
  have hdR_sum_bd : (∑ i : Fin n, ∫ z in Q₂, (dR i z) ^ 2) ≤
      (n : ℝ) * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
    calc
      ∑ i : Fin n, ∫ z in Q₂, (dR i z) ^ 2
        ≤ ∑ _i : Fin n, (C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) :=
          Finset.sum_le_sum fun i _ => hdR_bd i
      _ = (n : ℝ) * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hQ₁_le : (∫ z in Q₁, (dTime uε z) ^ 2) ≤ ∫ z in Q₂, (η z) ^ 2 * (dTime uε z) ^ 2 := by
    have h1 : (∫ z in Q₁, (dTime uε z) ^ 2) = ∫ z in Q₁, (η z) ^ 2 * (dTime uε z) ^ 2 :=
      setIntegral_congr_fun hQ₁_meas fun z hz => by simp [hη_one z hz]
    rw [h1]
    exact setIntegral_mono_set hint_lhs1.integrableOn (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall hQ₁Q₂)
  have hnn_f : 0 ≤ ∫ z in Q, (f z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_g : 0 ≤ ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hCF_nn : 0 ≤ C_F := by
    dsimp only [C_F]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcoeff_g_nn : 0 ≤ M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2 := by positivity
  have hcomb : (1 / 2 : ℝ) * (∫ z in Q₂, (η z) ^ 2 * (dTime uε z) ^ 2) ≤
      2 * (∫ z in Q, (f z) ^ 2) +
        (2 * (n : ℝ) ^ 2 * C_F + M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) *
          ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
    have hsum_g : (∑ j : Fin n, ∫ z in Q₂, (gε j z) ^ 2) ≤ ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 :=
      Finset.sum_le_sum fun j _ => hg_bound j
    have h1 : 2 * (n : ℝ) * (∑ i : Fin n, ∫ z in Q₂, (dR i z) ^ 2) ≤
        2 * (n : ℝ) ^ 2 * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
      calc
        2 * (n : ℝ) * (∑ i : Fin n, ∫ z in Q₂, (dR i z) ^ 2)
          ≤ 2 * (n : ℝ) * ((n : ℝ) * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) :=
            mul_le_mul_of_nonneg_left hdR_sum_bd (by positivity)
        _ = 2 * (n : ℝ) ^ 2 * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by ring
    have h2 : (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * (∑ j : Fin n, ∫ z in Q₂, (gε j z) ^ 2) ≤
        (M_η * ell⁻¹ + 4 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_g hcoeff_g_nn
    linarith
  have h1 : (∫ z in Q₁, (dTime uε z) ^ 2) ≤
      4 * (∫ z in Q, (f z) ^ 2) +
        (4 * (n : ℝ) ^ 2 * C_F + 2 * M_η * ell⁻¹ + 8 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2) *
          ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by linarith
  have h2 : 0 ≤ 4 * (n : ℝ) ^ 2 * C_F := by positivity
  have h3 : 0 ≤ 2 * M_η * ell⁻¹ + 8 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2 := by positivity
  nlinarith

-- Pure-algebra pointwise Young inequality for Energy Estimate 3
lemma hessian_pointwise_young {n : ℕ} {ell M_A M_θ θv Hv : ℝ}
    {dθ gv : Fin n → ℝ} {M : Fin n → Fin n → ℝ} {dM : Fin n → Fin n → Fin n → ℝ}
    {Dg : Fin n → Fin n → ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hM_A0 : 0 ≤ M_A) (hM_θ0 : 0 ≤ M_θ)
    (hθ_01 : 0 ≤ θv ∧ θv ≤ 1) (hθ_ds : ∀ i, |dθ i| ≤ M_θ)
    (hM_bd : ∀ i j, |M i j| ≤ ell⁻¹) (hdM_bd : ∀ k i j, |dM k i j| ≤ M_A)
    (hM_lo : ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, M i j * ξ i * ξ j)
    (hDg_symm : ∀ k j, Dg k j = Dg j k) :
    let dV : Fin n → Fin n → ℝ := fun k i => ∑ j : Fin n, (dM k i j * gv j + M i j * Dg k j)
    let dW : Fin n → Fin n → ℝ := fun i k => 2 * θv * dθ i * gv k + θv ^ 2 * Dg i k
    let C_H := (n : ℝ) * M_θ + (n : ℝ) / ell
    let C_G := 2 * (n : ℝ) ^ 3 * M_A ^ 2 / ell + 8 * (n : ℝ) ^ 3 * M_θ ^ 2 * ell⁻¹ ^ 2 / ell +
        2 * (n : ℝ) ^ 2 * M_θ * M_A + M_θ
    (ell / 2) * (∑ k : Fin n, ∑ i : Fin n, θv ^ 2 * (Dg i k) ^ 2) ≤
      ((∑ k : Fin n, ∑ i : Fin n, dV k i * dW i k) + ∑ k : Fin n, Hv * dW k k) +
      (C_H * Hv ^ 2 + C_G * ∑ j : Fin n, (gv j) ^ 2) := by
  intro dV dW C_H C_G
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hθ_abs : |θv| ≤ 1 := by rw [abs_of_nonneg hθ_01.1]; exact hθ_01.2
  have hθ2_le : θv ^ 2 ≤ 1 := by nlinarith [hθ_01.1, hθ_01.2]
  let D : ℝ := ∑ k : Fin n, ∑ i : Fin n, θv ^ 2 * (Dg i k) ^ 2
  let G : ℝ := ∑ j : Fin n, (gv j) ^ 2
  -- Clean triple-sum identities (zero simp_rw!)
  have htsum1 : ∀ (c₁ c₂ : ℝ) (f : Fin n → Fin n → ℝ) (h : Fin n → ℝ),
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (c₁ * f k i + c₂ * h j)) =
        c₁ * (n : ℝ) * (∑ k : Fin n, ∑ i : Fin n, f k i) + c₂ * (n : ℝ) ^ 2 * (∑ j : Fin n, h j) := by
    intro c₁ c₂ f h
    have hinner : ∀ k i : Fin n, (∑ j : Fin n, (c₁ * f k i + c₂ * h j)) =
        (n : ℝ) * (c₁ * f k i) + c₂ * (∑ j : Fin n, h j) := fun k i => by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have htsum2 : ∀ (c₁ c₂ : ℝ) (f : Fin n → Fin n → ℝ) (h : Fin n → ℝ),
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (c₁ * f k j + c₂ * h k)) =
        c₁ * (n : ℝ) * (∑ k : Fin n, ∑ j : Fin n, f k j) + c₂ * (n : ℝ) ^ 2 * (∑ k : Fin n, h k) := by
    intro c₁ c₂ f h
    have hinner : ∀ k : Fin n, (∑ i : Fin n, ∑ j : Fin n, (c₁ * f k j + c₂ * h k)) =
        (n : ℝ) * (c₁ * ∑ j : Fin n, f k j) + (n : ℝ) ^ 2 * (c₂ * h k) := fun k => by
      have h1 : ∀ i : Fin n, (∑ j : Fin n, (c₁ * f k j + c₂ * h k)) =
          c₁ * (∑ j : Fin n, f k j) + (n : ℝ) * (c₂ * h k) := fun _ => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun i _ => h1 i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ => hinner k]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have htsum3 : ∀ (c : ℝ) (h : Fin n → ℝ),
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, c * (h k + h j)) =
        2 * c * (n : ℝ) ^ 2 * (∑ k : Fin n, h k) := by
    intro c h
    have h1 : ∀ k i : Fin n, (∑ j : Fin n, c * (h k + h j)) =
        (n : ℝ) * (c * h k) + c * (∑ j : Fin n, h j) := fun k _ => by
      have hr : (fun j : Fin n => c * (h k + h j)) = fun j => c * h k + c * h j := funext fun j => mul_add _ _ _
      rw [hr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
    have h2 : ∀ k : Fin n, (∑ i : Fin n, ∑ j : Fin n, c * (h k + h j)) =
        (n : ℝ) ^ 2 * (c * h k) + (n : ℝ) * (c * ∑ j : Fin n, h j) := fun k => by
      rw [Finset.sum_congr rfl fun i _ => h1 k i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ => h2 k]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Split dV k i * dW i k
  have hexpand : (∑ k : Fin n, ∑ i : Fin n, dV k i * dW i k) =
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * M i j * Dg i k * Dg j k) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * Dg i k * (dM k i j * gv j)) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (M i j * Dg j k)) +
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (dM k i j * gv j)) := by
    have hterm : ∀ k i : Fin n, dV k i * dW i k =
        (∑ j : Fin n, θv ^ 2 * M i j * Dg i k * Dg j k) +
        (∑ j : Fin n, θv ^ 2 * Dg i k * (dM k i j * gv j)) +
        (∑ j : Fin n, 2 * θv * dθ i * gv k * (M i j * Dg j k)) +
        (∑ j : Fin n, 2 * θv * dθ i * gv k * (dM k i j * gv j)) := fun k i => by
      dsimp only [dV, dW]
      rw [Finset.sum_mul]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hDg_symm k j]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have hlead : ell * D ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * M i j * Dg i k * Dg j k := by
    dsimp only [D]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hM_lo (fun i => θv * Dg i k)
    have hl : ell * (∑ i : Fin n, (θv * Dg i k) ^ 2) = ell * ∑ i : Fin n, θv ^ 2 * (Dg i k) ^ 2 := by
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have hr' : (∑ i : Fin n, ∑ j : Fin n, M i j * (θv * Dg i k) * (θv * Dg j k)) =
        ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * M i j * Dg i k * Dg j k :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hyoung : ∀ (α a b : ℝ), 0 < α → |a * b| ≤ α * a ^ 2 + b ^ 2 / (4 * α) := fun α a b hα => by
    have hsq : 0 ≤ (Real.sqrt α * |a| - |b| / (2 * Real.sqrt α)) ^ 2 := sq_nonneg _
    have hrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hcancel : Real.sqrt α * |a| * (|b| / (2 * Real.sqrt α)) = |a| * |b| / 2 := by field_simp [hrt.ne']
    have hsq2 : (|b| / (2 * Real.sqrt α)) ^ 2 = b ^ 2 / (4 * α) := by
      rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hα.le]; ring
    rw [abs_mul]
    nlinarith [Real.sq_sqrt hα.le, sq_abs a, hcancel, hsq2]
  have herrA : |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * Dg i k * (dM k i j * gv j)| ≤
      (ell / 8) * D + (2 * (n : ℝ) ^ 3 * M_A ^ 2 / ell) * G := by
    have h1 : ∀ k i j : Fin n, |θv ^ 2 * Dg i k * (dM k i j * gv j)| ≤
        (ell / (8 * (n : ℝ))) * (θv ^ 2 * (Dg i k) ^ 2) + (2 * (n : ℝ) * M_A ^ 2 / ell) * (gv j) ^ 2 := by
      intro k i j
      have heq : θv ^ 2 * Dg i k * (dM k i j * gv j) = (θv * Dg i k) * (θv * dM k i j * gv j) := by ring
      rw [heq]
      have hy := hyoung (ell / (8 * (n : ℝ))) (θv * Dg i k) (θv * dM k i j * gv j) (by positivity)
      have hsq1 : (θv * Dg i k) ^ 2 = θv ^ 2 * (Dg i k) ^ 2 := by ring
      have hsq2 : (θv * dM k i j * gv j) ^ 2 ≤ M_A ^ 2 * (gv j) ^ 2 := by
        have hdA : (dM k i j) ^ 2 ≤ M_A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdM_bd k i j) 2
        have hmul : θv ^ 2 * (dM k i j) ^ 2 ≤ 1 * M_A ^ 2 := mul_le_mul hθ2_le hdA (sq_nonneg _) zero_le_one
        have heq2 : (θv * dM k i j * gv j) ^ 2 = (θv ^ 2 * (dM k i j) ^ 2) * (gv j) ^ 2 := by ring
        rw [heq2]; exact (mul_le_mul_of_nonneg_right hmul (sq_nonneg _)).trans_eq (by ring)
      have hdiv_eq : (M_A ^ 2 * (gv j) ^ 2) / (4 * (ell / (8 * (n : ℝ)))) =
          (2 * (n : ℝ) * M_A ^ 2 / ell) * (gv j) ^ 2 := by field_simp [hell.ne', hn_pos.ne']; ring
      rw [hsq1] at hy
      exact (hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hsq2 (by positivity)))).trans_eq (by rw [hdiv_eq])
    calc
      |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, θv ^ 2 * Dg i k * (dM k i j * gv j)|
        ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, |θv ^ 2 * Dg i k * (dM k i j * gv j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ((ell / (8 * (n : ℝ))) * (θv ^ 2 * (Dg i k) ^ 2) + (2 * (n : ℝ) * M_A ^ 2 / ell) * (gv j) ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 k i j
      _ = (ell / 8) * D + (2 * (n : ℝ) ^ 3 * M_A ^ 2 / ell) * G := by
          rw [htsum1 (ell / (8 * (n : ℝ))) (2 * (n : ℝ) * M_A ^ 2 / ell) (fun k i => θv ^ 2 * (Dg i k) ^ 2) (fun j => (gv j) ^ 2)]
          dsimp only [D, G]; field_simp [hn_pos.ne']
  have herrB : |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (M i j * Dg j k)| ≤
      (ell / 8) * D + (8 * (n : ℝ) ^ 3 * M_θ ^ 2 * ell⁻¹ ^ 2 / ell) * G := by
    have h1 : ∀ k i j : Fin n, |2 * θv * dθ i * gv k * (M i j * Dg j k)| ≤
        (ell / (8 * (n : ℝ))) * (θv ^ 2 * (Dg j k) ^ 2) + (8 * (n : ℝ) * M_θ ^ 2 * ell⁻¹ ^ 2 / ell) * (gv k) ^ 2 := by
      intro k i j
      have heq : 2 * θv * dθ i * gv k * (M i j * Dg j k) = (θv * Dg j k) * (2 * dθ i * M i j * gv k) := by ring
      rw [heq]
      have hy := hyoung (ell / (8 * (n : ℝ))) (θv * Dg j k) (2 * dθ i * M i j * gv k) (by positivity)
      have hsq1 : (θv * Dg j k) ^ 2 = θv ^ 2 * (Dg j k) ^ 2 := by ring
      have hsq2 : (2 * dθ i * M i j * gv k) ^ 2 ≤ 4 * M_θ ^ 2 * ell⁻¹ ^ 2 * (gv k) ^ 2 := by
        have hdθ2 : (dθ i) ^ 2 ≤ M_θ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hθ_ds i) 2
        have hM2 : (M i j) ^ 2 ≤ ell⁻¹ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd i j) 2
        have hmul : (dθ i) ^ 2 * (M i j) ^ 2 ≤ M_θ ^ 2 * ell⁻¹ ^ 2 := mul_le_mul hdθ2 hM2 (sq_nonneg _) (sq_nonneg _)
        have heq2 : (2 * dθ i * M i j * gv k) ^ 2 = 4 * ((dθ i) ^ 2 * (M i j) ^ 2) * (gv k) ^ 2 := by ring
        rw [heq2]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) (sq_nonneg _)).trans_eq (by ring)
      have hdiv_eq : (4 * M_θ ^ 2 * ell⁻¹ ^ 2 * (gv k) ^ 2) / (4 * (ell / (8 * (n : ℝ)))) =
          (8 * (n : ℝ) * M_θ ^ 2 * ell⁻¹ ^ 2 / ell) * (gv k) ^ 2 := by field_simp [hell.ne', hn_pos.ne']
      rw [hsq1] at hy
      exact (hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hsq2 (by positivity)))).trans_eq (by rw [hdiv_eq])
    calc
      |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (M i j * Dg j k)|
        ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, |2 * θv * dθ i * gv k * (M i j * Dg j k)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            ((ell / (8 * (n : ℝ))) * (θv ^ 2 * (Dg j k) ^ 2) +
              (8 * (n : ℝ) * M_θ ^ 2 * ell⁻¹ ^ 2 / ell) * (gv k) ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 k i j
      _ = (ell / 8) * D + (8 * (n : ℝ) ^ 3 * M_θ ^ 2 * ell⁻¹ ^ 2 / ell) * G := by
          rw [htsum2 (ell / (8 * (n : ℝ))) (8 * (n : ℝ) * M_θ ^ 2 * ell⁻¹ ^ 2 / ell)
            (fun k j => θv ^ 2 * (Dg j k) ^ 2) (fun k => (gv k) ^ 2)]
          dsimp only [D, G]; field_simp [hn_pos.ne']
  have herrC : |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (dM k i j * gv j)| ≤
      (2 * (n : ℝ) ^ 2 * M_θ * M_A) * G := by
    have h1 : ∀ k i j : Fin n, |2 * θv * dθ i * gv k * (dM k i j * gv j)| ≤
        M_θ * M_A * ((gv k) ^ 2 + (gv j) ^ 2) := by
      intro k i j
      have heq : 2 * θv * dθ i * gv k * (dM k i j * gv j) = (θv * dθ i * dM k i j) * (2 * gv k * gv j) := by ring
      rw [heq, abs_mul]
      have hcoef : |θv * dθ i * dM k i j| ≤ M_θ * M_A := by
        rw [abs_mul, abs_mul]
        have h12 : |θv| * |dθ i| ≤ M_θ := (mul_le_mul hθ_abs (hθ_ds i) (abs_nonneg _) zero_le_one).trans (by linarith)
        exact mul_le_mul h12 (hdM_bd k i j) (abs_nonneg _) hM_θ0
      have h2g : |2 * gv k * gv j| ≤ (gv k) ^ 2 + (gv j) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg (|gv k| - |gv j|), sq_abs (gv k), sq_abs (gv j)]
      exact mul_le_mul hcoef h2g (abs_nonneg _) (mul_nonneg hM_θ0 hM_A0)
    calc
      |∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, 2 * θv * dθ i * gv k * (dM k i j * gv j)|
        ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, |2 * θv * dθ i * gv k * (dM k i j * gv j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, M_θ * M_A * ((gv k) ^ 2 + (gv j) ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 k i j
      _ = (2 * (n : ℝ) ^ 2 * M_θ * M_A) * G := by
          rw [htsum3 (M_θ * M_A) (fun k => (gv k) ^ 2)]
          dsimp only [G]; ring
  have herrD : |∑ k : Fin n, Hv * dW k k| ≤ (ell / 4) * D + C_H * Hv ^ 2 + M_θ * G := by
    have h1 : ∀ k : Fin n, |Hv * dW k k| ≤
        (ell / 4) * (θv ^ 2 * (Dg k k) ^ 2) + (M_θ + 1 / ell) * Hv ^ 2 + M_θ * (gv k) ^ 2 := by
      intro k
      dsimp only [dW]; rw [mul_add]
      have ha : |Hv * (2 * θv * dθ k * gv k)| ≤ M_θ * (Hv ^ 2 + (gv k) ^ 2) := by
        have heq : Hv * (2 * θv * dθ k * gv k) = (θv * dθ k) * (2 * Hv * gv k) := by ring
        rw [heq, abs_mul]
        have hc : |θv * dθ k| ≤ M_θ := by
          rw [abs_mul]; exact (mul_le_mul hθ_abs (hθ_ds k) (abs_nonneg _) zero_le_one).trans (by linarith)
        have h2 : |2 * Hv * gv k| ≤ Hv ^ 2 + (gv k) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          nlinarith [sq_nonneg (|Hv| - |gv k|), sq_abs Hv, sq_abs (gv k)]
        exact mul_le_mul hc h2 (abs_nonneg _) hM_θ0
      have hb : |Hv * (θv ^ 2 * Dg k k)| ≤ (ell / 4) * (θv ^ 2 * (Dg k k) ^ 2) + (1 / ell) * Hv ^ 2 := by
        have heq : Hv * (θv ^ 2 * Dg k k) = (θv * Dg k k) * (θv * Hv) := by ring
        rw [heq]
        have hy := hyoung (ell / 4) (θv * Dg k k) (θv * Hv) (by positivity)
        have hsq1 : (θv * Dg k k) ^ 2 = θv ^ 2 * (Dg k k) ^ 2 := by ring
        have hsq2 : (θv * Hv) ^ 2 ≤ Hv ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg Hv]
        have hdiv_eq : Hv ^ 2 / (4 * (ell / 4)) = (1 / ell) * Hv ^ 2 := by field_simp [hell.ne']
        rw [hsq1] at hy
        exact (hy.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hsq2 (by positivity)))).trans_eq (by rw [hdiv_eq])
      exact (abs_add_le _ _).trans (by linarith)
    have hdiag_le : (∑ k : Fin n, θv ^ 2 * (Dg k k) ^ 2) ≤ D :=
      Finset.sum_le_sum fun k _ =>
        Finset.single_le_sum (f := fun i : Fin n => θv ^ 2 * (Dg i k) ^ 2)
          (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ k)
    calc
      |∑ k : Fin n, Hv * dW k k|
        ≤ ∑ k : Fin n, |Hv * dW k k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, ((ell / 4) * (θv ^ 2 * (Dg k k) ^ 2) + (M_θ + 1 / ell) * Hv ^ 2 + M_θ * (gv k) ^ 2) :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = (ell / 4) * (∑ k : Fin n, θv ^ 2 * (Dg k k) ^ 2) + (n : ℝ) * (M_θ + 1 / ell) * Hv ^ 2 + M_θ * G := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum (a := ell / 4), ← Finset.mul_sum (a := M_θ)]
          dsimp only [G]; ring
      _ ≤ (ell / 4) * D + C_H * Hv ^ 2 + M_θ * G := by
          have hCH_eq : (n : ℝ) * (M_θ + 1 / ell) = C_H := by dsimp only [C_H]; ring
          rw [hCH_eq]
          linarith [mul_le_mul_of_nonneg_left hdiag_le (div_nonneg hell.le (by norm_num : (0 : ℝ) ≤ 4))]
  have hA_lo := (abs_le.mp herrA).1
  have hB_lo := (abs_le.mp herrB).1
  have hC_lo := (abs_le.mp herrC).1
  have hD_lo := (abs_le.mp herrD).1
  change (ell / 2) * D ≤ ((∑ k : Fin n, ∑ i : Fin n, dV k i * dW i k) + ∑ k : Fin n, Hv * dW k k) +
    (C_H * Hv ^ 2 + C_G * G)
  rw [hexpand]; dsimp only [C_G]; linarith

-- Energy Estimate 3: Spatial H^2 (Hessian) estimate
lemma spatial_hessian_estimate {n : ℕ}
    {Ω U₂ U₃ K₃ : Set (Space n)} {I₂ I₃ : Set ℝ} {Q Q' Q₁ Q₃ Q₅ : Set (SpaceTime n)}
    {A : Space n → Fin n → Fin n → ℝ} {u f : SpaceTime n → ℝ} {g : Fin n → SpaceTime n → ℝ}
    {θ : SpaceTime n → ℝ} {ell M_A M_θ r ε : ℝ}
    (hn : 0 < n) (hell : 0 < ell) (hr : 0 < r) (hε : 0 < ε) (hε_r : (n : ℝ) * (ε / 2) ≤ r)
    (hM_A0 : 0 ≤ M_A) (hM_θ0 : 0 ≤ M_θ)
    (hΩ : IsOpen Ω) (hI₂ : IsOpen I₂) (hU₂ : IsOpen U₂)
    (hQ_open : IsOpen Q) (hQ'_meas : MeasurableSet Q') (hQ₁_open : IsOpen Q₁)
    (hQ₃_meas : MeasurableSet Q₃) (hQ₅_meas : MeasurableSet Q₅)
    (hK₃Ω : K₃ ⊆ Ω) (hU₃K₃ : U₃ ⊆ K₃) (hQ₃_eq : Q₃ = I₃ ×ˢ U₃)
    (hQ'Q₁ : Q' ⊆ Q₁) (hQ₁Q₂ : Q₁ ⊆ I₂ ×ˢ U₂) (hQ₂Q₃ : I₂ ×ˢ U₂ ⊆ Q₃) (hQ₃Q₅ : Q₃ ⊆ Q₅) (hQ₅Q : Q₅ ⊆ Q)
    (hcb : ∀ x ∈ U₂, Metric.closedBall x r ⊆ U₃)
    (hbuf_supp : ∀ z ∈ I₂ ×ˢ U₂, tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₃)
    (hbuf : ∀ z ∈ I₂ ×ˢ U₂, ∀ y : SpaceTime n,
      (ρ_eps n ε (z - y) ≠ 0 ∨ ∃ i : Fin n, dSpace_ρ n ε i (z - y) ≠ 0) → y ∈ Q₃)
    (hA_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hA_symm : ∀ x ∈ Ω, ∀ i j, A x i j = A x j i)
    (hA_lo : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j)
    (hA_hi : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i) ^ 2))
    (hM_A : ∀ x ∈ K₃, ∀ i j k : Fin n, |dSpaceA k (fun y => A y i j) x| ≤ M_A)
    (hθ_cd : ContDiff ℝ ∞ θ) (hθ_supp : HasCompactSupport θ) (hθ_sub : tsupport θ ⊆ Q₁)
    (hθ_01 : ∀ z, 0 ≤ θ z ∧ θ z ≤ 1) (hθ_one : ∀ z ∈ Q', θ z = 1)
    (hθ_ds : ∀ i z, |dSpace i θ z| ≤ M_θ)
    (hu_int : Integrable (Q.indicator u) volume)
    (hf_lp : MemLp (Q.indicator f) 2 volume) (hf_int : Integrable (Q.indicator f) volume)
    (hg_lp : ∀ j : Fin n, MemLp (Q.indicator (g j)) 2 volume)
    (hg_int : ∀ j : Fin n, Integrable (Q.indicator (g j)) volume)
    (hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume)
    (hwd : ∀ i : Fin n, OMA.S_mo_436545.WeakDerivative Q (OMA.S_mo_436545.spatialDirection i) u (g i))
    (hsol : OMA.S_mo_436545.IsSolution Q A u f g)
    (hdt_int : IntegrableOn (fun z : SpaceTime n => (dTime (mollify n ε (Q.indicator u)) z) ^ 2) Q₁ volume) :
    let C_F := 2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)
    let C_H := (n : ℝ) * M_θ + (n : ℝ) / ell
    let C_G := 2 * (n : ℝ) ^ 3 * M_A ^ 2 / ell + 8 * (n : ℝ) ^ 3 * M_θ ^ 2 * ell⁻¹ ^ 2 / ell +
        2 * (n : ℝ) ^ 2 * M_θ * M_A + M_θ
    (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (mollify n ε (Q.indicator (g k))) z) ^ 2) ≤
      (2 / ell) *
        (3 * C_H * ((∫ z in Q, (f z) ^ 2) + (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2)) +
          (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) := by
  intro C_F C_H C_G
  let Q₂ := I₂ ×ˢ U₂
  have hQ₂_open : IsOpen Q₂ := hI₂.prod hU₂
  have hQ₂_snd : ∀ z ∈ Q₂, z.2 ∈ Ω := fun z hz =>
    hK₃Ω (hU₃K₃ (hcb z.2 hz.2 (Metric.mem_closedBall_self hr.le)))
  have hQ₁_snd : ∀ z ∈ Q₁, z.2 ∈ Ω := fun z hz => hQ₂_snd z (hQ₁Q₂ hz)
  have hQ₁_K₃ : ∀ z ∈ Q₁, z.2 ∈ K₃ := fun z hz =>
    hU₃K₃ (hcb z.2 (hQ₁Q₂ hz).2 (Metric.mem_closedBall_self hr.le))
  let u₀ := Q.indicator u
  let f₀ := Q.indicator f
  let g₀ : Fin n → SpaceTime n → ℝ := fun j => Q.indicator (g j)
  let F₀ : Fin n → SpaceTime n → ℝ := fun i => Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)
  let uε := mollify n ε u₀
  let fε := mollify n ε f₀
  let gε : Fin n → SpaceTime n → ℝ := fun j => mollify n ε (g₀ j)
  let Fε : Fin n → SpaceTime n → ℝ := fun i => mollify n ε (F₀ i)
  let V : Fin n → SpaceTime n → ℝ := fun i z => ∑ j : Fin n, A z.2 i j * gε j z
  let dV : Fin n → Fin n → SpaceTime n → ℝ := fun k i z =>
    ∑ j : Fin n, (dSpaceA k (fun x => A x i j) z.2 * gε j z + A z.2 i j * dSpace k (gε j) z)
  let dR : Fin n → SpaceTime n → ℝ := fun i z => dSpace i (Fε i) z - dV i i z
  let Hε : SpaceTime n → ℝ := fun z => fε z + (∑ i : Fin n, dR i z) - dTime uε z
  let θ2 : SpaceTime n → ℝ := fun z => (θ z) ^ 2
  have hθ2_cd : ContDiff ℝ ∞ θ2 := hθ_cd.pow 2
  have ⟨_, hθ_ds_sub, _, _, hθ_ds_cont, _, _⟩ := cutoff_exists_deriv_bounds hθ_cd hθ_supp
  have ⟨_, _, _, _, hθ2_ds_cont, hθ2_ds2_cont, _⟩ :=
    cutoff_exists_deriv_bounds hθ2_cd (hasCompactSupport_and_tsupport_subset hθ_supp (fun z h0 => by simp [θ2, h0])).1
  have hθ2_ds_eq : ∀ i z, dSpace i θ2 z = 2 * θ z * dSpace i θ z := fun i z => by
    have hd0 := contDiff_hasDerivAt_space hθ_cd i z
    have h1 : HasDerivAt (fun s : ℝ => θ2 (z.1, z.2 + s • EuclideanSpace.single i 1)) (2 * θ z * dSpace i θ z) 0 :=
      (hasDerivAt_sq_fun hd0).congr_deriv (by simp only [zero_smul, add_zero, Prod.mk.eta])
    exact h1.deriv
  have hgε_cont : ∀ j, Continuous (gε j) := fun j => mollify_continuous hε (hg_int j)
  have hds_g_cont : ∀ k j, Continuous (dSpace k (gε j)) := fun k j => dSpace_mollify_continuous hε (hg_int j) k
  have hds2_g_cont : ∀ i k j, Continuous (dSpace i (dSpace k (gε j))) :=
    fun i k j => dSpace_dSpace_mollify_continuous hε (hg_int j) i k
  have hfε_cont : Continuous fε := mollify_continuous hε hf_int
  have hdt_u_cont : Continuous (dTime uε) := dTime_mollify_continuous hε hu_int
  have hV_cont : ∀ i, ContinuousOn (V i) Q₁ := fun i =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      ((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₁_snd).mul (hgε_cont j).continuousOn
  have hdV_cont : ∀ k i, ContinuousOn (dV k i) Q₁ := fun k i =>
    continuousOn_finsetSum Finset.univ fun j _ =>
      (((continuousOn_dSpaceA hΩ (hA_smooth i j) k).comp continuousOn_snd hQ₁_snd).mul (hgε_cont j).continuousOn).add
      (((hA_smooth i j).continuousOn.comp continuousOn_snd hQ₁_snd).mul (hds_g_cont k j).continuousOn)
  have hHε_cont : ContinuousOn Hε Q₁ :=
    (hfε_cont.continuousOn.add (continuousOn_finsetSum Finset.univ fun i _ =>
      (dSpace_mollify_continuous hε (hF_int i) i).continuousOn.sub (hdV_cont i i))).sub hdt_u_cont.continuousOn
  have hV_deriv : ∀ k i, ∀ z ∈ Q₁,
      HasDerivAt (fun s : ℝ => V i (z.1, z.2 + s • EuclideanSpace.single k 1)) (dV k i z) 0 := by
    intro k i z hz
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hzΩ : z.2 ∈ Ω := hQ₁_snd z hz
    have hA_d : HasDerivAt (fun s : ℝ => A (z.2 + s • EuclideanSpace.single k 1) i j)
        (dSpaceA k (fun x => A x i j) z.2) 0 := by
      have hdiff := ((hA_smooth i j).contDiffAt (hΩ.mem_nhds hzΩ)).differentiableAt (by decide)
      have hline : HasDerivAt (fun s : ℝ => z.2 + s • EuclideanSpace.single k (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add z.2
      have hfx : HasFDerivAt (fun x => A x i j) (fderiv ℝ (fun x => A x i j) z.2)
          (z.2 + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by simpa using hdiff.hasFDerivAt
      have hc := hfx.comp_hasDerivAt (0 : ℝ) hline
      rw [fderiv_eq_dSpaceA hΩ (hA_smooth i j) hzΩ k] at hc
      simpa [Function.comp_def] using hc
    have hg_d : HasDerivAt (fun s : ℝ => gε j (z.1, z.2 + s • EuclideanSpace.single k 1))
        (dSpace k (gε j) z) 0 := by
      change HasDerivAt (fun s => mollify n ε (g₀ j) (z.1, z.2 + s • EuclideanSpace.single k 1))
        (dSpace k (mollify n ε (g₀ j)) z) 0
      rw [dSpace_mollify_eq hε (hg_int j) k z]
      exact mollify_hasDerivAt_space hε (hg_int j) k z
    simpa [Pi.mul_def] using hA_d.mul hg_d
  -- Symmetry of spatial Hessian on Q₁: dSpace k (gε j) z = dSpace j (gε k) z
  have hhess_symm : ∀ z ∈ Q₁, ∀ k j : Fin n, dSpace k (gε j) z = dSpace j (gε k) z := by
    intro z hz k j
    have heq_on : ∀ a : Fin n, ∀ w ∈ Q₁, gε a w = dSpace a uε w := fun a w hw =>
      (mollify_weakDeriv_space a hQ_open.measurableSet hε hu_int (hwd a)
        ((hbuf_supp w (hQ₁Q₂ hw)).trans (hQ₃Q₅.trans hQ₅Q))).symm
    have hstep : ∀ a b : Fin n, dSpace a (gε b) z = dSpace a (dSpace b uε) z := by
      intro a b
      have hcont : Continuous (fun s : ℝ => (z.1, z.2 + s • EuclideanSpace.single a (1 : ℝ))) :=
        continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))
      have h0 : (z.1, z.2 + (0 : ℝ) • EuclideanSpace.single a (1 : ℝ)) = z := by ext <;> simp
      have hev : (fun s : ℝ => gε b (z.1, z.2 + s • EuclideanSpace.single a 1)) =ᶠ[nhds (0 : ℝ)]
          (fun s : ℝ => dSpace b uε (z.1, z.2 + s • EuclideanSpace.single a 1)) := by
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (by rw [h0]; exact hQ₁_open.mem_nhds hz)] with s hs
        exact heq_on b _ (Set.mem_preimage.mp hs)
      exact hev.deriv_eq
    rw [hstep k j, hstep j k]
    exact dSpace_dSpace_mollify_comm hε hu_int k j z
  -- Helper for compactly supported integrability
  have hint_cont_van : ∀ {φ : SpaceTime n → ℝ}, ContinuousOn φ Q₁ → (∀ z, θ z = 0 → φ z = 0) →
      Integrable φ volume := by
    intro φ hφ_c hvan
    have hcont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ Q₁
      · exact hφ_c.continuousAt (hQ₁_open.mem_nhds hz)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        have hopen : IsOpen (tsupport θ)ᶜ := (isClosed_tsupport θ).isOpen_compl
        filter_upwards [hopen.mem_nhds (fun h => hz (hθ_sub h))] with w hw
        exact (hvan w (image_eq_zero_of_notMem_tsupport hw)).symm
    exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_and_tsupport_subset hθ_supp hvan).1
  -- Define W_k = θ^2 * gε k and its partial derivatives dW_i_k = dSpace i W_k
  let W : Fin n → SpaceTime n → ℝ := fun k z => θ2 z * gε k z
  let dW : Fin n → Fin n → SpaceTime n → ℝ := fun i k z =>
    dSpace i θ2 z * gε k z + θ2 z * dSpace i (gε k) z
  let ddW : Fin n → Fin n → Fin n → SpaceTime n → ℝ := fun i l k z =>
    dSpace i (dSpace l θ2) z * gε k z + dSpace l θ2 z * dSpace i (gε k) z +
      dSpace i θ2 z * dSpace l (gε k) z + θ2 z * dSpace i (dSpace l (gε k)) z
  have hdW_cont : ∀ i k, Continuous (dW i k) := fun i k =>
    ((hθ2_ds_cont i).mul (hgε_cont k)).add (hθ2_cd.continuous.mul (hds_g_cont i k))
  have hddW_cont : ∀ i l k, Continuous (ddW i l k) := fun i l k =>
    ((((hθ2_ds2_cont i l).mul (hgε_cont k)).add ((hθ2_ds_cont l).mul (hds_g_cont i k))).add
      ((hθ2_ds_cont i).mul (hds_g_cont l k))).add (hθ2_cd.continuous.mul (hds2_g_cont i l k))
  have hdW_van : ∀ i k z, θ z = 0 → dW i k z = 0 := fun i k z h0 => by
    dsimp only [dW]; rw [hθ2_ds_eq i z]; simp [θ2, h0]
  have hdW_deriv : ∀ i l k z,
      HasDerivAt (fun s : ℝ => dW l k (z.1, z.2 + s • EuclideanSpace.single i 1)) (ddW i l k z) 0 := by
    intro i l k z
    have hθ2_d := contDiff_hasDerivAt_space hθ2_cd i z
    have hdθ2_cd : ContDiff ℝ ∞ (dSpace l θ2) := by
      have heq : dSpace l θ2 = fun w => fderiv ℝ θ2 w (OMA.S_mo_436545.spatialDirection l) :=
        funext fun w => (fderiv_spatialDirection_eq_dSpace l (hθ2_cd.differentiable (by decide) w)).symm
      rw [heq]
      exact (hθ2_cd.fderiv_right (by decide : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
        (contDiff_const : ContDiff ℝ ∞ (fun _ : SpaceTime n => OMA.S_mo_436545.spatialDirection l))
    have hdθ2_d := contDiff_hasDerivAt_space hdθ2_cd i z
    have hg_d : HasDerivAt (fun s : ℝ => gε k (z.1, z.2 + s • EuclideanSpace.single i 1)) (dSpace i (gε k) z) 0 := by
      change HasDerivAt (fun s : ℝ => mollify n ε (g₀ k) (z.1, z.2 + s • EuclideanSpace.single i 1))
        (dSpace i (mollify n ε (g₀ k)) z) 0
      rw [dSpace_mollify_eq hε (hg_int k) i z]
      exact mollify_hasDerivAt_space hε (hg_int k) i z
    have hdg_d : HasDerivAt (fun s : ℝ => dSpace l (gε k) (z.1, z.2 + s • EuclideanSpace.single i 1))
        (dSpace i (dSpace l (gε k)) z) 0 := by
      have h1 := dSpace_mollify_hasDerivAt_space hε (hg_int k) i l z
      have heq : conv (dSpace_dSpace_ρ n ε i l) (g₀ k) z = dSpace i (dSpace l (gε k)) z := by
        change conv (dSpace_dSpace_ρ n ε i l) (g₀ k) z =
          deriv (fun s : ℝ => dSpace l (mollify n ε (g₀ k)) (z.1, z.2 + s • EuclideanSpace.single i 1)) 0
        exact h1.deriv.symm
      rwa [heq] at h1
    have hsum := (hdθ2_d.mul hg_d).add (hθ2_d.mul hdg_d)
    exact (hsum.congr_deriv (by simp [ddW]; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => rfl)
  have hddW_comm : ∀ i l k z, ddW i l k z = ddW l i k z := fun i l k z => by
    dsimp only [ddW]
    rw [dSpace_dSpace_comm_contDiff hθ2_cd i l z, dSpace_dSpace_mollify_comm hε (hg_int k) i l z]
    ring
  -- Step 1: Double IBP identity for each (k, i) and sum
  have hswap : ∀ k i : Fin n,
      (∫ z : SpaceTime n, dV i i z * dW k k z) = ∫ z : SpaceTime n, dV k i z * dW i k z := by
    intro k i
    have ⟨hWi_supp, hWi_sub0⟩ := hasCompactSupport_and_tsupport_subset hθ_supp (hdW_van i k)
    have ⟨hWk_supp, hWk_sub0⟩ := hasCompactSupport_and_tsupport_subset hθ_supp (hdW_van k k)
    exact integral_dSpace_mul_dSpace_swap hQ₁_open i k (hV_cont i) (hdV_cont i i) (hdV_cont k i)
      (hV_deriv i i) (hV_deriv k i) (hdW_cont i k) (hdW_cont k k) (hddW_cont i k k)
      hWi_supp hWk_supp (hWi_sub0.trans hθ_sub) (hWk_sub0.trans hθ_sub)
      (hdW_deriv i k k) (fun z => by rw [hddW_comm i k k z]; exact hdW_deriv k i k z)
  have hmaster : (∑ k : Fin n, ∑ i : Fin n, ∫ z : SpaceTime n, dV k i z * dW i k z) =
      -(∑ k : Fin n, ∫ z : SpaceTime n, Hε z * dW k k z) := by
    have h1 : ∀ k : Fin n, (∑ i : Fin n, ∫ z : SpaceTime n, dV i i z * dW k k z) =
        -(∫ z : SpaceTime n, Hε z * dW k k z) := by
      intro k
      have hint_ki : ∀ i : Fin n, Integrable (fun z : SpaceTime n => dV i i z * dW k k z) volume :=
        fun i => hint_cont_van ((hdV_cont i i).mul (hdW_cont k k).continuousOn)
          (fun z h0 => by simp [hdW_van k k z h0])
      rw [← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_ki i), ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q₁
      · have hpde := mollify_pde hQ_open.measurableSet hQ₅_meas hQ₅Q hε hu_int hF_int hsol
          ((hbuf_supp z (hQ₁Q₂ hz)).trans hQ₃Q₅)
        have hsum_dR : (∑ i : Fin n, dSpace i (Fε i) z) = (∑ i : Fin n, dV i i z) + ∑ i : Fin n, dR i z := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by dsimp only [dR]; ring
        have hpde2 : -(∑ i : Fin n, dV i i z) = Hε z := by
          change dTime uε z - ∑ i : Fin n, dSpace i (Fε i) z = fε z at hpde
          dsimp only [Hε]; linarith
        dsimp only
        rw [← Finset.sum_mul]
        have hneg_v : (∑ i : Fin n, dV i i z) = -Hε z := by linarith [hpde2]
        rw [hneg_v]; ring
      · have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hθ_sub h))
        simp [hdW_van k k z hθ0]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h1 k]
    exact Finset.sum_congr rfl fun i _ => (hswap k i).symm
  -- Step 2: Pointwise absorption on Q₁ (via hessian_pointwise_young)
  have hpt_bd : ∀ z ∈ Q₁,
      (ell / 2) * (∑ k : Fin n, ∑ i : Fin n, (θ z) ^ 2 * (dSpace i (gε k) z) ^ 2) ≤
        ((∑ k : Fin n, ∑ i : Fin n, dV k i z * dW i k z) + ∑ k : Fin n, Hε z * dW k k z) +
        (C_H * (Hε z) ^ 2 + C_G * ∑ j : Fin n, (gε j z) ^ 2) := by
    intro z hz
    have hzΩ : z.2 ∈ Ω := hQ₁_snd z hz
    have hzK₃ : z.2 ∈ K₃ := hQ₁_K₃ z hz
    have hres := hessian_pointwise_young hn hell hM_A0 hM_θ0 (hθ_01 z) (fun i => hθ_ds i z)
      (fun i j => elliptic_entry_bound hell (hA_symm z.2 hzΩ) (hA_lo z.2 hzΩ) (hA_hi z.2 hzΩ) i j)
      (fun k i j => hM_A z.2 hzK₃ i j k)
      (hA_lo z.2 hzΩ)
      (hhess_symm z hz)
      (Hv := Hε z) (gv := fun j => gε j z)
    have hdW_eq : ∀ i k : Fin n, dW i k z = 2 * θ z * dSpace i θ z * gε k z + (θ z) ^ 2 * dSpace i (gε k) z :=
      fun i k => by dsimp only [dW, θ2]; rw [hθ2_ds_eq i z]
    simpa only [dV, hdW_eq] using hres
  -- Step 3: Integrate hpt_bd over Q₁
  have hfried := fun i : Fin n =>
    friedrichs_commutator_bound hΩ hI₂ hU₂ hK₃Ω hU₃K₃ hQ₃_eq hQ₂Q₃ hQ₃_meas hQ₃Q₅ hQ₅Q
      hr hε hε_r hcb hbuf hA_smooth hM_A0 hM_A hg_lp hg_int hF_int i
  have hfε_lp : MemLp fε 2 volume := (mollify_L2_le hε hf_lp).1
  have hgε_lp : ∀ j, MemLp (gε j) 2 volume := fun j => (mollify_L2_le hε (hg_lp j)).1
  have hfε_int1 : IntegrableOn (fun z : SpaceTime n => (fε z) ^ 2) Q₁ volume :=
    ((memLp_two_iff_integrable_sq hfε_lp.aestronglyMeasurable).mp hfε_lp).integrableOn
  have hgε_int1 : ∀ j, IntegrableOn (fun z : SpaceTime n => (gε j z) ^ 2) Q₁ volume := fun j =>
    ((memLp_two_iff_integrable_sq (hgε_lp j).aestronglyMeasurable).mp (hgε_lp j)).integrableOn
  have hdR_int1 : ∀ i, IntegrableOn (fun z : SpaceTime n => (dR i z) ^ 2) Q₁ volume :=
    fun i => (hfried i).2.1.mono_set hQ₁Q₂
  have hHε_sq_le : ∀ z : SpaceTime n,
      (Hε z) ^ 2 ≤ 3 * ((fε z) ^ 2 + (n : ℝ) * (∑ i : Fin n, (dR i z) ^ 2) + (dTime uε z) ^ 2) := by
    intro z
    have h1 : (Hε z) ^ 2 ≤ 3 * ((fε z) ^ 2 + (∑ i : Fin n, dR i z) ^ 2 + (dTime uε z) ^ 2) := by
      dsimp only [Hε]
      nlinarith [sq_nonneg (fε z - ∑ i : Fin n, dR i z),
                 sq_nonneg (fε z + dTime uε z),
                 sq_nonneg ((∑ i : Fin n, dR i z) + dTime uε z)]
    have h2 : (∑ i : Fin n, dR i z) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (dR i z) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n => dR i z)
      simpa using this
    linarith
  have hHε_upper_int : IntegrableOn (fun z : SpaceTime n =>
      3 * ((fε z) ^ 2 + (n : ℝ) * (∑ i : Fin n, (dR i z) ^ 2) + (dTime uε z) ^ 2)) Q₁ volume :=
    ((hfε_int1.add ((integrable_finsetSum Finset.univ fun i _ => hdR_int1 i).const_mul (n : ℝ))).add hdt_int).const_mul 3
  have hHε_int1 : IntegrableOn (fun z : SpaceTime n => (Hε z) ^ 2) Q₁ volume := by
    refine hHε_upper_int.mono' (hHε_cont.pow 2 |>.aestronglyMeasurable hQ₁_open.measurableSet) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hHε_sq_le z
  have hD_int_all : Integrable (fun z : SpaceTime n =>
      ∑ k : Fin n, ∑ i : Fin n, (θ z) ^ 2 * (dSpace i (gε k) z) ^ 2) volume :=
    integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ =>
      hint_cont_van ((hθ_cd.continuous.pow 2).mul ((hds_g_cont i k).pow 2)).continuousOn
        (fun z h0 => by simp [h0])
  have hmid_int_all : Integrable (fun z : SpaceTime n =>
      (∑ k : Fin n, ∑ i : Fin n, dV k i z * dW i k z) + ∑ k : Fin n, Hε z * dW k k z) volume := by
    refine (integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ =>
      hint_cont_van ((hdV_cont k i).mul (hdW_cont i k).continuousOn) (fun z h0 => by simp [hdW_van i k z h0])).add
      (integrable_finsetSum Finset.univ fun k _ =>
        hint_cont_van (hHε_cont.mul (hdW_cont k k).continuousOn) (fun z h0 => by simp [hdW_van k k z h0]))
  have hmid_zero : (∫ z in Q₁,
      ((∑ k : Fin n, ∑ i : Fin n, dV k i z * dW i k z) + ∑ k : Fin n, Hε z * dW k k z)) = 0 := by
    have hset_eq : (∫ z in Q₁,
        ((∑ k : Fin n, ∑ i : Fin n, dV k i z * dW i k z) + ∑ k : Fin n, Hε z * dW k k z)) =
        ∫ z : SpaceTime n,
          ((∑ k : Fin n, ∑ i : Fin n, dV k i z * dW i k z) + ∑ k : Fin n, Hε z * dW k k z) := by
      rw [← MeasureTheory.integral_indicator hQ₁_open.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q₁
      · simp [Set.indicator_of_mem hz]
      · have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hθ_sub h))
        simp [Set.indicator_of_notMem hz, hdW_van _ _ z hθ0]
    rw [hset_eq]
    have h1 : ∀ k i : Fin n, Integrable (fun z : SpaceTime n => dV k i z * dW i k z) volume :=
      fun k i => hint_cont_van ((hdV_cont k i).mul (hdW_cont i k).continuousOn)
        (fun z h0 => by simp [hdW_van i k z h0])
    have h2 : ∀ k : Fin n, Integrable (fun z : SpaceTime n => Hε z * dW k k z) volume :=
      fun k => hint_cont_van (hHε_cont.mul (hdW_cont k k).continuousOn)
        (fun z h0 => by simp [hdW_van k k z h0])
    rw [integral_add
          (integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ => h1 k i)
          (integrable_finsetSum Finset.univ fun k _ => h2 k),
        MeasureTheory.integral_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ fun i _ => h1 k i),
        MeasureTheory.integral_finsetSum Finset.univ (fun k _ => h2 k)]
    have hinner : (∑ k : Fin n, ∫ z : SpaceTime n, ∑ i : Fin n, dV k i z * dW i k z) =
        ∑ k : Fin n, ∑ i : Fin n, ∫ z : SpaceTime n, dV k i z * dW i k z :=
      Finset.sum_congr rfl fun k _ => MeasureTheory.integral_finsetSum Finset.univ (fun i _ => h1 k i)
    rw [hinner]; linarith [hmaster]
  have hrhs_int1 : IntegrableOn (fun z : SpaceTime n =>
      C_H * (Hε z) ^ 2 + C_G * ∑ j : Fin n, (gε j z) ^ 2) Q₁ volume :=
    (hHε_int1.const_mul C_H).add ((integrable_finsetSum Finset.univ fun j _ => hgε_int1 j).const_mul C_G)
  have hint_mono := setIntegral_mono_on (hD_int_all.const_mul (ell / 2)).integrableOn
    (hmid_int_all.integrableOn.add hrhs_int1) hQ₁_open.measurableSet hpt_bd
  simp only [Pi.add_apply] at hint_mono
  rw [integral_const_mul, integral_add hmid_int_all.integrableOn hrhs_int1, hmid_zero, zero_add,
      integral_add (hHε_int1.const_mul C_H) ((integrable_finsetSum Finset.univ fun j _ => hgε_int1 j).const_mul C_G),
      integral_const_mul, integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ (fun j _ => hgε_int1 j)] at hint_mono
  -- Bound ∫_{Q₁} Hε^2, ∫_{Q₁} fε^2, ∫_{Q₁} gε_j^2, ∫_{Q₁} dR_i^2
  have hf_bound : (∫ z in Q₁, (fε z) ^ 2) ≤ ∫ z in Q, (f z) ^ 2 := by
    have h1 := setIntegral_le_integral (s := Q₁)
      ((memLp_two_iff_integrable_sq hfε_lp.aestronglyMeasurable).mp hfε_lp)
      (ae_of_all _ fun _ => sq_nonneg _)
    have h2 := (mollify_L2_le hε hf_lp).2
    have h3 : (∫ z : SpaceTime n, (f₀ z) ^ 2) = ∫ z in Q, (f z) ^ 2 := by
      rw [← MeasureTheory.integral_indicator hQ_open.measurableSet]
      exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q <;> simp [f₀, hz])
    exact (h1.trans h2).trans_eq h3
  have hg_bound : ∀ j : Fin n, (∫ z in Q₁, (gε j z) ^ 2) ≤ ∫ z in Q₃, (g j z) ^ 2 := by
    intro j
    have hg3_lp : MemLp (Q₃.indicator (g j)) 2 volume := by
      have hrew : Q₃.indicator (g j) = Q₃.indicator (Q.indicator (g j)) := by
        funext y; by_cases hy : y ∈ Q₃
        · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hQ₅Q (hQ₃Q₅ hy))]
        · simp [Set.indicator_of_notMem hy]
      rw [hrew]; exact (hg_lp j).indicator hQ₃_meas
    have hcongr : (∫ z in Q₁, (gε j z) ^ 2) = ∫ z in Q₁, (mollify n ε (Q₃.indicator (g j)) z) ^ 2 := by
      refine setIntegral_congr_fun hQ₁_open.measurableSet fun z hz => ?_
      have h1 : gε j z = mollify n ε (Q₃.indicator (g j)) z :=
        conv_indicator_congr (hQ₃Q₅.trans hQ₅Q) (fun y hy => hbuf z (hQ₁Q₂ hz) y (Or.inl hy))
      rw [h1]
    rw [hcongr]
    have hmg := mollify_L2_le hε hg3_lp
    have h1 := setIntegral_le_integral (s := Q₁)
      ((memLp_two_iff_integrable_sq hmg.1.aestronglyMeasurable).mp hmg.1)
      (ae_of_all _ fun _ => sq_nonneg _)
    have h3 : (∫ z : SpaceTime n, (Q₃.indicator (g j) z) ^ 2) = ∫ z in Q₃, (g j z) ^ 2 := by
      rw [← MeasureTheory.integral_indicator hQ₃_meas]
      exact integral_congr_ae (ae_of_all _ fun z => by by_cases hz : z ∈ Q₃ <;> simp [hz])
    exact (h1.trans hmg.2).trans_eq h3
  have hdR_bound : ∀ i : Fin n, (∫ z in Q₁, (dR i z) ^ 2) ≤ C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
    intro i
    have hmono_set := setIntegral_mono_set (hfried i).2.1 (ae_of_all _ fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hQ₁Q₂)
    exact hmono_set.trans (hfried i).2.2
  have hHε_bound : (∫ z in Q₁, (Hε z) ^ 2) ≤
      3 * ((∫ z in Q, (f z) ^ 2) + (n : ℝ) ^ 2 * C_F * (∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) +
        (∫ z in Q₁, (dTime uε z) ^ 2)) := by
    have hle := setIntegral_mono_on hHε_int1 hHε_upper_int hQ₁_open.measurableSet (fun z _ => hHε_sq_le z)
    have hR_int : IntegrableOn (fun z : SpaceTime n => (n : ℝ) * ∑ i : Fin n, (dR i z) ^ 2) Q₁ volume :=
      (integrable_finsetSum Finset.univ fun i _ => hdR_int1 i).const_mul (n : ℝ)
    have hfR_int : IntegrableOn (fun z : SpaceTime n => (fε z) ^ 2 + (n : ℝ) * ∑ i : Fin n, (dR i z) ^ 2) Q₁ volume :=
      hfε_int1.add hR_int
    rw [integral_const_mul, integral_add hfR_int hdt_int, integral_add hfε_int1 hR_int,
        integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hdR_int1 i)] at hle
    have hsum_dR : (n : ℝ) * (∑ i : Fin n, ∫ z in Q₁, (dR i z) ^ 2) ≤
        (n : ℝ) ^ 2 * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
      calc
        (n : ℝ) * (∑ i : Fin n, ∫ z in Q₁, (dR i z) ^ 2)
          ≤ (n : ℝ) * ∑ _i : Fin n, (C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdR_bound i) (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 * C_F * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hQ'_le : (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (gε k) z) ^ 2) ≤
      ∫ z in Q₁, ∑ k : Fin n, ∑ i : Fin n, (θ z) ^ 2 * (dSpace i (gε k) z) ^ 2 := by
    have hint_ki : ∀ k i : Fin n, IntegrableOn (fun z : SpaceTime n => (θ z) ^ 2 * (dSpace i (gε k) z) ^ 2) Q₁ volume :=
      fun k i => (hint_cont_van ((hθ_cd.continuous.pow 2).mul ((hds_g_cont i k).pow 2)).continuousOn
        (fun z h0 => by simp [h0])).integrableOn
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun k _ => integrable_finsetSum Finset.univ fun i _ => hint_ki k i)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_ki k i)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (∫ z in Q', (dSpace i (gε k) z) ^ 2) = ∫ z in Q', (θ z) ^ 2 * (dSpace i (gε k) z) ^ 2 :=
      setIntegral_congr_fun hQ'_meas fun z hz => by simp [hθ_one z hz]
    rw [h1]
    exact setIntegral_mono_set (hint_ki k i) (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall hQ'Q₁)
  have hCH_nn : 0 ≤ C_H := by dsimp only [C_H]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  have hcomb : (ell / 2) * (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (gε k) z) ^ 2) ≤
      3 * C_H * ((∫ z in Q, (f z) ^ 2) + (∫ z in Q₁, (dTime uε z) ^ 2)) +
        (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hQ'_le (div_nonneg hell.le (by norm_num : (0 : ℝ) ≤ 2))
    have h2 : C_H * (∫ z in Q₁, (Hε z) ^ 2) ≤
        C_H * (3 * ((∫ z in Q, (f z) ^ 2) + (n : ℝ) ^ 2 * C_F * (∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) +
          (∫ z in Q₁, (dTime uε z) ^ 2))) :=
      mul_le_mul_of_nonneg_left hHε_bound hCH_nn
    have h3 : C_G * (∑ j : Fin n, ∫ z in Q₁, (gε j z) ^ 2) ≤
        C_G * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hg_bound j) hCG_nn
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hell.le)
  have hcancel : (2 / ell) * ((ell / 2) * (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (gε k) z) ^ 2)) =
      ∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (gε k) z) ^ 2 := by
    field_simp [hell.ne']
  rw [hcancel] at hmul
  exact hmul

-- Section 9: Weak limit extraction and main interior parabolic regularity theorem

lemma exists_weak_time_deriv_from_mollify {n : ℕ} {Q Q' K : Set (SpaceTime n)}
    {u : SpaceTime n → ℝ} {ε₀ B : ℝ}
    (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hQ_open : IsOpen Q) (hQ'_open : IsOpen Q') (hQ'Q : Q' ⊆ Q) (hK : IsCompact K) (hQ'K : Q' ⊆ K)
    (hu_lp : MemLp (Q.indicator u) 2 volume) (hu_int : Integrable (Q.indicator u) volume)
    (hbd : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∫ z in Q', (dTime (mollify n ε (Q.indicator u)) z) ^ 2) ≤ B) :
    ∃ v : SpaceTime n → ℝ, MemLp v 2 (volume.restrict Q') ∧
      (∫ z in Q', (v z) ^ 2) ≤ B ∧
      OMA.S_mo_436545.WeakDerivative Q' (OMA.S_mo_436545.timeDirection n) u v := by
  let εs : ℕ → ℝ := fun m => ε₀ / ((m : ℝ) + 2)
  have hεs_pos : ∀ m : ℕ, 0 < εs m := fun m => div_pos hε₀ (by positivity)
  have hεs_lt : ∀ m : ℕ, εs m < ε₀ := fun m => by
    dsimp only [εs]
    have hgt : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_self hε₀ hgt
  have hεs_tend : Tendsto εs atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun m => hεs_pos m⟩
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun m : ℕ => ε₀ / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h1
    exact h2
  let w_seq : ℕ → SpaceTime n → ℝ := fun m => dTime (mollify n (εs m) (Q.indicator u))
  have hmem : ∀ m : ℕ, MemLp (w_seq m) 2 (volume.restrict Q') := fun m => by
    have hcont : Continuous (w_seq m) := dTime_mollify_continuous (hεs_pos m) hu_int
    have hsq : IntegrableOn (fun z : SpaceTime n => (w_seq m z) ^ 2) Q' volume :=
      ((hcont.pow 2).continuousOn.integrableOn_compact hK).mono_set hQ'K
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsq
  obtain ⟨v, hv_lp, hv_bd, hv_lim⟩ := exists_weak_limit_L2 hB hmem (fun m => hbd (εs m) (hεs_pos m) (hεs_lt m))
  refine ⟨v, hv_lp, hv_bd, ?_⟩
  intro φ ⟨hφ_cd, hφ_supp, hφ_sub⟩
  have hφ_lp : MemLp φ 2 (volume.restrict Q') :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict Q'
  have ⟨hdt_sub, _, _, hdt_cont, _, _, _⟩ := cutoff_exists_deriv_bounds hφ_cd hφ_supp
  have hdt_supp : HasCompactSupport (dTime φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ((subset_tsupport _).trans hdt_sub)
  have hdt_lp : MemLp (dTime φ) 2 volume := hdt_cont.memLp_of_hasCompactSupport hdt_supp
  have hseq_eq : ∀ m : ℕ,
      (∫ z in Q', w_seq m z * φ z) = -(∫ z : SpaceTime n, (1 : ℝ) * mollify n (εs m) (Q.indicator u) z * dTime φ z) := by
    intro m
    have hset : (∫ z in Q', w_seq m z * φ z) = ∫ z : SpaceTime n, w_seq m z * φ z := by
      rw [← MeasureTheory.integral_indicator hQ'_open.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q'
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hφ_sub h))]
    rw [hset]
    have hibp := integral_mul_dTime_eq_neg hQ'_open
      (F := mollify n (εs m) (Q.indicator u)) (F' := w_seq m) (G := φ) (G' := dTime φ)
      (mollify_continuous (hεs_pos m) hu_int).continuousOn
      (dTime_mollify_continuous (hεs_pos m) hu_int).continuousOn
      (fun z _ => hasDerivAt_time_of_zero (F := mollify n (εs m) (Q.indicator u))
        (by dsimp only [w_seq]; rw [dTime_mollify_eq (hεs_pos m) hu_int z]; exact mollify_hasDerivAt_time (hεs_pos m) hu_int z))
      hφ_cd.continuous hdt_cont hφ_supp hφ_sub
      (fun z => hasDerivAt_time_of_zero (contDiff_hasDerivAt_time hφ_cd z))
    rw [hibp]; congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have htend_rhs : Tendsto (fun m : ℕ => -(∫ z : SpaceTime n, (1 : ℝ) * mollify n (εs m) (Q.indicator u) z * dTime φ z))
      atTop (𝓝 (-(∫ z : SpaceTime n, (1 : ℝ) * Q.indicator u z * dTime φ z))) := by
    have ht := tendsto_integral_mul_of_L2 (b := fun _ : SpaceTime n => (1 : ℝ)) (B := 1)
      continuous_const (fun _ => by simp) zero_le_one hu_lp hdt_lp
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε hu_lp).1)
      (Filter.Eventually.of_forall fun _ => hdt_lp)
      (mollify_tendsto_L2 hu_lp)
      (by simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]; exact tendsto_const_nhds)
    exact (ht.comp hεs_tend).neg
  have hlim_eq : -(∫ z : SpaceTime n, (1 : ℝ) * Q.indicator u z * dTime φ z) =
      -(∫ z in Q', u z * fderiv ℝ φ z (OMA.S_mo_436545.timeDirection n)) := by
    congr 1
    rw [← MeasureTheory.integral_indicator hQ'_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Q'
    · dsimp only
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hQ'Q hz), one_mul,
          fderiv_timeDirection_eq_dTime (hφ_cd.differentiable (by decide) z)]
    · dsimp only
      rw [Set.indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport (fun h => hz (hφ_sub (hdt_sub h))), mul_zero]
  rw [hlim_eq] at htend_rhs
  have htend_lhs : Tendsto (fun m : ℕ => ∫ z in Q', w_seq m z * φ z)
      atTop (𝓝 (-(∫ z in Q', u z * fderiv ℝ φ z (OMA.S_mo_436545.timeDirection n)))) := by
    simpa only [hseq_eq] using htend_rhs
  exact hv_lim φ _ hφ_lp htend_lhs

lemma exists_weak_space_deriv_from_mollify {n : ℕ} {Q Q' K : Set (SpaceTime n)}
    {g : SpaceTime n → ℝ} {ε₀ B : ℝ} (i : Fin n)
    (hε₀ : 0 < ε₀) (hB : 0 ≤ B)
    (hQ_open : IsOpen Q) (hQ'_open : IsOpen Q') (hQ'Q : Q' ⊆ Q) (hK : IsCompact K) (hQ'K : Q' ⊆ K)
    (hg_lp : MemLp (Q.indicator g) 2 volume) (hg_int : Integrable (Q.indicator g) volume)
    (hbd : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∫ z in Q', (dSpace i (mollify n ε (Q.indicator g)) z) ^ 2) ≤ B) :
    ∃ h : SpaceTime n → ℝ, MemLp h 2 (volume.restrict Q') ∧
      (∫ z in Q', (h z) ^ 2) ≤ B ∧
      OMA.S_mo_436545.WeakDerivative Q' (OMA.S_mo_436545.spatialDirection i) g h := by
  let εs : ℕ → ℝ := fun m => ε₀ / ((m : ℝ) + 2)
  have hεs_pos : ∀ m : ℕ, 0 < εs m := fun m => div_pos hε₀ (by positivity)
  have hεs_lt : ∀ m : ℕ, εs m < ε₀ := fun m => by
    dsimp only [εs]
    have hgt : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact div_lt_self hε₀ hgt
  have hεs_tend : Tendsto εs atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun m => hεs_pos m⟩
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w_seq : ℕ → SpaceTime n → ℝ := fun m => dSpace i (mollify n (εs m) (Q.indicator g))
  have hmem : ∀ m : ℕ, MemLp (w_seq m) 2 (volume.restrict Q') := fun m => by
    have hcont : Continuous (w_seq m) := dSpace_mollify_continuous (hεs_pos m) hg_int i
    have hsq : IntegrableOn (fun z : SpaceTime n => (w_seq m z) ^ 2) Q' volume :=
      ((hcont.pow 2).continuousOn.integrableOn_compact hK).mono_set hQ'K
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr hsq
  obtain ⟨h, hh_lp, hh_bd, hh_lim⟩ := exists_weak_limit_L2 hB hmem (fun m => hbd (εs m) (hεs_pos m) (hεs_lt m))
  refine ⟨h, hh_lp, hh_bd, ?_⟩
  intro φ ⟨hφ_cd, hφ_supp, hφ_sub⟩
  have hφ_lp : MemLp φ 2 (volume.restrict Q') :=
    (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp).restrict Q'
  have ⟨_, hds_sub, _, _, hds_cont, _, _⟩ := cutoff_exists_deriv_bounds hφ_cd hφ_supp
  have hds_supp : HasCompactSupport (dSpace i φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ((subset_tsupport _).trans (hds_sub i))
  have hds_lp : MemLp (dSpace i φ) 2 volume := (hds_cont i).memLp_of_hasCompactSupport hds_supp
  have hseq_eq : ∀ m : ℕ,
      (∫ z in Q', w_seq m z * φ z) = -(∫ z : SpaceTime n, (1 : ℝ) * mollify n (εs m) (Q.indicator g) z * dSpace i φ z) := by
    intro m
    have hset : (∫ z in Q', w_seq m z * φ z) = ∫ z : SpaceTime n, w_seq m z * φ z := by
      rw [← MeasureTheory.integral_indicator hQ'_open.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ Q'
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hφ_sub h))]
    rw [hset]
    have hibp := integral_mul_dSpace_eq_neg i hQ'_open
      (F := mollify n (εs m) (Q.indicator g)) (F' := w_seq m) (G := φ) (G' := dSpace i φ)
      (mollify_continuous (hεs_pos m) hg_int).continuousOn
      (dSpace_mollify_continuous (hεs_pos m) hg_int i).continuousOn
      (fun z _ => by
        dsimp only [w_seq]; rw [dSpace_mollify_eq (hεs_pos m) hg_int i z]
        exact mollify_hasDerivAt_space (hεs_pos m) hg_int i z)
      hφ_cd.continuous (hds_cont i) hφ_supp hφ_sub
      (contDiff_hasDerivAt_space hφ_cd i)
    rw [hibp]; congr 1
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  have htend_rhs : Tendsto (fun m : ℕ => -(∫ z : SpaceTime n, (1 : ℝ) * mollify n (εs m) (Q.indicator g) z * dSpace i φ z))
      atTop (𝓝 (-(∫ z : SpaceTime n, (1 : ℝ) * Q.indicator g z * dSpace i φ z))) := by
    have ht := tendsto_integral_mul_of_L2 (b := fun _ : SpaceTime n => (1 : ℝ)) (B := 1)
      continuous_const (fun _ => by simp) zero_le_one hg_lp hds_lp
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (mollify_L2_le hε hg_lp).1)
      (Filter.Eventually.of_forall fun _ => hds_lp)
      (mollify_tendsto_L2 hg_lp)
      (by simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]; exact tendsto_const_nhds)
    exact (ht.comp hεs_tend).neg
  have hlim_eq : -(∫ z : SpaceTime n, (1 : ℝ) * Q.indicator g z * dSpace i φ z) =
      -(∫ z in Q', g z * fderiv ℝ φ z (OMA.S_mo_436545.spatialDirection i)) := by
    congr 1
    rw [← MeasureTheory.integral_indicator hQ'_open.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ Q'
    · dsimp only
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hQ'Q hz), one_mul,
          fderiv_spatialDirection_eq_dSpace i (hφ_cd.differentiable (by decide) z)]
    · dsimp only
      rw [Set.indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport (fun h => hz (hφ_sub (hds_sub i h))), mul_zero]
  rw [hlim_eq] at htend_rhs
  have htend_lhs : Tendsto (fun m : ℕ => ∫ z in Q', w_seq m z * φ z)
      atTop (𝓝 (-(∫ z in Q', g z * fderiv ℝ φ z (OMA.S_mo_436545.spatialDirection i)))) := by
    simpa only [hseq_eq] using htend_rhs
  exact hh_lim φ _ hφ_lp htend_lhs

lemma exists_smooth_cutoff_on_prod {n : ℕ} {J I : Set ℝ} {K U : Set (Space n)}
    (hJ : IsCompact J) (hI : IsOpen I) (hJI : J ⊆ I)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : SpaceTime n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ I ×ˢ U ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∀ z ∈ J ×ˢ K, φ z = 1) := by
  obtain ⟨φt, hφt_cd, hφt_supp, hφt_sub, hφt_01, hφt_one⟩ :=
    exists_smooth_cutoff_on_compact hJ hI hJI
  obtain ⟨φx, hφx_cd, hφx_supp, hφx_sub, hφx_01, hφx_one⟩ :=
    exists_smooth_cutoff_on_compact hK hU hKU
  let φ : SpaceTime n → ℝ := fun z => φt z.1 * φx z.2
  have htsupp_sub : tsupport φ ⊆ tsupport φt ×ˢ tsupport φx := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport φt).prod (isClosed_tsupport φx))
    rw [Function.mem_support] at hz
    exact ⟨subset_tsupport φt (by rw [Function.mem_support]; intro h0; exact hz (by simp [φ, h0])),
           subset_tsupport φx (by rw [Function.mem_support]; intro h0; exact hz (by simp [φ, h0]))⟩
  refine ⟨φ, (hφt_cd.comp contDiff_fst).mul (hφx_cd.comp contDiff_snd),
    HasCompactSupport.of_support_subset_isCompact (hφt_supp.isCompact.prod hφx_supp.isCompact)
      ((subset_tsupport φ).trans htsupp_sub),
    htsupp_sub.trans (Set.prod_mono hφt_sub hφx_sub),
    fun z => ⟨mul_nonneg (hφt_01 z.1).1 (hφx_01 z.2).1,
      (mul_le_mul (hφt_01 z.1).2 (hφx_01 z.2).2 (hφx_01 z.2).1 zero_le_one).trans_eq (one_mul 1)⟩,
    fun z hz => by simp [φ, hφt_one z.1 hz.1, hφx_one z.2 hz.2]⟩

lemma main_proof :
    ∀ (n : ℕ) (Ω inner : Set (Space n)) (a b T : ℝ)
      (A : Space n → Fin n → Fin n → ℝ) (ell : ℝ),
      0 < n → IsOpen Ω → Bornology.IsBounded Ω → IsOpen inner →
      IsCompact (closure inner) → closure inner ⊆ Ω →
      0 < a → a < b → b < T → 0 < ell →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω) →
      (∀ x ∈ Ω, ∀ i j, A x i j = A x j i) →
      (∀ x ∈ Ω, ∀ ξ : Space n,
        ell * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ ξ : Space n,
        (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i)^2)) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u f : SpaceTime n → ℝ) (g : Fin n → SpaceTime n → ℝ),
          let Q := OMA.S_mo_436545.cylinder 0 T Ω
          let Q' := OMA.S_mo_436545.cylinder a b inner
          MemLp u 2 (volume.restrict Q) → MemLp f 2 (volume.restrict Q) →
          (∀ i, MemLp (g i) 2 (volume.restrict Q) ∧
            OMA.S_mo_436545.WeakDerivative Q (OMA.S_mo_436545.spatialDirection i) u (g i)) →
          OMA.S_mo_436545.IsSolution Q A u f g →
          ∃ (v : SpaceTime n → ℝ) (h : Fin n → Fin n → SpaceTime n → ℝ),
            MemLp v 2 (volume.restrict Q') ∧
            OMA.S_mo_436545.WeakDerivative Q' (OMA.S_mo_436545.timeDirection n) u v ∧
            (∀ i j, MemLp (h i j) 2 (volume.restrict Q') ∧
              OMA.S_mo_436545.WeakDerivative Q' (OMA.S_mo_436545.spatialDirection i) (g j) (h i j)) ∧
            OMA.S_mo_436545.squareIntegral Q' u +
              (∑ i, OMA.S_mo_436545.squareIntegral Q' (g i)) +
              (∑ i, ∑ j, OMA.S_mo_436545.squareIntegral Q' (h i j)) +
              OMA.S_mo_436545.squareIntegral Q' v ≤
                C * (OMA.S_mo_436545.squareIntegral Q u + OMA.S_mo_436545.squareIntegral Q f) := by
  intro n Ω inner a b T A ell hn hΩ hΩ_bd hinner hcl_comp hcl_sub ha hab hbT hell
    hA_smooth hA_symm hA_lo_sp hA_hi_sp
  have hA_lo : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, ell * (∑ i, (ξ i) ^ 2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j :=
    fun x hx ξ => hA_lo_sp x hx ((EuclideanSpace.equiv (Fin n) ℝ).symm ξ)
  have hA_hi : ∀ x ∈ Ω, ∀ ξ : Fin n → ℝ, (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i) ^ 2) :=
    fun x hx ξ => hA_hi_sp x hx ((EuclideanSpace.equiv (Fin n) ℝ).symm ξ)
  -- Construct 5 nested spatial layers: closure inner ⊆ U₁ ⊆ K₁ ⊆ U₂ ⊆ K₂ ⊆ U₃ ⊆ K₃ ⊆ U₄ ⊆ K₄ ⊆ U₅ ⊆ K₅ ⊆ Ω
  obtain ⟨U₁, K₁, _, hU₁, hK₁, _, hclU₁, hU₁K₁, hK₁Ω, _⟩ :=
    exists_compact_layer_between hcl_comp hΩ hcl_sub
  obtain ⟨U₂, K₂, _, hU₂, hK₂, _, hK₁U₂, hU₂K₂, hK₂Ω, _⟩ :=
    exists_compact_layer_between hK₁ hΩ hK₁Ω
  obtain ⟨U₃, K₃, _, hU₃, hK₃, _, hK₂U₃, hU₃K₃, hK₃Ω, _⟩ :=
    exists_compact_layer_between hK₂ hΩ hK₂Ω
  obtain ⟨U₄, K₄, _, hU₄, hK₄, _, hK₃U₄, hU₄K₄, hK₄Ω, _⟩ :=
    exists_compact_layer_between hK₃ hΩ hK₃Ω
  obtain ⟨U₅, K₅, _, hU₅, hK₅, _, hK₄U₅, hU₅K₅, hK₅Ω, _⟩ :=
    exists_compact_layer_between hK₄ hΩ hK₄Ω
  -- Extract ball buffers K₂ -> U₃ and K₄ -> U₅
  obtain ⟨_, _, r₂₃, _, _, hr₂₃, hK₂V₂₃, hV₂₃K', _, hcb₂₃'⟩ :=
    exists_compact_layer_between hK₂ hU₃ hK₂U₃
  have hcb₂₃ : ∀ x ∈ K₂, Metric.closedBall x r₂₃ ⊆ U₃ := fun x hx => hcb₂₃' x (hV₂₃K' (hK₂V₂₃ hx))
  obtain ⟨_, _, r₄₅, _, _, hr₄₅, hK₄V₄₅, hV₄₅K', _, hcb₄₅'⟩ :=
    exists_compact_layer_between hK₄ hU₅ hK₄U₅
  have hcb₄₅ : ∀ x ∈ K₄, Metric.closedBall x r₄₅ ⊆ U₅ := fun x hx => hcb₄₅' x (hV₄₅K' (hK₄V₄₅ hx))
  -- Construct 5 nested time intervals inside Ioo 0 T
  let δt : ℝ := min a (T - b) / 10
  have hδt : 0 < δt := div_pos (lt_min ha (by linarith)) (by norm_num)
  let I₁ : Set ℝ := Ioo (a - δt) (b + δt)
  let J₁ : Set ℝ := Icc (a - δt) (b + δt)
  let I₂ : Set ℝ := Ioo (a - 2 * δt) (b + 2 * δt)
  let J₂ : Set ℝ := Icc (a - 2 * δt) (b + 2 * δt)
  let I₃ : Set ℝ := Ioo (a - 3 * δt) (b + 3 * δt)
  let J₃ : Set ℝ := Icc (a - 3 * δt) (b + 3 * δt)
  let I₄ : Set ℝ := Ioo (a - 4 * δt) (b + 4 * δt)
  let J₄ : Set ℝ := Icc (a - 4 * δt) (b + 4 * δt)
  let I₅ : Set ℝ := Ioo (a - 5 * δt) (b + 5 * δt)
  let Q := OMA.S_mo_436545.cylinder 0 T Ω
  let Q' := OMA.S_mo_436545.cylinder a b inner
  let Q₁ := I₁ ×ˢ U₁
  let Q₂ := I₂ ×ˢ U₂
  let Q₃ := I₃ ×ˢ U₃
  let Q₄ := I₄ ×ˢ U₄
  let Q₅ := I₅ ×ˢ U₅
  have hQ_open : IsOpen Q := isOpen_Ioo.prod hΩ
  have hQ'_open : IsOpen Q' := isOpen_Ioo.prod hinner
  have hQ₁_open : IsOpen Q₁ := isOpen_Ioo.prod hU₁
  have hQ₂_open : IsOpen Q₂ := isOpen_Ioo.prod hU₂
  have hQ₃_open : IsOpen Q₃ := isOpen_Ioo.prod hU₃
  have hQ₄_open : IsOpen Q₄ := isOpen_Ioo.prod hU₄
  have hQ₅_open : IsOpen Q₅ := isOpen_Ioo.prod hU₅
  have hI_sub : Icc a b ⊆ I₁ ∧ I₁ ⊆ J₁ ∧ J₁ ⊆ I₂ ∧ I₂ ⊆ J₂ ∧ J₂ ⊆ I₃ ∧ I₃ ⊆ J₃ ∧ J₃ ⊆ I₄ ∧ I₄ ⊆ J₄ ∧ J₄ ⊆ I₅ ∧ I₅ ⊆ Ioo 0 T := by
    have hδa : 10 * δt ≤ a := by dsimp only [δt]; linarith [min_le_left a (T - b)]
    have hδb : 10 * δt ≤ T - b := by dsimp only [δt]; linarith [min_le_right a (T - b)]
    refine ⟨fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Ioo_subset_Icc_self,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Ioo_subset_Icc_self,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Ioo_subset_Icc_self,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      Ioo_subset_Icc_self,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hQ'Q₁ : Q' ⊆ Q₁ := Set.prod_mono (Ioo_subset_Icc_self.trans hI_sub.1) (subset_closure.trans hclU₁)
  have hQ₁Q₂ : Q₁ ⊆ Q₂ := Set.prod_mono (hI_sub.2.1.trans hI_sub.2.2.1) (hU₁K₁.trans hK₁U₂)
  have hQ₂Q₃ : Q₂ ⊆ Q₃ := Set.prod_mono (hI_sub.2.2.2.1.trans hI_sub.2.2.2.2.1) (hU₂K₂.trans hK₂U₃)
  have hQ₃Q₄ : Q₃ ⊆ Q₄ := Set.prod_mono (hI_sub.2.2.2.2.2.1.trans hI_sub.2.2.2.2.2.2.1) (hU₃K₃.trans hK₃U₄)
  have hQ₄Q₅ : Q₄ ⊆ Q₅ := Set.prod_mono (hI_sub.2.2.2.2.2.2.2.1.trans hI_sub.2.2.2.2.2.2.2.2.1) (hU₄K₄.trans hK₄U₅)
  have hQ₅Q : Q₅ ⊆ Q := Set.prod_mono hI_sub.2.2.2.2.2.2.2.2.2 (hU₅K₅.trans hK₅Ω)
  have hQ'Q : Q' ⊆ Q := hQ'Q₁.trans (hQ₁Q₂.trans (hQ₂Q₃.trans (hQ₃Q₄.trans (hQ₄Q₅.trans hQ₅Q))))
  -- Construct 3 smooth cutoffs θ, η, ζ and derivative bounds
  obtain ⟨θ, hθ_cd, hθ_supp, hθ_sub, hθ_01, hθ_one_K⟩ :=
    exists_smooth_cutoff_on_prod isCompact_Icc isOpen_Ioo hI_sub.1 hcl_comp hU₁ hclU₁
  obtain ⟨η, hη_cd, hη_supp, hη_sub, hη_01, hη_one_K⟩ :=
    exists_smooth_cutoff_on_prod isCompact_Icc isOpen_Ioo hI_sub.2.2.1 hK₁ hU₂ hK₁U₂
  obtain ⟨ζ, hζ_cd, hζ_supp, hζ_sub, hζ_01, hζ_one_K⟩ :=
    exists_smooth_cutoff_on_prod isCompact_Icc isOpen_Ioo hI_sub.2.2.2.2.2.2.1 hK₃ hU₄ hK₃U₄
  obtain ⟨_, _, _, _, _, _, M_θ, hM_θ0, _, hθ_ds⟩ := cutoff_exists_deriv_bounds hθ_cd hθ_supp
  obtain ⟨_, _, _, _, _, _, M_η, hM_η0, hη_dt, hη_ds⟩ := cutoff_exists_deriv_bounds hη_cd hη_supp
  obtain ⟨_, _, _, _, _, _, M_ζ, hM_ζ0, hζ_dt, hζ_ds⟩ := cutoff_exists_deriv_bounds hζ_cd hζ_supp
  obtain ⟨M_A, hM_A0, hM_A⟩ := exists_coeff_deriv_bound hΩ hK₃ hK₃Ω hA_smooth
  -- Uniform mollifier buffer ε₀
  let r_x : ℝ := min r₂₃ r₄₅
  have hr_x : 0 < r_x := lt_min hr₂₃ hr₄₅
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ε₀ : ℝ := min δt (r_x / (n : ℝ))
  have hε₀ : 0 < ε₀ := lt_min hδt (div_pos hr_x hn_pos)
  have hε_t_le : ∀ {ε : ℝ}, ε < ε₀ → ε / 2 < δt := fun {ε} h => by
    have h1 : ε < δt := lt_of_lt_of_le h (min_le_left δt (r_x / (n : ℝ)))
    linarith [h1, hδt]
  have hε_x_le : ∀ {ε : ℝ}, ε < ε₀ → (n : ℝ) * (ε / 2) ≤ r_x := fun {ε} h => by
    have h1 : ε < r_x / (n : ℝ) := lt_of_lt_of_le h (min_le_right δt (r_x / (n : ℝ)))
    have h2 : (n : ℝ) * ε < r_x := by rwa [lt_div_iff₀ hn_pos, mul_comm] at h1
    linarith [h2, hr_x]
  have htsupp_rho_le : ∀ {ε : ℝ} (hε : 0 < ε) (z y : SpaceTime n),
      y ∈ tsupport (fun w : SpaceTime n => ρ_eps n ε (z - w)) →
        |z.1 - y.1| ≤ ε / 2 ∧ ‖z.2 - y.2‖ ≤ (n : ℝ) * (ε / 2) := by
    intro ε hε z y hy
    let S : Set (SpaceTime n) := {w : SpaceTime n | |z.1 - w.1| ≤ ε / 2 ∧ ‖z.2 - w.2‖ ≤ (n : ℝ) * (ε / 2)}
    have hS_closed : IsClosed S :=
      (isClosed_le (continuous_abs.comp (continuous_const.sub continuous_fst)) continuous_const).inter
        (isClosed_le ((continuous_const.sub continuous_snd).norm) continuous_const)
    have hsub : tsupport (fun w : SpaceTime n => ρ_eps n ε (z - w)) ⊆ S := by
      refine closure_minimal (fun w hw => ?_) hS_closed
      rw [Function.mem_support] at hw
      exact ρ_eps_norm_le_of_ne_zero hε hw
    exact hsub hy
  have hbuf₂₃_supp : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ Q₂,
      tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₃ := by
    intro ε hε hε_lt z hz y hy
    have ⟨ht, hx⟩ := htsupp_rho_le hε z y hy
    have ht' : |z.1 - y.1| < δt := ht.trans_lt (hε_t_le hε_lt)
    have hx' : ‖y.2 - z.2‖ ≤ r₂₃ := by
      rw [norm_sub_rev]; exact (hx.trans (hε_x_le hε_lt)).trans (min_le_left _ _)
    refine ⟨⟨?_, ?_⟩, hcb₂₃ z.2 (hU₂K₂ hz.2) ?_⟩
    · have := (abs_lt.mp ht').2; linarith [hz.1.1]
    · have := (abs_lt.mp ht').1; linarith [hz.1.2]
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx'
  have hbuf₂₃_pt : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ Q₂, ∀ y : SpaceTime n,
      (ρ_eps n ε (z - y) ≠ 0 ∨ ∃ i : Fin n, dSpace_ρ n ε i (z - y) ≠ 0) → y ∈ Q₃ := by
    intro ε hε hε_lt z hz y hne
    have ⟨ht, hx⟩ : |z.1 - y.1| ≤ ε / 2 ∧ ‖z.2 - y.2‖ ≤ (n : ℝ) * (ε / 2) := by
      rcases hne with h1 | ⟨i, h2⟩
      · exact ρ_eps_norm_le_of_ne_zero hε h1
      · exact dSpace_ρ_norm_le_of_ne_zero hε i h2
    have ht' : |z.1 - y.1| < δt := ht.trans_lt (hε_t_le hε_lt)
    have hx' : ‖y.2 - z.2‖ ≤ r₂₃ := by
      rw [norm_sub_rev]; exact (hx.trans (hε_x_le hε_lt)).trans (min_le_left _ _)
    refine ⟨⟨?_, ?_⟩, hcb₂₃ z.2 (hU₂K₂ hz.2) ?_⟩
    · have := (abs_lt.mp ht').2; linarith [hz.1.1]
    · have := (abs_lt.mp ht').1; linarith [hz.1.2]
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx'
  have hbuf₄₅_supp : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ z ∈ Q₄,
      tsupport (fun y : SpaceTime n => ρ_eps n ε (z - y)) ⊆ Q₅ := by
    intro ε hε hε_lt z hz y hy
    have ⟨ht, hx⟩ := htsupp_rho_le hε z y hy
    have ht' : |z.1 - y.1| < δt := ht.trans_lt (hε_t_le hε_lt)
    have hx' : ‖y.2 - z.2‖ ≤ r₄₅ := by
      rw [norm_sub_rev]; exact (hx.trans (hε_x_le hε_lt)).trans (min_le_right _ _)
    refine ⟨⟨?_, ?_⟩, hcb₄₅ z.2 (hU₄K₄ hz.2) ?_⟩
    · have := (abs_lt.mp ht').2; linarith [hz.1.1]
    · have := (abs_lt.mp ht').1; linarith [hz.1.2]
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact hx'
  -- Finite measure of Q
  have hQ_fin : volume Q < ⊤ := by
    obtain ⟨R, hR⟩ := hΩ_bd.subset_closedBall (0 : Space n)
    have hΩ_fin : volume Ω < ⊤ := (measure_mono hR).trans_lt (isCompact_closedBall (0 : Space n) R).measure_lt_top
    have hI_fin : volume (Ioo (0 : ℝ) T) < ⊤ := measure_Ioo_lt_top
    change (volume.prod volume) (Ioo (0 : ℝ) T ×ˢ Ω) < ⊤
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hI_fin hΩ_fin
  haveI : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
  have hQ₅_fin : volume Q₅ < ⊤ := (measure_mono hQ₅Q).trans_lt hQ_fin
  haveI : IsFiniteMeasure (volume.restrict Q₅) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ₅_fin⟩
  -- Define explicit uniform constants (independent of u, f, g)
  let C_cacc : ℝ := (2 / ell) * (M_ζ + 1 / 2 + 2 * (n : ℝ) ^ 3 * M_ζ ^ 2 * ell⁻¹ ^ 2 / ell)
  let C_F : ℝ := 2 * (n : ℝ) * (((n : ℝ) ^ 2 * M_A * C_β1 / 2) ^ 2 + M_A ^ 2)
  let C_t0 : ℝ := 4 + 2 * M_η * ell⁻¹ + 8 * (n : ℝ) ^ 3 * M_η ^ 2 * ell⁻¹ ^ 2 + 4 * (n : ℝ) ^ 2 * C_F
  let C_time : ℝ := C_t0 * (1 + C_cacc)
  let C_H : ℝ := (n : ℝ) * M_θ + (n : ℝ) / ell
  let C_G : ℝ := 2 * (n : ℝ) ^ 3 * M_A ^ 2 / ell + 8 * (n : ℝ) ^ 3 * M_θ ^ 2 * ell⁻¹ ^ 2 / ell +
      2 * (n : ℝ) ^ 2 * M_θ * M_A + M_θ
  let C_hess : ℝ := (2 / ell) * (3 * C_H * (1 + C_time) + (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * C_cacc)
  let C : ℝ := 1 + C_cacc + C_time + (n : ℝ) ^ 2 * C_hess
  have hCc_nn : 0 ≤ C_cacc := by dsimp only [C_cacc]; positivity
  have hCF_nn : 0 ≤ C_F := by
    dsimp only [C_F]
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hCt0_nn : 0 ≤ C_t0 := by dsimp only [C_t0]; positivity
  have hCt_nn : 0 ≤ C_time := mul_nonneg hCt0_nn (by linarith)
  have hCH_nn : 0 ≤ C_H := by dsimp only [C_H]; positivity
  have hCG_nn : 0 ≤ C_G := by dsimp only [C_G]; positivity
  have hCh_nn : 0 ≤ C_hess := by
    dsimp only [C_hess]
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCH_nn) (by linarith))
        (mul_nonneg (add_nonneg (by positivity) hCG_nn) hCc_nn))
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 ≤ (n : ℝ) ^ 2 * C_hess := mul_nonneg (sq_nonneg _) hCh_nn
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro u f g
  dsimp only
  intro hu_Q hf_Q hg_Q hsol
  -- Convert L^2(Q) to L^2(SpaceTime n) and L^1(SpaceTime n) indicators
  have hu_lp : MemLp (Q.indicator u) 2 volume := (memLp_indicator_iff_restrict hQ_open.measurableSet).mpr hu_Q
  have hu_int : Integrable (Q.indicator u) volume :=
    (integrable_indicator_iff hQ_open.measurableSet).mpr (hu_Q.integrable (by norm_num))
  have hf_lp : MemLp (Q.indicator f) 2 volume := (memLp_indicator_iff_restrict hQ_open.measurableSet).mpr hf_Q
  have hf_int : Integrable (Q.indicator f) volume :=
    (integrable_indicator_iff hQ_open.measurableSet).mpr (hf_Q.integrable (by norm_num))
  have hg_lp : ∀ i : Fin n, MemLp (Q.indicator (g i)) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hQ_open.measurableSet).mpr (hg_Q i).1
  have hg_int : ∀ i : Fin n, Integrable (Q.indicator (g i)) volume :=
    fun i => (integrable_indicator_iff hQ_open.measurableSet).mpr ((hg_Q i).1.integrable (by norm_num))
  have hF_lp : ∀ i : Fin n, MemLp (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) 2 volume := by
    intro i
    rw [memLp_indicator_iff_restrict hQ₅_open.measurableSet]
    refine memLp_finset_sum Finset.univ fun j _ => ?_
    have hg5 : MemLp (g j) 2 (volume.restrict Q₅) := (hg_Q j).1.mono_measure (Measure.restrict_mono hQ₅Q le_rfl)
    have hA_meas : AEStronglyMeasurable (fun y : SpaceTime n => A y.2 i j) (volume.restrict Q₅) := by
      have hc : ContinuousOn (fun y : SpaceTime n => A y.2 i j) Q₅ :=
        (hA_smooth i j).continuousOn.comp continuousOn_snd (fun y hy => (hQ₅Q hy).2)
      exact hc.aestronglyMeasurable hQ₅_open.measurableSet
    refine (hg5.abs.const_mul ell⁻¹).mono' (hA_meas.mul hg5.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hQ₅_open.measurableSet] with y hy
    have hbd := elliptic_entry_bound hell (hA_symm y.2 (hQ₅Q hy).2) (hA_lo y.2 (hQ₅Q hy).2) (hA_hi y.2 (hQ₅Q hy).2) i j
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have hF_int : ∀ i : Fin n, Integrable (Q₅.indicator (fun y : SpaceTime n => ∑ j, A y.2 i j * g j y)) volume :=
    fun i => (integrable_indicator_iff hQ₅_open.measurableSet).mpr
      (((memLp_indicator_iff_restrict hQ₅_open.measurableSet).mp (hF_lp i)).integrable (by norm_num))
  -- Energy Estimate 1 (Caccioppoli on Q₃)
  have hE1 : (∑ i : Fin n, ∫ z in Q₃, (g i z) ^ 2) ≤
      C_cacc * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) :=
    caccioppoli_gradient_estimate hn hell hε₀ hM_ζ0 hQ_open hQ₃_open.measurableSet hQ₄_open hQ₅_open.measurableSet
      hQ₃Q₄ hQ₄Q₅ hQ₅Q (fun z hz => hz.2) hA_symm hA_lo hA_hi hζ_cd hζ_supp hζ_sub hζ_01
      (fun z hz => hζ_one_K z ⟨hI_sub.2.2.2.2.2.1 hz.1, hU₃K₃ hz.2⟩) hζ_dt hζ_ds hbuf₄₅_supp
      hu_lp hu_int hf_lp hf_int hg_lp hg_int hF_lp hF_int (fun i => (hg_Q i).2) hsol
  -- Energy Estimate 2 (Time derivative on Q₁, uniformly in 0 < ε < ε₀)
  have hnn_u : 0 ≤ ∫ z in Q, (u z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hnn_f : 0 ≤ ∫ z in Q, (f z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hE2 : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2) ≤
        C_time * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
    intro ε hε hε_lt
    have ht := time_derivative_estimate hn hell hr₂₃ hε ((hε_x_le hε_lt).trans (min_le_left _ _))
      hM_A0 hM_η0 hΩ isOpen_Ioo hU₂ hQ_open hQ₁_open.measurableSet hQ₃_open.measurableSet hQ₅_open.measurableSet
      hK₃Ω hU₃K₃ rfl hQ₁Q₂ hQ₂Q₃ (hQ₃Q₄.trans hQ₄Q₅) hQ₅Q
      (fun x hx => hcb₂₃ x (hU₂K₂ hx)) (hbuf₂₃_supp ε hε hε_lt) (hbuf₂₃_pt ε hε hε_lt)
      hA_smooth hA_symm hA_lo hA_hi hM_A hη_cd hη_supp hη_sub hη_01
      (fun z hz => hη_one_K z ⟨hI_sub.2.1 hz.1, hU₁K₁ hz.2⟩) hη_dt hη_ds
      hu_int hf_lp hf_int hg_lp hg_int hF_int (fun i => (hg_Q i).2) hsol
    have hsum : (∫ z in Q, (f z) ^ 2) + (∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) ≤
        (1 + C_cacc) * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hCt0_nn
    calc
      (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2)
        ≤ C_t0 * ((∫ z in Q, (f z) ^ 2) + ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) := ht
      _ ≤ C_t0 * ((1 + C_cacc) * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2))) := hmul
      _ = C_time * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by dsimp only [C_time]; ring
  -- Energy Estimate 3 (Spatial Hessian on Q', uniformly in 0 < ε < ε₀)
  have hE3 : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (mollify n ε (Q.indicator (g k))) z) ^ 2) ≤
        C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
    intro ε hε hε_lt
    have hdt_int : IntegrableOn (fun z : SpaceTime n => (dTime (mollify n ε (Q.indicator u)) z) ^ 2) Q₁ volume :=
      (((dTime_mollify_continuous hε hu_int).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod hK₁)).mono_set (Set.prod_mono hI_sub.2.1 hU₁K₁)
    have hh := spatial_hessian_estimate hn hell hr₂₃ hε ((hε_x_le hε_lt).trans (min_le_left _ _))
      hM_A0 hM_θ0 hΩ isOpen_Ioo hU₂ hQ_open hQ'_open.measurableSet hQ₁_open hQ₃_open.measurableSet hQ₅_open.measurableSet
      hK₃Ω hU₃K₃ rfl hQ'Q₁ hQ₁Q₂ hQ₂Q₃ (hQ₃Q₄.trans hQ₄Q₅) hQ₅Q
      (fun x hx => hcb₂₃ x (hU₂K₂ hx)) (hbuf₂₃_supp ε hε hε_lt) (hbuf₂₃_pt ε hε hε_lt)
      hA_smooth hA_symm hA_lo hA_hi hM_A hθ_cd hθ_supp hθ_sub hθ_01
      (fun z hz => hθ_one_K z ⟨Ioo_subset_Icc_self hz.1, subset_closure hz.2⟩) hθ_ds
      hu_int hf_lp hf_int hg_lp hg_int hF_int (fun i => (hg_Q i).2) hsol hdt_int
    have h1 : (∫ z in Q, (f z) ^ 2) + (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2) ≤
        (1 + C_time) * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
      linarith [hE2 ε hε hε_lt]
    have h2 : 3 * C_H * ((∫ z in Q, (f z) ^ 2) + (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2)) ≤
        3 * C_H * (1 + C_time) * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hCH_nn)
      linarith
    have h3 : (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * (∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) ≤
        (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * C_cacc * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
      have hnn : 0 ≤ 3 * C_H * (n : ℝ) ^ 2 * C_F + C_G := by positivity
      have := mul_le_mul_of_nonneg_left hE1 hnn
      linarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hell.le)
    calc
      (∑ k : Fin n, ∑ i : Fin n, ∫ z in Q', (dSpace i (mollify n ε (Q.indicator (g k))) z) ^ 2)
        ≤ (2 / ell) *
            (3 * C_H * ((∫ z in Q, (f z) ^ 2) + (∫ z in Q₁, (dTime (mollify n ε (Q.indicator u)) z) ^ 2)) +
              (3 * C_H * (n : ℝ) ^ 2 * C_F + C_G) * ∑ j : Fin n, ∫ z in Q₃, (g j z) ^ 2) := hh
      _ ≤ C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
          dsimp only [C_hess]; linarith
  -- Extract weak limits v and h i j on Q'
  have hQ'_sub_K : Q' ⊆ Icc a b ×ˢ closure inner := Set.prod_mono Ioo_subset_Icc_self subset_closure
  have hK₀_comp : IsCompact (Icc a b ×ˢ closure inner) := isCompact_Icc.prod hcl_comp
  obtain ⟨v, hv_lp, hv_bd, hv_wd⟩ := exists_weak_time_deriv_from_mollify hε₀
    (mul_nonneg hCt_nn (add_nonneg hnn_u hnn_f)) hQ_open hQ'_open hQ'Q hK₀_comp hQ'_sub_K hu_lp hu_int
    (fun ε hε hε_lt => by
      have hdt_int : IntegrableOn (fun z : SpaceTime n => (dTime (mollify n ε (Q.indicator u)) z) ^ 2) Q₁ volume :=
        (((dTime_mollify_continuous hε hu_int).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod hK₁)).mono_set (Set.prod_mono hI_sub.2.1 hU₁K₁)
      have hmono := setIntegral_mono_set hdt_int (ae_of_all _ fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall hQ'Q₁)
      exact hmono.trans (hE2 ε hε hε_lt))
  have hh_ex : ∀ p : Fin n × Fin n, ∃ h_ij : SpaceTime n → ℝ,
      MemLp h_ij 2 (volume.restrict Q') ∧
      (∫ z in Q', (h_ij z) ^ 2) ≤ C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) ∧
      OMA.S_mo_436545.WeakDerivative Q' (OMA.S_mo_436545.spatialDirection p.1) (g p.2) h_ij := by
    intro ⟨i, j⟩
    exact exists_weak_space_deriv_from_mollify i hε₀
      (mul_nonneg hCh_nn (add_nonneg hnn_u hnn_f)) hQ_open hQ'_open hQ'Q hK₀_comp hQ'_sub_K
      (hg_lp j) (hg_int j)
      (fun ε hε hε_lt => by
        have hsingle : (∫ z in Q', (dSpace i (mollify n ε (Q.indicator (g j))) z) ^ 2) ≤
            ∑ k : Fin n, ∑ i' : Fin n, ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g k))) z) ^ 2 := by
          have hinner_le : (∫ z in Q', (dSpace i (mollify n ε (Q.indicator (g j))) z) ^ 2) ≤
              ∑ i' : Fin n, ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g j))) z) ^ 2 :=
            Finset.single_le_sum (f := fun i' : Fin n => ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g j))) z) ^ 2)
              (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
          have houter_le : (∑ i' : Fin n, ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g j))) z) ^ 2) ≤
              ∑ k : Fin n, ∑ i' : Fin n, ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g k))) z) ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin n => ∑ i' : Fin n, ∫ z in Q', (dSpace i' (mollify n ε (Q.indicator (g k))) z) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
              (Finset.mem_univ j)
          exact hinner_le.trans houter_le
        exact hsingle.trans (hE3 ε hε hε_lt))
  choose h_pair hh_lp hh_bd hh_wd using hh_ex
  let h : Fin n → Fin n → SpaceTime n → ℝ := fun i j => h_pair (i, j)
  refine ⟨v, h, hv_lp, hv_wd, fun i j => ⟨hh_lp (i, j), hh_wd (i, j)⟩, ?_⟩
  -- Assemble the final energy inequality
  change (∫ z in Q', (u z) ^ 2) + (∑ i : Fin n, ∫ z in Q', (g i z) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, ∫ z in Q', (h i j z) ^ 2) + (∫ z in Q', (v z) ^ 2) ≤
      C * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2))
  have hu_le : (∫ z in Q', (u z) ^ 2) ≤ ∫ z in Q, (u z) ^ 2 := by
    have hu_sq : IntegrableOn (fun z : SpaceTime n => (u z) ^ 2) Q volume :=
      (memLp_two_iff_integrable_sq hu_Q.aestronglyMeasurable).mp hu_Q
    exact setIntegral_mono_set hu_sq (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall hQ'Q)
  have hg_le : (∑ i : Fin n, ∫ z in Q', (g i z) ^ 2) ≤
      C_cacc * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
    have hmono : (∑ i : Fin n, ∫ z in Q', (g i z) ^ 2) ≤ ∑ i : Fin n, ∫ z in Q₃, (g i z) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hgi_sq_Q : IntegrableOn (fun z : SpaceTime n => (g i z) ^ 2) Q volume :=
        (memLp_two_iff_integrable_sq (hg_Q i).1.aestronglyMeasurable).mp (hg_Q i).1
      have hgi_sq : IntegrableOn (fun z : SpaceTime n => (g i z) ^ 2) Q₃ volume :=
        hgi_sq_Q.mono_set (hQ₃Q₄.trans (hQ₄Q₅.trans hQ₅Q))
      exact setIntegral_mono_set hgi_sq (ae_of_all _ fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall (hQ'Q₁.trans (hQ₁Q₂.trans hQ₂Q₃)))
    exact hmono.trans hE1
  have hh_sum_le : (∑ i : Fin n, ∑ j : Fin n, ∫ z in Q', (h i j z) ^ 2) ≤
      (n : ℝ) ^ 2 * C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∫ z in Q', (h i j z) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hh_bd (i, j)
      _ = (n : ℝ) ^ 2 * C_hess * ((∫ z in Q, (u z) ^ 2) + (∫ z in Q, (f z) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  dsimp only [C]
  linarith

end OMA.P_mo_436545

theorem OMA.solution : type_of% @OMA.S_mo_436545.main := OMA.P_mo_436545.main_proof
