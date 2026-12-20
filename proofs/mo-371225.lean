import OMAStatements.S_mo_371225
import Mathlib

-- Problem: mo-371225
-- Upstream: https://mathoverflow.net/questions/371225
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_371225

open MeasureTheory
open scoped ENNReal ContDiff

theorem aux_sphere {n : ℕ} (a x : E n) (hx : dist x a = 1) :
    ContDiff ℝ ∞ (fun y : E n => ‖y - a‖ ^ 2 - 1) ∧ ‖x - a‖ ^ 2 - 1 = 0 ∧
    fderiv ℝ (fun y : E n => ‖y - a‖ ^ 2 - 1) x ≠ 0 ∧
    ∀ y, y ∈ Metric.ball a 1 ↔ ‖y - a‖ ^ 2 - 1 < 0 := by
  have hx' : ‖x - a‖ = 1 := by rw [← dist_eq_norm]; exact hx
  refine ⟨((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, by rw [hx']; norm_num,
    ?_, ?_⟩
  · have h1 : HasFDerivAt (fun y : E n => ‖y - a‖ ^ 2 - 1) _ x :=
      (((hasFDerivAt_id x).sub_const a).norm_sq).sub_const 1
    rw [h1.fderiv]
    intro h0
    have h2 := congrArg (fun L => L (x - a)) h0
    simp at h2
    rw [← inner_sub_left, real_inner_self_eq_norm_sq, hx'] at h2
    norm_num at h2
  · intro y
    rw [Metric.mem_ball, dist_eq_norm]
    constructor
    · intro h
      nlinarith [norm_nonneg (y - a)]
    · intro h
      nlinarith [norm_nonneg (y - a)]

theorem aux_smooth {n : ℕ} (a : E n) (ha : ‖a‖ = 4) :
    SmoothBoundary (Metric.ball (0 : E n) 1 ∪ Metric.ball a 1) := by
  have hd : dist (0 : E n) a = 4 := by rw [dist_comm, dist_zero_right, ha]
  intro x hx
  have hs : dist x 0 = 1 ∨ dist x a = 1 := by
    rcases frontier_union_subset _ _ hx with h | h
    · left; exact Metric.frontier_ball_subset_sphere h.1
    · right; exact Metric.frontier_ball_subset_sphere h.2
  rcases hs with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := aux_sphere 0 x h
    refine ⟨Metric.ball 0 2, _, Metric.isOpen_ball, ?_, h1.contDiffOn, h2, h3, ?_⟩
    · rw [Metric.mem_ball, h]; norm_num
    · intro y hy
      rw [← h4 y]
      constructor
      · rintro (h5 | h5)
        · exact h5
        · rw [Metric.mem_ball] at hy h5
          have := dist_triangle_left (0 : E n) a y
          linarith
      · exact Or.inl
  · obtain ⟨h1, h2, h3, h4⟩ := aux_sphere a x h
    refine ⟨Metric.ball a 2, _, Metric.isOpen_ball, ?_, h1.contDiffOn, h2, h3, ?_⟩
    · rw [Metric.mem_ball, h]; norm_num
    · intro y hy
      rw [← h4 y]
      constructor
      · rintro (h5 | h5)
        · rw [Metric.mem_ball] at hy h5
          have := dist_triangle_left (0 : E n) a y
          linarith
        · exact h5
      · exact Or.inr

theorem aux_zero {α : Type*} [MeasurableSpace α] {F : Type*} [SeminormedAddCommGroup F]
    (p : ℝ≥0∞) (μ : Measure α) : eLpNorm (fun _ : α => (0 : F)) p μ = 0 := by
  have h1 : eLpNorm (fun _ : α => (0 : F)) p μ = eLpNorm (fun _ : α => (0 : ℝ)) p μ :=
    eLpNorm_congr_enorm_ae (Filter.Eventually.of_forall fun _ => by
      rw [← ofReal_norm, ← ofReal_norm, norm_zero, norm_zero])
  rw [h1]
  exact eLpNorm_zero'

theorem aux_mem {α : Type*} [MeasurableSpace α] {F : Type*} [SeminormedAddCommGroup F]
    (p : ℝ≥0∞) (μ : Measure α) : MemLp (fun _ : α => (0 : F)) p μ :=
  ⟨aestronglyMeasurable_const, (aux_zero p μ).trans_lt ENNReal.zero_lt_top⟩

theorem aux_lt {α : Type*} [MeasurableSpace α] {F : Type*} [SeminormedAddCommGroup F] (p : ℝ≥0∞)
    (μ : Measure α) (f : α → F) (hf : f = fun _ => 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    eLpNorm f p μ < ε := by
  rw [hf, aux_zero]; exact hε

theorem aux_D {n : ℕ} (p : ℝ≥0∞) (μ : Measure (E n)) :
    MemLp (fun _ : E n => (0 : E n →L[ℝ] Coeff n)) p μ := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  exact aux_lt (F := E n →L[ℝ] Coeff n) p μ _ rfl ENNReal.zero_lt_top

theorem aux_H {n : ℕ} (p : ℝ≥0∞) (μ : Measure (E n)) :
    MemLp (fun _ : E n => (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E n) (Coeff n))) p μ := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  exact aux_lt (F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E n) (Coeff n)) p μ _ rfl
    ENNReal.zero_lt_top

theorem aux_fD {n : ℕ} (T : Coeff n) :
    fderiv ℝ (fun _ : E n => T) - (fun _ => 0) = fun _ => 0 := by
  funext x
  simp
  exact sub_self (0 : E n →L[ℝ] Coeff n)

theorem aux_fH {n : ℕ} (T : Coeff n) :
    iteratedFDeriv ℝ 2 (fun _ : E n => T) - (fun _ => 0) = fun _ => 0 := by
  rw [iteratedFDeriv_const_of_ne (by norm_num)]
  funext x
  simp

theorem aux_sob {n : ℕ} (Ω : Set (E n)) [IsFiniteMeasure (dx Ω)] (p : ℝ≥0∞) (T : Coeff n) :
    SobolevTwo Ω p (fun _ => T) := by
  exact ⟨fun _ => 0, fun _ => 0, memLp_const _, aux_D p _, aux_H p _, fun ε hε =>
    ⟨fun _ => T, contDiff_const, aux_lt p _ _ (sub_self _) hε,
      aux_lt p _ _ (aux_fD T) hε, aux_lt p _ _ (aux_fH T) hε⟩⟩


end OMA.S_mo_371225

open OMA.S_mo_371225 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371225.main) := by
  intro H
  obtain ⟨a, ha⟩ : ∃ a : E 3, ‖a‖ = 4 :=
    ⟨EuclideanSpace.single 0 4, by simp⟩
  have hd : dist (0 : E 3) a = 4 := by rw [dist_comm, dist_zero_right, ha]
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = Metric.ball (0 : E 3) 1 ∪ Metric.ball a 1 := ⟨_, rfl⟩
  have hopen : IsOpen Ω := by rw [hΩ]; exact Metric.isOpen_ball.union Metric.isOpen_ball
  have hbdd : Bornology.IsBounded Ω := by
    rw [hΩ]; exact Metric.isBounded_ball.union Metric.isBounded_ball
  have hfin : IsFiniteMeasure (dx Ω) := by
    unfold dx
    exact ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hen : ∀ u v : State 3, energy Ω (fun _ => ContinuousLinearMap.id ℝ (E 3)) (fun _ => 1)
      (fun _ => 0) u v = ∫ x, (inner ℝ (u.grad x) (v.grad x) + u.val x * v.val x) ∂dx Ω := by
    intro u v
    simp [energy]
  obtain ⟨G, hG, c, hc, hGc⟩ := H 3 Ω 2 3 (fun _ => ContinuousLinearMap.id ℝ (E 3)) (fun _ => 1)
    (fun _ => 0) le_rfl hopen hbdd (by rw [hΩ]; exact aux_smooth a ha) (by norm_num) (by norm_num)
    (aux_sob Ω _ _) (memLp_const _) MemLp.zero' (fun x _ v w => rfl)
    ⟨1, 1, one_pos, fun x _ v => by simp⟩
    ⟨1, one_pos, fun u _ => by
      rw [hen, one_mul]
      apply le_of_eq
      congr 1
      ext x
      rw [real_inner_self_eq_norm_sq]; ring⟩
  let φ : ContDiffBump (0 : E 3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ1 : ∀ x ∈ Metric.ball (0 : E 3) 1, φ x = 1 := fun x hx =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
  have hφ0 : ∀ x ∈ Metric.ball a 1, φ x = 0 := fun x hx => by
    apply φ.zero_of_le_dist
    change (2 : ℝ) ≤ dist x 0
    rw [Metric.mem_ball] at hx
    have := dist_triangle_left (0 : E 3) a x
    linarith
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (φ : E 3 → ℝ) := φ.contDiff
  have hmem : ∀ r, MemLp (φ : E 3 → ℝ) r (dx Ω) := fun r =>
    MemLp.of_bound hsm.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg φ.nonneg]; exact φ.le_one)
  have hgr : ∀ x ∈ Ω, gradient (φ : E 3 → ℝ) x = 0 := by
    intro x hx
    rw [hΩ] at hx
    have key : ∀ (b : E 3) (k : ℝ), x ∈ Metric.ball b 1 → (∀ y ∈ Metric.ball b 1, φ y = k) →
        gradient (φ : E 3 → ℝ) x = 0 := by
      intro b k hb hk
      have he : (φ : E 3 → ℝ) =ᶠ[nhds x] fun _ => k :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) hk
      unfold gradient
      rw [he.fderiv_eq]
      simp
    rcases hx with h | h
    · exact key _ _ h hφ1
    · exact key _ _ h hφ0
  have hgrae : gradient (φ : E 3 → ℝ) =ᵐ[dx Ω] 0 :=
    (ae_restrict_iff' hopen.measurableSet).2 (Filter.Eventually.of_forall hgr)
  have hH1 : HOne Ω ⟨φ, gradient (φ : E 3 → ℝ), φ⟩ := by
    refine ⟨hmem 2, (memLp_congr_ae hgrae).2 MemLp.zero, fun ε hε =>
      ⟨φ, hsm, ?_, ?_, ?_⟩⟩ <;>
    · simp only [sub_self, eLpNorm_zero]; exact hε
  have hw : WeakSolution Ω (fun _ => ContinuousLinearMap.id ℝ (E 3)) (fun _ => 1)
      (fun _ => 0) φ ⟨φ, gradient (φ : E 3 → ℝ), φ⟩ := by
    refine ⟨hH1, fun v hv => ⟨(hmem 2).integrable_mul hv.1, ?_⟩⟩
    rw [hen]
    apply integral_congr_ae
    filter_upwards [hgrae] with x hx
    simp [hx]
  have hr := hG 2 φ _ one_lt_two (hmem _) hw
  have hr' := (ae_restrict_iff' hopen.measurableSet).1 hr
  have hpos : volume (Metric.ball a 1) ≠ 0 := (Metric.measure_ball_pos volume a one_pos).ne'
  obtain ⟨x, hxa, hx⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually hr').exists
  have hxΩ : x ∈ Ω := by rw [hΩ]; exact Or.inr hxa
  obtain ⟨hi, he⟩ := hx hxΩ
  have he' : (0 : ℝ) = ∫ y, G x y * φ y ∂dx Ω := by rw [← he]; exact (hφ0 x hxa).symm
  have hle : ∫ y, c * φ y ∂dx Ω ≤ ∫ y, G x y * φ y ∂dx Ω := by
    apply integral_mono_ae (((hmem 1).integrable le_rfl).const_mul c) hi
    refine (ae_restrict_iff' hopen.measurableSet).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy' := hy
    rw [hΩ] at hy'
    rcases hy' with h | h
    · refine mul_le_mul_of_nonneg_right (hGc x (subset_closure hxΩ) y (subset_closure hy) ?_)
        φ.nonneg
      rintro rfl
      have h1 := hφ1 x h
      rw [hφ0 x hxa] at h1
      exact zero_ne_one h1
    · change c * φ y ≤ G x y * φ y
      rw [hφ0 y h]; simp
  have hp : 0 < ∫ y, φ y ∂dx Ω := by
    rw [integral_pos_iff_support_of_nonneg (fun y => φ.nonneg) ((hmem 1).integrable le_rfl)]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E 3) one_pos) ?_
    unfold dx
    rw [Measure.restrict_apply' hopen.measurableSet]
    apply measure_mono
    intro y hy
    refine ⟨?_, by rw [hΩ]; exact Or.inl hy⟩
    rw [Function.mem_support, hφ1 y hy]
    exact one_ne_zero
  rw [integral_const_mul, ← he'] at hle
  have := mul_pos hc hp
  linarith
