import OMAStatements.S_mo_215692

open OMA.S_mo_215692 OMA.S_mo_215692.RellichProblem
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace OMA.P_mo_215692

abbrev E := Space 5

lemma ds (i : Fin 5) (f : E → ℝ) (a c : ℝ) :
    partialD i (fun x => a * f (c • x)) =
      fun x => (a * c) * partialD i f (c • x) := by
  funext x
  unfold partialD
  have h : (fun y : E => a * f (c • y)) = a • (fun y : E => f (c • y)) := rfl
  rw [h, fderiv_const_smul_field]
  simp only [Pi.smul_apply, fderiv_comp_smul]
  simp [smul_eq_mul, mul_assoc]

lemma ls (f : E → ℝ) (a c : ℝ) :
    lap (fun x => a * f (c • x)) =
      fun x => (a * c ^ 2) * lap f (c • x) := by
  funext x
  unfold lap
  simp_rw [ds, Finset.mul_sum]
  congr 1
  ext i
  ring

lemma ld {f : E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (lap f) := by
  have d (g : E → ℝ) (hg : ContDiff ℝ ∞ g) (i : Fin 5) :
      ContDiff ℝ ∞ (partialD i g) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  unfold lap
  exact ContDiff.sum fun i _ => d _ (d _ h i) i

lemma lc {f : E → ℝ} (h : HasCompactSupport f) : HasCompactSupport (lap f) := by
  apply HasCompactSupport.intro h
  intro x hx
  unfold lap
  apply Finset.sum_eq_zero
  intro i _
  apply image_eq_zero_of_notMem_tsupport
  intro hi
  exact hx (tsupport_fderiv_apply_subset ℝ _ (tsupport_fderiv_apply_subset ℝ _ hi))

end OMA.P_mo_215692

open OMA.P_mo_215692

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215692.main) := by
  intro h
  obtain ⟨u, hu, hn, he⟩ := h 5 (by decide) univ isOpen_univ Set.univ_nonempty
  have hu : ∀ᵐ x ∂volume, 0 < u x := by simpa using hu
  have hl : MemLp u 2 volume := by simpa using hn.1
  have hs : ∀ᵐ x ∂volume, 0 < source u x := by
    filter_upwards [hu] with x hx
    unfold source
    positivity
  have eqn (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      Integrable (fun x => source u x * f x) ∧
      (∫ x, u x * lap (lap f) x) = ∫ x, source u x * f x := by
    simpa using he f hf hc (by simp)
  let f : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ContDiffBump (0 : E) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let K := ∫ x, source u x * g x
  have hg := (eqn g g.contDiff g.hasCompactSupport).1
  have hgn : ∀ᵐ x ∂volume, 0 ≤ source u x * g x := by
    filter_upwards [hs] with x hx using mul_nonneg hx.le g.nonneg
  have hk : 0 < K := by
    by_contra! hk
    have hz := (integral_eq_zero_iff_of_nonneg_ae hgn hg).mp
      (le_antisymm hk (integral_nonneg_of_ae hgn))
    have hh : ∀ᵐ x ∂(volume : Measure E), x ∉ Metric.ball (0 : E) g.rOut := by
      filter_upwards [hs, hz] with x hx hz hxg
      exact (mul_pos hx (g.pos_of_mem_ball hxg)).ne' hz
    have hm := (ae_iff.mp hh)
    simp only [not_not] at hm
    exact (Metric.measure_ball_pos volume 0 g.rOut_pos).ne' hm
  let v := lap (lap (f : E → ℝ))
  have hv (c : ℝ) (hc : 0 < c) : MemLp (fun x => c^4 * v (c • x)) 2 volume :=
    ((ld (ld f.contDiff)).continuous.comp (continuous_const_smul c)).const_mul _
      |>.memLp_of_hasCompactSupport (((lc (lc f.hasCompactSupport)).comp_smul hc.ne').mul_left)
  let A := ∫ x, u x ^ 2
  let B := ∫ x, v x ^ 2
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  let c := min 1 (K / (A + B + 1))
  have hc : 0 < c := lt_min zero_lt_one (div_pos hk (by positivity))
  have hc1 : c ≤ 1 := min_le_left _ _
  have hck : c * (A + B + 1) ≤ K :=
    (le_div_iff₀ (by positivity : 0 < A + B + 1)).mp (min_le_right _ _)
  let F : E → ℝ := fun x => f (c • x)
  have hF := eqn F (f.contDiff.comp (contDiff_const_smul c))
    (f.hasCompactSupport.comp_smul hc.ne')
  have lower : K ≤ ∫ x, u x * lap (lap F) x := by
    rw [hF.2]
    apply integral_mono_ae hg hF.1
    filter_upwards [hs] with x hx
    apply mul_le_mul_of_nonneg_left _ hx.le
    change g x ≤ f (c • x)
    by_cases hxg : x ∈ Metric.ball (0 : E) 1
    · rw [f.one_of_mem_closedBall]
      · exact g.le_one
      · have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_ball, dist_zero_right] using
          (show dist x 0 < 1 from hxg).le
        change dist (c • x) 0 ≤ 1
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
        exact (mul_le_mul_of_nonneg_left hx1 hc.le).trans (by simpa using hc1)
    · rw [g.zero_of_le_dist (le_of_not_gt hxg)]
      exact f.nonneg
  have scale : lap (lap F) = fun x => c^4 * v (c • x) := by
    have hf : F = fun x => 1 * f (c • x) := by simp [F]
    rw [hf, ls, ls]
    simp only [v, one_mul]
    congr 1
    ring
  have sqscale : (∫ x : E, (c^4 * v (c • x)) ^ 2) = c^3 * B := by
    simp_rw [mul_pow]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => v x ^ 2) c
      (hR := hc.le), finrank_euclideanSpace_fin, smul_eq_mul]
    dsimp [B]
    field_simp
    <;> ring
  have hi : Integrable (fun x => u x * (c^4 * v (c • x))) := hl.integrable_mul (hv c hc)
  have upper : 2*c * (∫ x, u x * (c^4 * v (c • x))) ≤ c^2 * A + c^3 * B := by
    rw [← sqscale, ← integral_const_mul, ← integral_const_mul]
    change (∫ x, (2*c) * (u x * (c^4 * v (c • x)))) ≤
      (∫ x, c^2 * u x^2) + ∫ x, (c^4 * v (c • x))^2
    rw [← integral_add (hl.integrable_sq.const_mul _) (hv c hc).integrable_sq]
    apply integral_mono (hi.const_mul _) ((hl.integrable_sq.const_mul _).add (hv c hc).integrable_sq)
    intro x
    dsimp
    nlinarith [sq_nonneg (c * u x - c^4 * v (c • x))]
  rw [scale] at lower
  have h1 := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*c by positivity)
  have h2 := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ c^2 * B by positivity)
  have h3 := mul_le_mul_of_nonneg_left hck hc.le
  nlinarith [mul_pos hc hk, sq_pos_of_pos hc]
