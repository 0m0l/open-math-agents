import FormalConjectures.Wikipedia.Mandelbrot
import Mathlib

/-!
# Critical returns and parameter disks

Summable areas for fast returns imply eventual slow recurrence at almost
every parameter with bounded orbit. The second input is pointwise and
only concerns such slow orbits. At arbitrarily small scales it asks for
either a stable disk or one escaping center with derivative control.

For the escaping alternative we differentiate the critical iterates in
the parameter and apply the mean value bound on a convex disk. The density
theorem with moving centers then rules out both alternatives at almost
every boundary point. The aperture need not be uniform in the parameter.
-/

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2

open MeasureTheory Filter Metric Set Topology Mandelbrot

/-- The fast return events only involve the first n critical iterates. -/
def H1 : Prop :=
  (∑' n : ℕ, volume {c : ℂ |
    (∀ j ≤ n, ‖(fun z => z ^ 2 + c)^[j] 0‖ ≤ 2) ∧
    ‖(fun z => z ^ 2 + c)^[n] 0‖ ≤ 1 / ((n : ℝ) + 1) ^ 2}) ≠ ⊤

/-- Near each slowly recurrent bounded orbit, find disks on a subsequence
of scales. The exterior alternative controls a single parameter polynomial. -/
def H2 : Prop :=
  ∀ c : ℂ, (∀ j : ℕ, ‖(fun z => z ^ 2 + c)^[j] 0‖ ≤ 2) →
    (∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖) →
    ∃ K : ℕ, ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ w : ℂ, dist c w ≤ K * r ∧
      ((∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) ∨
        ∃ j : ℕ, 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖ ∧
          ∀ z ∈ closedBall w r,
            ‖deriv (fun t : ℂ => (fun v => v ^ 2 + t)^[j] 0) z‖ ≤ 1 / r)

lemma param_diff (j : ℕ) :
    Differentiable ℂ (fun c : ℂ => (fun z => z ^ 2 + c)^[j] 0) := by
  induction j with
  | zero => exact differentiable_const _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow 2).add differentiable_id

lemma boundary_bound {c : ℂ} (hc : c ∈ frontier mandelbrotSet) (j : ℕ) :
    ‖(fun z => z ^ 2 + c)^[j] 0‖ ≤ 2 := by
  have hs : mandelbrotSet ⊆ {t : ℂ | ‖(fun z => z ^ 2 + t)^[j] 0‖ ≤ 2} := by
    rw [mandelbrotSet_eq]
    exact fun _ h => h j
  exact closure_minimal hs (isClosed_le (param_diff j).continuous.norm continuous_const)
    (frontier_subset_closure hc)

lemma escape_disk {r : ℝ} (hr : 0 < r) {w : ℂ} {j : ℕ}
    (hw : 3 < ‖(fun z => z ^ 2 + w)^[j] 0‖)
    (hd : ∀ z ∈ closedBall w r,
      ‖deriv (fun t : ℂ => (fun v => v ^ 2 + t)^[j] 0) z‖ ≤ 1 / r) :
    frontier mandelbrotSet ∩ closedBall w r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨hy, hyr⟩
  have hn := (convex_closedBall w r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => param_diff j z) hd hyr (mem_closedBall_self hr.le)
  have hdif : ‖w - y‖ ≤ r := by rw [← dist_eq_norm, dist_comm]; exact hyr
  have hle := hn.trans (mul_le_mul_of_nonneg_left hdif (by positivity))
  rw [div_mul_cancel₀ _ hr.ne'] at hle
  exact hw.not_ge (by
    linarith [boundary_bound hy j, norm_sub_norm_le ((fun z => z ^ 2 + w)^[j] 0)
      ((fun z => z ^ 2 + y)^[j] 0)])

lemma stable_disk {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : ∀ y ∈ ball w (2 * r), ∀ j : ℕ, ‖(fun z => z ^ 2 + y)^[j] 0‖ ≤ 2) :
    frontier mandelbrotSet ∩ closedBall w r = ∅ := by
  have sub : ball w (2 * r) ⊆ mandelbrotSet := by
    rw [mandelbrotSet_eq]
    exact hw
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨hy, hyr⟩
  exact hy.2 (interior_maximal sub isOpen_ball (closedBall_subset_ball (by linarith) hyr))

theorem main : H1 → H2 → type_of% @Mandelbrot.volume_frontier_mandelbrotSet_eq_zero := by
  intro returns disks
  let S := frontier mandelbrotSet
  have density := ae_all_iff.mpr (fun K : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0, 0} volume S (K : ℝ))
  have absurdity : ∀ᵐ c ∂volume.restrict S, False := by
    filter_upwards [density, ae_restrict_mem isClosed_frontier.measurableSet,
      ae_restrict_of_ae (ae_eventually_notMem returns)] with c dens hc fast
    have orbit := boundary_bound hc
    have slow : ∀ᶠ n : ℕ in atTop,
        1 / ((n : ℝ) + 1) ^ 2 < ‖(fun z => z ^ 2 + c)^[n] 0‖ := by
      filter_upwards [fast] with n hn
      exact lt_of_not_ge fun h => hn ⟨fun j _ => orbit j, h⟩
    obtain ⟨K, hK⟩ := disks c orbit slow
    obtain ⟨r, lim, good⟩ := exists_seq_forall_of_frequently
      (hK.and_eventually eventually_mem_nhdsWithin)
    choose w hw using fun n => (good n).1
    have hlim := dens K w r lim (Eventually.of_forall fun n => (hw n).1)
    obtain ⟨n, hn⟩ := (hlim.eventually_ne one_ne_zero).exists
    have hr : 0 < r n := (good n).2
    have empty : S ∩ closedBall (w n) (r n) = ∅ := by
      rcases (hw n).2 with h | ⟨j, hj, hd⟩
      · exact stable_disk hr h
      · exact escape_disk hr hj hd
    exact hn (by rw [empty, measure_empty, ENNReal.zero_div])
  simpa [Measure.restrict_apply_univ, S] using ae_iff.mp absurdity

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R2
