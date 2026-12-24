import OMAReductions.R_Mandelbrot_MLC_R1

-- Credit: @tylerdegroff
-- The rational-ray inputs are motivated by Schleicher, arXiv:math/9711213
-- and arXiv:math/9902155. No boundary extension at irrational angles is assumed.
namespace OMA.R_Mandelbrot_MLC_R1_H1_R2

open Mandelbrot Set Metric Topology Filter

/-- Normalized exterior uniformization. -/
def H1 : Prop := ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1)

/-- Local landing control at each rational angle. The radial threshold
may depend on the nearby angle, and the point is chosen separately at each angle. -/
def H2 : Prop := ∀ F : ℂ → ℂ, (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1)) →
    ∀ q : Icc (0:ℚ) 1, ∃ z ∈ frontier mandelbrotSet, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ r : Icc (0:ℚ) 1 in 𝓝 q, ∀ᶠ k : ℕ in atTop, dist (F ((1 + 1 / ((k:ℂ) + 1)) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((r:ℚ):ℂ)))) z < ε

/-- Every boundary neighborhood is visited arbitrarily late along some
fixed rational ray. This follows from density and accessibility of
Misiurewicz parameters, without a continuous choice of landing points. -/
def H3 : Prop := ∀ F : ℂ → ℂ, (DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖} ∧
    BijOn F {z : ℂ | 1 < ‖z‖} mandelbrotSetᶜ ∧
    Tendsto (fun z : ℂ => F z / z) (Bornology.cobounded ℂ) (𝓝 1)) →
    ∀ x ∈ frontier mandelbrotSet, ∀ ε : ℝ, 0 < ε →
      ∃ r : Icc (0:ℚ) 1, ∃ᶠ k : ℕ in atTop, dist (F ((1 + 1 / ((k:ℂ) + 1)) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((r:ℚ):ℂ)))) x < ε

theorem main : H1 → H2 → H3 → OMA.R_Mandelbrot_MLC_R1.H1 := by
  rintro ⟨F, hF⟩ hloc hdense
  choose p hp hnear using hloc F hF
  let ray := fun (r : Icc (0:ℚ) 1) (k : ℕ) => F ((1 + 1 / ((k:ℂ) + 1)) * Complex.exp (2 * (Real.pi:ℂ) * Complex.I * ((r:ℚ):ℂ)))
  have land (r : Icc (0:ℚ) 1) : Tendsto (ray r) atTop (𝓝 (p r)) := by
    exact Metric.tendsto_nhds.mpr fun ε hε => (hnear r ε hε).self_of_nhds
  refine ⟨F, p, hF.1, hF.2.1, hF.2.2, land, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro q
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hnear q (ε / 2) (half_pos hε)] with r hr
    obtain ⟨k, hk, hk'⟩ := ((Metric.tendsto_nhds.mp (land r) _ (half_pos hε)).and hr).exists
    rw [dist_comm] at hk
    exact lt_of_le_of_lt (dist_triangle (p r) (ray r k) (p q))
      (by simpa only [add_halves] using add_lt_add hk hk')
  · refine Set.Subset.antisymm (closure_minimal (Set.range_subset_iff.mpr hp) isClosed_frontier) ?_
    intro x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr⟩ := hdense F hF x hx _ (half_pos hε)
    obtain ⟨k, hk, hk'⟩ := (hr.and_eventually
      (Metric.tendsto_nhds.mp (land r) _ (half_pos hε))).exists
    refine ⟨p r, ⟨r, rfl⟩, ?_⟩
    rw [dist_comm] at hk
    exact lt_of_le_of_lt (dist_triangle x (ray r k) (p r))
      (by simpa only [add_halves] using add_lt_add hk hk')

end OMA.R_Mandelbrot_MLC_R1_H1_R2
