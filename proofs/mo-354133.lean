import OMAStatements.S_mo_354133
import Mathlib
open OMA.S_mo_354133

theorem OMA.solution : type_of% @OMA.S_mo_354133.main := by
  intro d n hd hn X hX hcon f hf hfD hnc hr h hh hbound ε hε
  obtain ⟨i,j,r,hr,hm,hi⟩ := hr
  let t : ℝ := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t ≤ 1/2 := min_le_right _ _
  have hte : t ≤ ε/2 := min_le_left _ _
  let c : ℂ := ((1-t : ℝ) : ℂ)
  have hc : ‖c‖ = 1-t := by rw [show c = ((1-t : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1-t by linarith)]
  let p := fun z : ℂ × ℂ => c * h (r z)
  have hp : DifferentiableOn ℂ p B := (hh.comp hr hm).const_mul c
  have hpD : Set.MapsTo p B D := by
    intro z hz
    change dist (c * h (r z)) 0 < 1
    rw [dist_zero_right, norm_mul, hc]
    have := hbound _ (hm hz)
    nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (sub_nonneg.mpr this)]
  refine ⟨_, Generated.combine (.base i) (.base j) p hp hpD, t, by linarith, ?_⟩
  intro x
  change ‖c * h (r (f i x, f j x)) - h x‖ ≤ t
  rw [hi x x.property, ← sub_one_mul]
  have he : c - 1 = -(t : ℂ) := by dsimp [c]; push_cast; ring
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  simpa using mul_le_mul_of_nonneg_left (hbound x x.property) ht.le
