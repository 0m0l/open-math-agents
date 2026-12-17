import OMAStatements.S_mo_312122
import Mathlib

/-!
# Proof of mo-312122: Elliptic spectral gap lower bound

For any smooth compactly supported test function `u` with `tsupport u ⊆ Ball d`, the gradient
squared norm `‖fderiv ℝ u x‖ ^ 2` is continuous and compactly supported on `tsupport u`, hence
integrable on `Ball d`. The pointwise bound `m ≤ a x ≤ M` a.e. on `Ball d` gives integrability
of `a x * ‖fderiv ℝ u x‖ ^ 2` and `m * energy 1 u ≤ energy a u`, whence `m / C ≤ bottom a` via
`le_csInf`.
-/

namespace OMA.P_mo_312122

open OMA.S_mo_312122 MeasureTheory Set

theorem main_proof : type_of% @OMA.S_mo_312122.main := by
  intro d _ a m M C hm hC ha_meas ha_bd hpoin ⟨u₀, hu₀⟩
  refine ⟨div_pos hm hC, ?_⟩
  refine le_csInf ⟨energy a u₀, u₀, hu₀, rfl⟩ ?_
  rintro r ⟨u, hu, rfl⟩
  rcases hu with ⟨hu_cd, hu_supp, _, _⟩
  have hf_cont : Continuous (fun x : Space d => ‖fderiv ℝ u x‖ ^ 2) :=
    ((hu_cd.continuous_fderiv (by simp)).norm).pow 2
  have hf_csupp : HasCompactSupport (fun x : Space d => ‖fderiv ℝ u x‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hu_supp ?_
    intro x hx
    by_contra hnot
    have hopen : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
    have hev : u =ᶠ[nhds x] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ u x = 0 := by
      simp [hev.fderiv_eq]
    simp [hfd] at hx
  have hf_int : IntegrableOn (fun x : Space d => (1 : ℝ) * ‖fderiv ℝ u x‖ ^ 2) (Ball d) := by
    simpa only [one_mul] using (hf_cont.integrable_of_hasCompactSupport hf_csupp).integrableOn
  have ha_int : IntegrableOn (fun x : Space d => a x * ‖fderiv ℝ u x‖ ^ 2) (Ball d) := by
    have hmeas : AEStronglyMeasurable (fun x : Space d => a x * ‖fderiv ℝ u x‖ ^ 2)
        (volume.restrict (Ball d)) :=
      (ha_meas.aestronglyMeasurable).mul hf_cont.aestronglyMeasurable
    have hdom : Integrable (fun x : Space d => max |m| |M| * ((1 : ℝ) * ‖fderiv ℝ u x‖ ^ 2))
        (volume.restrict (Ball d)) := hf_int.const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards [ha_bd] with x hx
    have hax : |a x| ≤ max |m| |M| := by
      rcases hx with ⟨hlo, hhi⟩
      rw [abs_le]
      constructor
      · have : -max |m| |M| ≤ -|m| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le m]
      · exact hhi.trans ((le_abs_self M).trans (le_max_right _ _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖fderiv ℝ u x‖), one_mul]
    exact mul_le_mul_of_nonneg_right hax (sq_nonneg _)
  have hle_energy : m * energy (fun _ : Space d => 1) u ≤ energy a u := by
    dsimp [energy]
    rw [← integral_const_mul]
    refine integral_mono_ae (hf_int.const_mul m) ha_int ?_
    filter_upwards [ha_bd] with x hx
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)
  have hpoin_u : 1 ≤ C * energy (fun _ : Space d => 1) u := hpoin u ⟨hu_cd, hu_supp, ‹_›, ‹_›⟩
  have h1C : 1 / C ≤ energy (fun _ : Space d => 1) u := (div_le_iff₀' hC).mpr hpoin_u
  calc m / C = m * (1 / C) := by ring
    _ ≤ m * energy (fun _ : Space d => 1) u := mul_le_mul_of_nonneg_left h1C hm.le
    _ ≤ energy a u := hle_energy

end OMA.P_mo_312122

theorem OMA.solution : type_of% @OMA.S_mo_312122.main := OMA.P_mo_312122.main_proof
