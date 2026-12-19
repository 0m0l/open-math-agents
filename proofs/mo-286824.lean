import OMAStatements.S_mo_286824
import Mathlib

namespace P11j0S286824
open OMA.S_mo_286824
open MeasureTheory

open MeasureTheory
theorem set_eq (μ : ℝ) : {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ} =
    Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, x, ⟨hx0, hx1⟩, hxy⟩
    refine ⟨⟨h0, by linarith⟩, h1, by linarith⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    exact ⟨⟨h0, h2⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩

theorem mainP :
    (∀ x y : ℝ, deriv (fun x => x + y) x = 1) ∧
    ¬ DifferentiableAt ℝ sliceDensity 1 := by
  refine ⟨fun x y => by simp, ?_⟩
  intro hd
  have heq : (fun t : ℝ => 1 - sliceDensity (t + 1)) =ᶠ[nhds 0] (fun t => |t|) := by
    have : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [this] with t ht
    rw [sliceDensity, set_eq, Real.volume_real_Icc]
    rcases le_total 0 t with h | h
    · rw [min_eq_left (by linarith), show t + 1 - 1 = t by ring, max_eq_right h,
        max_eq_left (by linarith [ht.2]), abs_of_nonneg h]; ring
    · rw [min_eq_right (by linarith), show t + 1 - 1 = t by ring, max_eq_left h,
        max_eq_left (by linarith [ht.1]), abs_of_nonpos h]; ring
  have hd' : DifferentiableAt ℝ (fun t : ℝ => 1 - sliceDensity (t + 1)) 0 := by
    have h1 : DifferentiableAt ℝ sliceDensity ((0:ℝ) + 1) := by simpa using hd
    have h2 : DifferentiableAt ℝ (fun t : ℝ => t + 1) 0 := by fun_prop
    have h3 : DifferentiableAt ℝ (sliceDensity ∘ fun t : ℝ => t + 1) 0 :=
      DifferentiableAt.comp (g := sliceDensity) (0:ℝ) h1 h2
    exact (differentiableAt_const (1:ℝ)).sub h3
  exact not_differentiableAt_abs_zero (heq.differentiableAt_iff.mp hd')

end P11j0S286824

theorem OMA.solution : type_of% @OMA.S_mo_286824.main := P11j0S286824.mainP
