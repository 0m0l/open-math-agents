import OMAStatements.S_mo_515081
import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

open OMA.S_mo_515081 in
theorem OMA.solution : type_of% @OMA.S_mo_515081.main := by
  intro ν f u p hν hinc
  exfalso
  obtain ⟨-, -, -, hu, -, -, -, -, K, hK, hvan, hblow⟩ := hinc
  obtain ⟨t, ht, x, hxK, hpos⟩ := hblow 0 1 one_pos
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
  have hslice : AnalyticOnNhd ℝ (fun y : Space => u (t, y)) Set.univ := by
    intro y _
    have hnhds : slab 1 ∈ 𝓝 ((t, y) : Spacetime) := by
      have h0 : (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set Space)) ∈ 𝓝 ((t, y) : Spacetime) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht', trivial⟩
      exact Filter.mem_of_superset h0 (Set.prod_mono Set.Ioo_subset_Ico_self le_rfl)
    have h1 : ContDiffAt ℝ ⊤ u (t, y) := hu.contDiffAt hnhds
    have h2 : AnalyticAt ℝ u (t, y) := h1.analyticAt
    have h3 : AnalyticAt ℝ (fun y : Space => ((t, y) : Spacetime)) y :=
      analyticAt_const.prod analyticAt_id
    exact h2.comp h3
  have hKne : ∃ y : Space, y ∉ K := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Space)
    refine ⟨fun _ => |r| + 1, fun hy => ?_⟩
    have h4 := hr hy
    rw [mem_closedBall_zero_iff, pi_norm_const, Real.norm_eq_abs] at h4
    have h5 : (0 : ℝ) ≤ |r| + 1 := by positivity
    rw [abs_of_nonneg h5] at h4
    have h6 := le_abs_self r
    linarith
  obtain ⟨y0, hy0⟩ := hKne
  have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hev : (fun y : Space => u (t, y)) =ᶠ[𝓝 y0] 0 := by
    filter_upwards [hopen.mem_nhds hy0] with y hy
    exact (hvan t ⟨ht'.1.le, ht'.2⟩ y hy).1
  have hzero := hslice.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ y0) hev
  have h7 : u (t, x) = 0 := hzero (Set.mem_univ x)
  rw [h7, norm_zero] at hpos
  exact lt_irrefl _ hpos
