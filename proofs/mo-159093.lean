import OMAStatements.S_mo_159093
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Order.LiminfLimsup

-- Problem: pointwise limits of K-Lipschitz functions (MathOverflow 159093)
-- Upstream: formal-conjectures statements/mo-159093.lean (declaration OMA.S_mo_159093.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- dist (f_n x) (f_n y) ≤ K |x - y| passes to the limit, and f_n 0 = 0 → f 0.

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs hlim
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have ht := (hlim x hx).dist (hlim y hy)
    exact le_of_tendsto' ht fun n => (hfs n).1.dist_le_mul x hx y hy
  · have ht := hlim 0 h0
    simp only [fun n => (hfs n).2] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
