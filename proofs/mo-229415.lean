import OMAStatements.S_mo_229415
import Mathlib

open OMA.S_mo_229415

theorem OMA.solution : type_of% @OMA.S_mo_229415.main := by
  classical
  intro c M hM
  have hcont : ∀ N : ℕ, Continuous (fun x : ℝ => ‖fourierPartialSum c N x‖) := by
    intro N
    unfold fourierPartialSum
    first
      | fun_prop
      | exact continuous_norm.comp (continuous_finset_sum _ (fun k _ => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
  have hmeas : ∀ N : ℕ, Measurable (fun x : ℝ => ‖fourierPartialSum c N x‖) :=
    fun N => (hcont N).measurable
  have hex : ∀ x : ℝ, ∃ n : ℕ, 1 ≤ n ∧ n ≤ M ∧ ∀ N : ℕ, 1 ≤ N → N ≤ M →
      ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c n x‖ := by
    intro x
    obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 M)
      (fun N => ‖fourierPartialSum c N x‖) ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hM⟩⟩
    rw [Finset.mem_Icc] at hn
    exact ⟨n, hn.1, hn.2, fun N h1 h2 => hmax N (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
  refine ⟨_, measurable_find hex (fun k => ?_), fun x => Nat.find_spec (hex x)⟩
  show MeasurableSet {x : ℝ | 1 ≤ k ∧ k ≤ M ∧ ∀ N : ℕ, 1 ≤ N → N ≤ M →
      ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c k x‖}
  have hset : {x : ℝ | 1 ≤ k ∧ k ≤ M ∧ ∀ N : ℕ, 1 ≤ N → N ≤ M →
      ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c k x‖} =
      {_x : ℝ | 1 ≤ k ∧ k ≤ M} ∩ ⋂ N : ℕ, ⋂ (_ : 1 ≤ N), ⋂ (_ : N ≤ M),
        {x : ℝ | ‖fourierPartialSum c N x‖ ≤ ‖fourierPartialSum c k x‖} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  refine MeasurableSet.iInter fun N => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (hmeas N) (hmeas k)
