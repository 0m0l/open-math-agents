import OMAStatements.S_mo_90909
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.Convex

open OMA.S_mo_90909

theorem OMA.solution : type_of% @OMA.S_mo_90909.main := by
  intro H _ _ S hS δ hδ _
  have outer : truncBall S δ ⊆ Metric.closedBall (0 : H) 1 := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  refine ⟨?_, ?_, ?_, ?_, outer⟩
  · intro x hx y hy a b ha hb hab
    constructor
    · simpa only [Metric.mem_closedBall, dist_zero_right] using
        convex_closedBall (0 : H) 1 (outer hx) (outer hy) ha hb hab
    · intro z hz
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)).trans
          (by rw [← add_mul, hab, one_mul])
  · intro x hx
    constructor
    · rw [norm_neg]
      exact hx.1
    · intro z hz
      rw [inner_neg_left, abs_neg]
      exact hx.2 z hz
  · unfold truncBall
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_norm continuous_const).inter ?_
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const).abs continuous_const
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    refine ⟨hx.trans (sub_le_self _ hδ.le), ?_⟩
    intro z hz
    exact (abs_real_inner_le_norm x z).trans (by rw [hS z hz, mul_one]; exact hx)
