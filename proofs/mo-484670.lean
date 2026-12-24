import OMAStatements.S_mo_484670
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  have hq : ∀ x : V → ℝ, dotProduct x ((G.lapMatrix ℝ).mulVec x) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro x
    rw [← toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
    ring
  refine ⟨SimpleGraph.isSymm_lapMatrix ℝ G, fun x => ⟨hq x, ?_⟩,
    SimpleGraph.lapMatrix_mulVec_const_eq_zero G,
    fun x => SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj G, ?_⟩
  · rw [hq x]
    have : 0 ≤ ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else (0 : ℝ) := by
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      split_ifs <;> positivity
    positivity
  · intro hc x
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨v₀⟩ := hc.nonempty
      exact ⟨x v₀, fun v => h v v₀ (hc.preconnected v v₀)⟩
    · rintro ⟨c, hc'⟩ i j _
      rw [hc' i, hc' j]
