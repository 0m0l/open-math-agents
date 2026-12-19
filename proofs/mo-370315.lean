import OMAStatements.S_mo_370315
import Mathlib

/-!
Take the three sums to be `tsum`. Every family is summable, so each `tsum` is a sum (`Summable.hasSum`),
and regrouping a sigma family is `Summable.tsum_sigma'` (T3 and continuous addition suffice).
-/

theorem OMA.solution : type_of% @OMA.S_mo_370315.main := by
  intro R ι J _ _ _ _ hι hS hJ
  refine ⟨fun f => ∑' i, f i, fun i g => ∑' j, g j, fun h => ∑' p, h p,
    fun f => (hι f).hasSum, fun i g => (hJ i g).hasSum, fun h => (hS h).hasSum, fun h => ?_⟩
  exact (hS h).tsum_sigma' (fun i => hJ i _)
