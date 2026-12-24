import OMAStatements.S_mo_353294
import Mathlib
open OMA.S_mo_353294

theorem OMA.solution : type_of% @OMA.S_mo_353294.main := by
  refine ⟨fun h => ?_, fun n F c r q hr hq hm hl => ?_⟩
  · obtain ⟨p, hp, hm⟩ := h {.X 1 - .X 0} ⟨0, by simp⟩
    rw [Finset.coe_singleton, Ideal.mem_span_singleton] at hm
    have := map_dvd (MvPolynomial.aeval fun _ => (Polynomial.X : Polynomial ℝ)) hm
    simp [← Polynomial.aeval_algHom_apply] at this
    exact hp this
  have : CompleteSpace (Metric.closedBall c r) := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall c r) := ⟨⟨c, by simpa⟩⟩
  have ht : ContractingWith q fun x : Metric.closedBall c r => (⟨_, hm x x.2⟩ : Metric.closedBall c r) := ⟨hq, LipschitzWith.of_dist_le_mul fun x y => hl x x.2 y y.2⟩
  refine ⟨_, (ht.fixedPoint _).2, fun i => ?_, fun x hx => ?_⟩
  · simpa using congrFun (congrArg Subtype.val ht.fixedPoint_isFixedPt) i
  · simpa [Subtype.dist_eq, dist_eq_norm] using ht.dist_fixedPoint_le ⟨x, hx⟩
