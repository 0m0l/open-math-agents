import OMAStatements.S_mo_202688
import Mathlib

-- Problem: mo-202688
-- Upstream: https://mathoverflow.net/questions/202688
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_202688

theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k _
  have c (z : DualNumber k) : mulEps k z = ⟨0, z.fst⟩ := by
    change DualNumber.eps * z = _
    ext <;> simp
  have r (z) : z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 :=
    ⟨by rintro ⟨w, rfl⟩; simp [c], fun h => ⟨⟨z.snd, 0⟩, (c _).trans (TrivSqZeroExt.ext h.symm rfl)⟩⟩
  have K (x : TrivialMod k) : (DualNumber.eps : DualNumber k) • x = 0 := congrArg TrivialMod.mk (zero_mul x.1)
  refine ⟨?_, ?_, fun x => ⟨⟨x.1, 0⟩, rfl⟩, fun f => ?_, ?_, ?_⟩
  · ext z
    exact (r z).trans ⟨fun h => by simp [c, h]; rfl, fun h => congrArg TrivSqZeroExt.snd ((c z).symm.trans h)⟩
  · ext z
    exact (r z).trans ⟨congrArg TrivialMod.mk, congrArg TrivialMod.val⟩
  · ext
    exact (map_smul f _ _).trans (K _)
  · exact ⟨⟨fun f => (f 1).1, fun a => LinearMap.toSpanSingleton _ _ ⟨a⟩, fun f => by
      ext
      exact one_smul _ (f 1), one_mul⟩⟩
  · rintro ⟨s, h⟩
    have := map_smul s DualNumber.eps ⟨1⟩
    rw [K, map_zero] at this
    have := congrArg TrivSqZeroExt.snd (this.trans (c _))
    exact one_ne_zero ((congrArg TrivialMod.val (h ⟨1⟩)).symm.trans this.symm)
