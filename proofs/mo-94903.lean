import OMAStatements.S_mo_94903
import Mathlib

-- Problem: mo-94903
-- Upstream: https://mathoverflow.net/questions/94903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_94903.main := by
  constructor
  · intro E ι _ _ _ _ p hp hd f
    constructor
    · intro hf
      obtain ⟨s, C, _, hb⟩ := Seminorm.bound_of_continuous hp
        ((normSeminorm ℝ ℝ).comp f) hf.norm
      obtain ⟨i, hi⟩ := hd.finset_le s
      have hs : s.sup p ≤ p i := Finset.sup_le hi
      refine ⟨i, C, C.property, fun x => ?_⟩
      rw [← Real.norm_eq_abs]
      exact (hb x).trans (mul_le_mul_of_nonneg_left (hs x) C.property)
    · rintro ⟨i, C, hc, h⟩
      apply WithSeminorms.continuous_real_rng hp f
      refine ⟨{i}, ⟨C, hc⟩, fun x => ?_⟩
      rw [Finset.sup_singleton]
      exact (le_abs_self _).trans (h x)
  · intro I E F _ _ _ ι f
    constructor
    · intro hf i
      let := OMA.S_mo_94903.lcInductiveTopology ι
      apply hf.comp
      exact continuous_sInf_rng.mpr fun t ht => ht.2.2.2 i
    · intro h
      apply continuous_iff_le_induced.mpr
      apply sInf_le
      exact ⟨LocallyConvexSpace.induced f, topologicalAddGroup_induced f,
        ContinuousSMul.induced f, fun i => continuous_induced_rng.mpr (h i)⟩
