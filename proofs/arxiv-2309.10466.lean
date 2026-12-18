import OMAStatements.S_arxiv_2309_10466
import Mathlib

open OMA.S_arxiv_2309_10466 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_10466.main := by
  have hbot : LinearMap.range edgeBoundary = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_bot]
    apply Prod.ext
    · simp [edgeBoundary, edgeRestriction]
    · exact Subsingleton.elim _ _
  have he : Nonempty (IntervalH0 ≃ₗ[ℤ] ℤ) :=
    ⟨(Submodule.quotEquivOfEqBot _ hbot).trans LinearEquiv.prodUnique⟩
  refine ⟨?_, he, ?_⟩
  · haveI : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    obtain ⟨y, hy⟩ := id_nullhomotopic unitInterval
    have h1 : (ContinuousMap.const unitInterval y).Homotopic
        (ContinuousMap.const unitInterval (1 : unitInterval)) :=
      ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined y 1)
    refine ⟨{ toFun := ContinuousMap.const _ 1
              invFun := ContinuousMap.const _ PUnit.unit
              left_inv := ?_
              right_inv := ?_ }, fun x => rfl⟩
    · have : (ContinuousMap.const unitInterval PUnit.unit).comp (ContinuousMap.const PUnit 1)
          = ContinuousMap.id PUnit := by
        ext
      rw [this]
    · have : (ContinuousMap.const PUnit (1 : unitInterval)).comp
          (ContinuousMap.const unitInterval PUnit.unit)
          = ContinuousMap.const unitInterval (1 : unitInterval) := by
        ext; rfl
      rw [this]
      exact (hy.trans h1).symm
  · intro hs
    obtain ⟨e⟩ := he
    obtain ⟨a, ha⟩ := hs (e.symm 0)
    obtain ⟨b, hb⟩ := hs (e.symm 1)
    have hab : a = b := Subsingleton.elim _ _
    have h01 : e.symm 0 = e.symm 1 := by rw [← ha, ← hb, hab]
    exact zero_ne_one (e.symm.injective h01)
