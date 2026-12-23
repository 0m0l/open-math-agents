import OMAStatements.S_mo_128124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_128124.main := by
  intro k A _ _ _ _ _
  have hjac : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hmax : ∀ (I : Ideal A), I.IsPrime → I.IsMaximal := by
    intro I hI
    obtain ⟨M, hM, heq⟩ := isJacobsonRing_iff_sInf_maximal.mp hjac hI
    have hle : IsLocalRing.maximalIdeal A ≤ I := by
      rw [heq]
      refine le_sInf fun J hJ => ?_
      rcases hM J hJ with hJmax | rfl
      · rw [IsLocalRing.eq_maximalIdeal hJmax]
      · exact le_top
    rw [le_antisymm (IsLocalRing.le_maximalIdeal hI.ne_top) hle]
    exact IsLocalRing.maximalIdeal.isMaximal A
  rw [isArtinianRing_iff_isNoetherianRing_krullDimLE_zero]
  refine ⟨hnoeth, ?_⟩
  exact Ring.krullDimLE_zero_iff.mpr hmax
