import OMAStatements.S_mo_307010
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307010.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U V _ _ _ _ _ _ res h
    by_contra hc
    push Not at hc
    have hs : Function.Surjective res := hc
    have := LinearMap.finrank_le_finrank_of_injective (f := (res.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)).choose) (by
      have hg := (res.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)).choose_spec
      intro x y hxy
      have := congrArg res hxy
      have e : ∀ z, res ((res.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)).choose z) = z := fun z => LinearMap.congr_fun hg z
      rwa [e, e] at this)
    omega
  · refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two]
    · intro a b h1 h2
      constructor <;> linarith
    · rintro ⟨q, h1, h2⟩
      linarith
  · intro d hd
    subst hd
    norm_num
  · intro α _ U hU
    by_contra hc
    push Not at hc
    have h1 : (⋃ n, U n).Countable := Set.countable_iUnion fun n => (hU n).finite.countable
    have h2 : (⋃ n, U n) = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x)
    rw [h2] at h1
    exact Set.not_countable_univ h1
