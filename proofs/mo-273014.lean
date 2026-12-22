import OMAStatements.S_mo_273014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273014.main := by
  refine ⟨Set.Ioo (3/5) (4/5), rfl, by rw [Real.volume_Ioo]; norm_num, fun u hu => ?_⟩
  obtain ⟨hu1, hu2⟩ := hu
  set s := Real.sqrt (1 - u ^ 2) with hs
  have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs1 : s < 4 / 5 := by nlinarith
  have key : ∀ t, OMA.S_mo_273014.radialSq u t = 1 / 64 - s * t / 4 + t ^ 2 := by
    intro t
    unfold OMA.S_mo_273014.radialSq
    rw [← hs]
    nlinarith [hs2]
  refine ⟨s / 4, by positivity, by rw [key]; ring, fun t ht => ?_⟩
  obtain ⟨ht0, htT⟩ := ht
  rw [key]
  constructor
  · nlinarith [sq_nonneg (t - s / 8)]
  · nlinarith
