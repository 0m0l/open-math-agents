import OMAStatements.S_mo_497035
import Mathlib.Data.Int.Order.Units

open OMA.S_mo_497035 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_497035.main := by
  intro G O _ _ g action rho ha hr
  let f := GeneralLinearGroup.det.comp (rho.comp action)
  let χ := Abelianization.lift f
  have hχ (x : G) : χ (Abelianization.of x) =
      GeneralLinearGroup.det (rho (action x)) := Abelianization.lift_apply_of f x
  have hsurj : Function.Surjective χ := by
    intro u
    obtain ⟨m, hm⟩ := GeneralLinearGroup.det_surjective (n := Fin (g + 1)) u
    obtain ⟨o, rfl⟩ := hr m
    obtain ⟨x, rfl⟩ := ha o
    exact ⟨Abelianization.of x, (hχ x).trans hm⟩
  obtain ⟨c, hc⟩ := hsurj (-1)
  refine ⟨χ, hχ, hsurj, c, hc, ?_⟩
  intro y hy
  have h := congrArg (fun z => χ z) hy
  change χ (y * y) = χ c at h
  rw [map_mul, Int.units_mul_self, hc] at h
  have hz := congrArg (fun u : ℤˣ => (u : ℤ)) h
  norm_num at hz
