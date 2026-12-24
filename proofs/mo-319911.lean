import OMAStatements.S_mo_319911

open OMA.S_mo_319911
open AddCircle ContinuousMap

theorem OMA.solution : type_of% @OMA.S_mo_319911.main := by
  intro T hT f hf
  constructor
  · have hs := (hasSum_sq_fourierCoeff (toLp (E := ℂ) 2 haarAddCircle ℂ f)).summable
    simpa only [fourierCoeff_toLp] using hs
  · have hsum (x : AddCircle T) :
        (∑' n : ℤ, fourierCoeff f n • fourier n x) = f x :=
      (has_pointwise_sum_fourier_series_of_summable hf.of_norm x).tsum_eq
    have hu := tendstoUniformly_tsum (f := fun (n : ℤ) (x : AddCircle T) =>
      fourierCoeff f n • fourier n x) hf (by
        intro n x
        rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one])
    simpa only [hsum] using hu
