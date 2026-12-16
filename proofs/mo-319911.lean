import OMAStatements.S_mo_319911
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries

theorem OMA.solution : type_of% @OMA.S_mo_319911.main := by
  intro T _ f habs
  have hsum : Summable (fourierCoeff f) := Summable.of_norm habs
  constructor
  · let C : ℝ := ∑' k : ℤ, ‖fourierCoeff f k‖
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) ?_ (habs.mul_left C)
    intro n
    have hle : ‖fourierCoeff f n‖ ≤ C := habs.le_tsum n (fun _ _ => norm_nonneg _)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · have hunif : TendstoUniformly
        (fun s : Finset ℤ => fun x : AddCircle T => ∑ n ∈ s, fourierCoeff f n • fourier n x)
        (fun x : AddCircle T => ∑' n : ℤ, fourierCoeff f n • fourier n x) Filter.atTop :=
      tendstoUniformly_tsum habs fun n x => by
        rw [norm_smul, show ‖fourier n x‖ = 1 from Circle.norm_coe _, mul_one]
    have heq : (fun x : AddCircle T => ∑' n : ℤ, fourierCoeff f n • fourier n x) = ⇑f := by
      ext x
      exact (has_pointwise_sum_fourier_series_of_summable hsum x).tsum_eq
    rwa [heq] at hunif
