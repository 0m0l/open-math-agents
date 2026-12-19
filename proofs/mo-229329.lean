import OMAStatements.S_mo_229329

open OMA.S_mo_229329
open scoped unitInterval

namespace OMA.P_mo_229329

lemma picardOne_path_derivative {m d : ℕ} (diffusion : Vec d → Diffusion m d)
    (t : I) (x : Vec d) (W : Path m) :
    HasFDerivAt (picardOne diffusion t x) ((diffusion x).comp (increment t)) W :=
  (((diffusion x).comp (increment t)).hasFDerivAt (x := W)).const_add x

end OMA.P_mo_229329

open OMA.P_mo_229329

theorem OMA.solution : type_of% @OMA.S_mo_229329.main := by
  constructor
  · intro m d diffusion x W t
    refine ⟨?_, hasFDerivAt_const x W, hasFDerivAt_id x,
      picardOne_path_derivative diffusion t x W, ?_⟩
    · intro n q hzero hlast
      rw [← map_sum, Finset.sum_range_sub (fun i => W (q i)), hzero, hlast]
      rfl
    · intro derivative h
      let eval := ContinuousLinearMap.apply ℝ (Vec d) (increment t W)
      exact (hasFDerivAt_id x).add (eval.hasFDerivAt.comp x h)
  · let A : Diffusion 0 0 := (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec 0)
    let H : Path 0 := ⟨fun s _ => (s : ℝ), continuous_pi fun _ => continuous_subtype_val⟩
    refine ⟨fun _ => A, H, contDiff_const, ?_, ?_, ?_⟩
    · refine ⟨‖A‖, norm_nonneg _, fun x => ?_⟩
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (1 : ℝ)) (norm_nonneg x)) (norm_nonneg A)
    · intro s
      ext i
      rw [intervalIntegral.integral_const]
      simp [H]
    · intro x W
      rw [(picardOne_path_derivative (fun _ => A) 1 x W).fderiv]
      intro h
      have hcoord := congrFun h (0 : Fin 1)
      norm_num [A, increment, H] at hcoord
