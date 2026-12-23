import OMAStatements.S_mo_490806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490806.main := by
  have hmono : StrictMono (fun x : ℝ => x ^ 3) := (by decide : Odd 3).strictMono_pow
  have hsurj : Function.Surjective (fun x : ℝ => x ^ 3) := by
    intro y
    by_cases hy : 0 ≤ y
    · refine ⟨y ^ ((1 : ℝ) / 3), ?_⟩
      dsimp only
      rw [← Real.rpow_natCast (y ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hy]
      norm_num
    · have hny : 0 ≤ -y := by linarith
      refine ⟨-((-y) ^ ((1 : ℝ) / 3)), ?_⟩
      dsimp only
      have hpow : ((-y) ^ ((1 : ℝ) / 3)) ^ 3 = -y := by
        rw [← Real.rpow_natCast ((-y) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hny]
        norm_num
      linarith
  let f : Homeomorph ℝ ℝ := (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) hmono hsurj).toHomeomorph
  refine ⟨f, fun _ => rfl, ?_, ?_⟩
  · exact contDiff_id.pow 3
  · intro hdiff
    have hf0 : f.symm 0 = 0 := by
      have h0 : f 0 = 0 := by norm_num [f]
      exact (f.symm_apply_eq).mpr h0.symm
    have hcomp_deriv : HasDerivAt (fun x : ℝ => f (f.symm x)) ((3 * (0 : ℝ) ^ 2) * deriv f.symm 0) 0 := by
      have hdf : HasDerivAt (fun x : ℝ => x ^ 3) (3 * (f.symm 0) ^ 2) (f.symm 0) := by
        simpa using (hasDerivAt_pow 3 (f.symm 0))
      rw [hf0] at hdf
      have hdf' : HasDerivAt f (3 * (0 : ℝ) ^ 2) (f.symm 0) := by
        rw [hf0]; exact hdf
      exact hdf'.comp 0 (hdiff 0).hasDerivAt
    have hid_eq : (fun x : ℝ => f (f.symm x)) = id := funext (fun x => f.apply_symm_apply x)
    rw [hid_eq] at hcomp_deriv
    have huniq := hcomp_deriv.unique (hasDerivAt_id (0 : ℝ))
    norm_num at huniq
