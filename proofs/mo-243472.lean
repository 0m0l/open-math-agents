import OMAStatements.S_mo_243472
import Mathlib

open OMA.S_mo_243472 Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243472.main) := by
  intro H
  have hsvd : IsSVD (0 : Mat 1 1) 1 0 1 := by
    refine ⟨by simp, by simp, fun i j _ => rfl, fun i j => le_rfl, by simp⟩
  obtain ⟨u, d, v, -, hd0, -, hev, -, hT, -⟩ := H 1 1 0 1 1 0 1 hsvd
  have habs : (fun t => d t 0 0) =ᶠ[nhds 0] fun t => |t| := by
    filter_upwards [hev] with t ht
    obtain ⟨hu, hv, -, hnn, hA⟩ := ht
    have hu' := congrFun (congrFun hu 0) 0
    have hv' := congrFun (congrFun hv 0) 0
    have hA' := congrFun (congrFun hA 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply] at hu' hv' hA'
    have h0 := hnn 0 0
    have hu2 : |u t 0 0| = 1 := by
      have : |u t 0 0| ^ 2 = 1 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (u t 0 0)]
    have hv2 : |v t 0 0| = 1 := by
      have : |v t 0 0| ^ 2 = 1 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (v t 0 0)]
    have key : |t| = d t 0 0 := by
      conv_lhs => rw [hA']
      rw [abs_mul, abs_mul, hu2, hv2, abs_of_nonneg h0]
      ring
    exact key.symm
  obtain ⟨a, b, hda, -⟩ := hT 0 0
  have : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 :=
    (hda.congr_of_eventuallyEq habs.symm).differentiableAt
  exact not_differentiableAt_abs_zero this
