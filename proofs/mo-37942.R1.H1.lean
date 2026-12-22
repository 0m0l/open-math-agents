import OMAReductions.R_mo_37942_R1
import Mathlib

/-!
Proof of `mo-37942.R1.H1`: a rotation in the `(0, 2)`-coordinate plane extends to a smooth
ambient isotopy of `Sphere 3` whose time slices are rotations (smooth diffeomorphisms of `Sphere 3`).
-/

namespace OMA.Proof_mo_37942_R1_H1

open scoped Manifold ContDiff unitInterval
open OMA.S_mo_37942 (Sphere Interval)

private noncomputable def rotVec (a : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.cos a * v 0 - Real.sin a * v 2,
    v 1, Real.sin a * v 0 + Real.cos a * v 2, v 3]

private lemma rotVec_norm (a : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖rotVec a v‖ = ‖v‖ := by
  have hsq : ‖rotVec a v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, rotVec, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hcs := Real.cos_sq_add_sin_sq a
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  nlinarith [norm_nonneg (rotVec a v), norm_nonneg v]

private lemma rotVec_mem_sphere (a : ℝ) (y : Sphere 3) :
    rotVec a y.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hy := y.2
  rw [Metric.mem_sphere, dist_zero_right] at hy ⊢
  rw [rotVec_norm, hy]

private lemma rotVec_zero (v : EuclideanSpace ℝ (Fin 4)) : rotVec 0 v = v := by
  ext i
  fin_cases i <;> simp [rotVec]

private lemma rotVec_comp (a b : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    rotVec a (rotVec b v) = rotVec (a + b) v := by
  ext i
  fin_cases i <;>
    simp [rotVec, Real.cos_add, Real.sin_add] <;> ring

private noncomputable def rotSphere (a : ℝ) (y : Sphere 3) : Sphere 3 :=
  ⟨rotVec a y.1, rotVec_mem_sphere a y⟩

private lemma contMDiff_rotSphere_of_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    {α : M → ℝ} {y : M → Sphere 3}
    (hα : ContMDiff IM 𝓘(ℝ, ℝ) ∞ α) (hy : ContMDiff IM (𝓡 3) ∞ y) :
    ContMDiff IM (𝓡 3) ∞ (fun p => rotSphere (α p) (y p)) := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hcos : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun p => Real.cos (α p)) :=
    Real.contDiff_cos.contMDiff.comp hα
  have hsin : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun p => Real.sin (α p)) :=
    Real.contDiff_sin.contMDiff.comp hα
  have hyE : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun p => (y p).1) :=
    (contMDiff_coe_sphere (n := 3)).comp hy
  have hcoord (j : Fin 4) : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun p => (y p).1 j) :=
    (EuclideanSpace.proj j).contDiff.contMDiff.comp hyE
  have hpi : ContMDiff IM 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun p => ![Real.cos (α p) * (y p).1 0 - Real.sin (α p) * (y p).1 2,
        (y p).1 1,
        Real.sin (α p) * (y p).1 0 + Real.cos (α p) * (y p).1 2,
        (y p).1 3]) := by
    rw [contMDiff_pi_space]
    intro i
    fin_cases i
    · exact (hcos.mul (hcoord 0)).sub (hsin.mul (hcoord 2))
    · exact hcoord 1
    · exact (hsin.mul (hcoord 0)).add (hcos.mul (hcoord 2))
    · exact hcoord 3
  have hamb : ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (fun p => rotVec (α p) (y p).1) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.contMDiff.comp hpi
  exact hamb.codRestrict_sphere (fun p => rotVec_mem_sphere (α p) (y p))

private noncomputable def rotDiffeomorph (a : ℝ) : Sphere 3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere 3 where
  toFun := rotSphere a
  invFun := rotSphere (-a)
  left_inv y := by
    apply Subtype.ext
    change rotVec (-a) (rotVec a y.1) = y.1
    rw [rotVec_comp, neg_add_cancel, rotVec_zero]
  right_inv y := by
    apply Subtype.ext
    change rotVec a (rotVec (-a) y.1) = y.1
    rw [rotVec_comp, add_neg_cancel, rotVec_zero]
  contMDiff_toFun := contMDiff_rotSphere_of_angle contMDiff_const contMDiff_id
  contMDiff_invFun := contMDiff_rotSphere_of_angle contMDiff_const contMDiff_id

end OMA.Proof_mo_37942_R1_H1

open OMA.Proof_mo_37942_R1_H1 in
theorem OMA.solution : OMA.R_mo_37942_R1.H1 := by
  intro k F θ hθ hzero hcoords
  refine ⟨fun p => rotSphere (θ p.2) p.1, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_rotSphere_of_angle (hθ.comp contMDiff_snd) contMDiff_fst
  · intro t
    exact ⟨rotDiffeomorph (θ t), fun _ => rfl⟩
  · intro y
    apply Subtype.ext
    change rotVec (θ 0) y.1 = y.1
    rw [hzero, rotVec_zero]
  · intro x t
    apply Subtype.ext
    exact (hcoords x t).symm
