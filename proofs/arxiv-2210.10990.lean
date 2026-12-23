import OMAStatements.S_arxiv_2210_10990
import Mathlib

/-!
# Error of the affine interpolant of a surface patch
Credit: @Oceanswave

Following Zhang and Tan, Lemma 2.1, approximate a point's image with the
same barycentric combination of the sampled images. Its first-order error
cancels because the parameter points have that barycenter. The mean-value
estimate controls every Taylor remainder using the Jacobian's Frobenius norm.
-/

namespace SurfaceError
open OMA.S_arxiv_2210_10990 Set
open scoped Matrix.Norms.Frobenius NNReal

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma frobenius_bound {n m : ℕ} (T : E n →L[ℝ] E m) :
    ‖T‖ ≤ ‖Matrix.toEuclideanLin.symm T.toLinearMap‖ := by
  let A := Matrix.toEuclideanLin.symm T.toLinearMap
  apply T.opNorm_le_bound (norm_nonneg _)
  intro h
  have eqn : T h = Matrix.toEuclideanLin A h := by simp [A]
  rw [eqn]; change ‖WithLp.toLp 2 (A.mulVec (WithLp.ofLp h))‖ ≤ _
  have hv := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit (WithLp.ofLp h))
  rw [← Matrix.replicateCol_mulVec,Matrix.frobenius_norm_replicateCol,Matrix.frobenius_norm_replicateCol] at hv
  exact hv

theorem estimate {m : ℕ} (f : E 2 → E m) (v : Fin 3 → E 2) (C : ℝ≥0)
    (hd : ∀ x ∈ convexHull ℝ (Set.range v), DifferentiableAt ℝ f x)
    (hl : LipschitzOnWith C (jacobian f) (convexHull ℝ (Set.range v)))
    (x : E 2) (hx : x ∈ convexHull ℝ (Set.range v)) :
    Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤
      C * Metric.diam (convexHull ℝ (Set.range v)) ^ 2 := by
  let K := convexHull ℝ (Set.range v)
  let d := Metric.diam K
  let T := fderiv ℝ f x
  have bounded : Bornology.IsBounded K := isBounded_convexHull.mpr (Set.finite_range v).isBounded
  have dist_bound {y : E 2} (hy : y∈K) : ‖y-x‖ ≤ d := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem bounded hy hx
  have remainder {y : E 2} (hy : y∈K) : ‖f y-f x-T (y-x)‖ ≤ C*d^2 := by
    have local_bound (z : E 2) (hz : z∈K) : ‖fderiv ℝ f z-T‖ ≤ C*d := by
      have H := frobenius_bound (fderiv ℝ f z-T)
      have ident : Matrix.toEuclideanLin.symm (fderiv ℝ f z-T).toLinearMap = jacobian f z-jacobian f x := by
        unfold jacobian
        rw [← map_sub]; rfl
      rw [ident] at H
      exact H.trans ((hl.norm_sub_le hz hx).trans (mul_le_mul_of_nonneg_left (dist_bound hz) C.coe_nonneg))
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) local_bound (convex_convexHull ℝ _) hx hy
    exact h.trans (by calc
      _ ≤ (C*d)*d := mul_le_mul_of_nonneg_left (dist_bound hy) (mul_nonneg C.coe_nonneg Metric.diam_nonneg)
      _ = _ := by ring)
  obtain ⟨ι,inst,w,z,hn,hs,hz,bary⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let y := ∑ i, w i • f (z i)
  have member : y ∈ affineSpan ℝ (Set.range (f ∘ v)) := by
    apply convexHull_subset_affineSpan
    exact mem_convexHull_of_exists_fintype w (fun i => f (z i)) hn hs (fun i => by
      obtain ⟨j,eqn⟩ := hz i
      exact ⟨j,congrArg f eqn⟩) rfl
  have center : ∑ i, w i • (z i-x) = 0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,bary,← Finset.sum_smul,hs,one_smul,sub_self]
  have first_order : ∑ i, w i • T (z i-x) = 0 := by
    simpa only [map_sum,map_smul,map_zero] using congrArg T center
  have combine : ∑ i, w i • (f (z i)-f x-T (z i-x)) = y - f x := by
    simp only [smul_sub,Finset.sum_sub_distrib,first_order,sub_zero,← Finset.sum_smul,hs,one_smul,y]
  calc
    _ ≤ dist (f x) y := Metric.infDist_le_dist_of_mem member
    _ = ‖∑ i, w i • (f (z i)-f x-T (z i-x))‖ := by rw [combine,dist_comm,dist_eq_norm]
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ i, w i*(C*d^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (remainder (subset_convexHull ℝ _ (hz i))) (hn i)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

end SurfaceError

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  intro m f v C _ _ hd hl x hx
  exact SurfaceError.estimate f v C hd hl x hx
