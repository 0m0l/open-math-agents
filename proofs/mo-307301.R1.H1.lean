import OMAReductions.R_mo_307301_R1

/- Credit: @bigdegenenergy -/

open scoped Topology ContDiff
open Set Filter OMA.S_mo_307301

private theorem density_at_identity {n k : ℕ} (g : MetricCoefficients n) (form : Form n k)
    {x : Coord n} (hx : g x = 1) : raisedDensity g form x = form x := by
  rw [raisedDensity, hx, Matrix.det_one, Real.sqrt_one, one_smul, inv_one,
    Matrix.mulVecLin_one]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem precompose_scalar {n k : ℕ}
    (a : Coord n [⋀^Fin k]→L[ℝ] ℝ) (c : ℝ) :
    a.compContinuousLinearMap (c • ContinuousLinearMap.id ℝ (Coord n)) = c ^ k • a := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a (fun i => c • v i) = c ^ k • a v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (a.map_smul_univ (fun _ : Fin k => c) v)

theorem OMA.solution : OMA.R_mo_307301_R1.H1 := by
  classical
  intro n q _ S U hS hU g h f c b _ hg hh hf form hform x hx vs
  let A : Coord n → Coord n := fun y => c • y + b
  let L : Coord n →L[ℝ] Coord n := c • ContinuousLinearMap.id ℝ (Coord n)
  have hA (y : Coord n) : HasFDerivAt A L y :=
    ((hasFDerivAt_id y).const_smul c).add_const b
  have he (y : Coord n) (hy : y ∈ S) : f =ᶠ[𝓝 y] A := by
    filter_upwards [hS.mem_nhds hy] with z hz
    exact hf z hz
  have hsrc : raisedDensity g (pull f form) =ᶠ[𝓝 x]
      (fun y => c ^ (q + 1) • form (A y)) := by
    filter_upwards [hS.mem_nhds hx.1] with y hy
    have hdy : fderiv ℝ f y = L := (he y hy).fderiv_eq.trans (hA y).fderiv
    rw [density_at_identity g (pull f form) (hg y hy), pull, hf y hy, hdy]
    exact precompose_scalar _ c
  have htgt : raisedDensity h form =ᶠ[𝓝 (f x)] form := by
    filter_upwards [hU.mem_nhds hx.2] with y hy
    exact density_at_identity h form (hh y hy)
  have hfAx : f x = A x := hf x hx.1
  have hd : DifferentiableAt ℝ form (f x) :=
    (hform.differentiableOn (by simp) (f x) hx.2).differentiableAt (hU.mem_nhds hx.2)
  rw [hsrc.fderiv_eq, htgt.fderiv_eq]
  have hdA : HasFDerivAt form (fderiv ℝ form (f x)) (A x) := hfAx ▸ hd.hasFDerivAt
  have hc : HasFDerivAt (fun y => c ^ (q + 1) • form (A y))
      (c ^ (q + 1) • (fderiv ℝ form (f x)).comp L) x := by
    change HasFDerivAt (c ^ (q + 1) • (form ∘ A)) _ x
    exact (hdA.comp x (hA x)).const_smul (c ^ (q + 1))
  rw [hc.fderiv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change c ^ (q + 1) *
      ((fderiv ℝ form (f x)) (c • Pi.single i 1)) (Fin.cons (Pi.single i 1) vs) = _
  rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ]
