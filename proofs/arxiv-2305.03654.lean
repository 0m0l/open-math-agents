import OMAStatements.S_arxiv_2305_03654
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_03654.main := by
  intro R c θ α hR hc hθ hα u u₁ u₂ v hu hu₁ hv hd hd₁ heq hu0 hu₁0 hu1 hu₁1
  have hle : -R ≤ 0 := by linarith
  have hvα : ContinuousOn (fun s => v s ^ α) (Set.Icc (-R) 0) :=
    hv.rpow_const (fun x _ => Or.inr hα.1.le)
  have hE : Continuous (fun s : ℝ => Real.exp (-c * (s + R))) := by fun_prop
  constructor
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (f := fun s => c * u s - u₁ s) (f' := fun s => v s ^ α)
      ((continuousOn_const.mul hu).sub hu₁)
      (fun s hs => (((hd s hs).const_mul c).sub (hd₁ s hs)).congr_deriv (by
        have := heq s hs; linarith))
      (hvα.intervalIntegrable_of_Icc hle)
    rw [h]; rw [hu0, hu₁0, hu1, hu₁1]; ring
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
      (f := fun s => -(u₁ s * Real.exp (-c * (s + R))))
      (f' := fun s => v s ^ α * Real.exp (-c * (s + R)))
      ((hu₁.mul hE.continuousOn).neg)
      (fun s hs => by
        have hexp : HasDerivAt (fun s : ℝ => Real.exp (-c * (s + R)))
            (Real.exp (-c * (s + R)) * (-c * 1)) s :=
          (((hasDerivAt_id s).add_const R).const_mul (-c)).exp
        refine (((hd₁ s hs).mul hexp).neg).congr_deriv ?_
        have := heq s hs
        have hv' : v s ^ α = c * u₁ s - u₂ s := by linarith
        rw [hv']; ring)
      ((hvα.mul hE.continuousOn).intervalIntegrable_of_Icc hle)
    rw [h]; rw [hu₁0, hu₁1]; simp
