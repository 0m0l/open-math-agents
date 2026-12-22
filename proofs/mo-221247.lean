import OMAStatements.S_mo_221247
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_221247.main := by
  intro g hg P W D hW hind hD F L hF hFD
  classical
  have hL : ∀ p, L (W p 0) = 0 := by
    intro p
    have h1 : HasDerivAt (OMA.S_mo_221247.arc W p) (W p 0) 0 :=
      ((hW p).integral_hasStrictDerivAt 0 0).hasDerivAt
    have h0 : OMA.S_mo_221247.arc W p 0 = 0 := by
      simp [OMA.S_mo_221247.arc]
    have hF' : HasFDerivAt F (L.restrictScalars ℝ) (OMA.S_mo_221247.arc W p 0) := by
      rw [h0]
      exact hF.restrictScalars ℝ
    have h2 : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) (L (W p 0)) 0 :=
      hF'.comp_hasDerivAt (x := (0:ℝ)) h1
    have hcont : Filter.Tendsto (OMA.S_mo_221247.arc W p) (nhds 0) (nhds 0) := by
      have := h1.continuousAt.tendsto
      rwa [h0] at this
    have hev : (F ∘ OMA.S_mo_221247.arc W p) =ᶠ[nhds 0] fun _ => (0:ℂ) := by
      filter_upwards [hD p, hcont.eventually hFD] with t ht1 ht2
      exact ht2 ht1
    have h3 : HasDerivAt (F ∘ OMA.S_mo_221247.arc W p) 0 0 :=
      (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq hev
    exact h2.unique h3
  have hc := hind (fun i => L (fun j => if i = j then 1 else 0)) (by
    intro p
    have := hL p
    rw [pi_eq_sum_univ (W p 0), map_sum] at this
    simpa [map_smul] using this)
  have hc' : ∀ i, L (fun j => if i = j then 1 else 0) = 0 := fun i => congrFun hc i
  refine ContinuousLinearMap.ext fun v => ?_
  rw [pi_eq_sum_univ v, map_sum]
  simp [map_smul, hc']
