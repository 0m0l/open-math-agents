import OMAReductions.R_wp_fatou_conjecture_R1_H2_R1

-- Credit: @mrcoven94

namespace OMA.R_wp_fatou_conjecture_R1_H2_R1_H2_R1

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

/-- Approximation by attracting parameters for interior parameters whose critical orbit
returns arbitrarily close to zero at arbitrarily late times. -/
def H1 : Prop :=
  ∀ c : ℂ, ‖c‖ ≤ 2 → 0 ≤ c.im →
    c ∈ interior {u : ℂ | ¬ Tendsto (fun k => (quadMap u)^[k] 0) atTop (cobounded ℂ)} →
    MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    c ∈ closure {u : ℂ | ∃ p z, IsAttractingCycle (quadMap u) p z ∧
      ∃ j, Tendsto (fun k => (quadMap u)^[j + p * k] 0) atTop (𝓝 z)}

/-- Approximation by attracting parameters for interior parameters whose critical orbit
eventually stays away from zero. -/
def H2 : Prop :=
  ∀ c : ℂ, ‖c‖ ≤ 2 → 0 ≤ c.im →
    c ∈ interior {u : ℂ | ¬ Tendsto (fun k => (quadMap u)^[k] 0) atTop (cobounded ℂ)} →
    ¬ MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    c ∈ closure {u : ℂ | ∃ p z, IsAttractingCycle (quadMap u) p z ∧
      ∃ j, Tendsto (fun k => (quadMap u)^[j + p * k] 0) atTop (𝓝 z)}

theorem main : H1 → H2 → OMA.R_wp_fatou_conjecture_R1_H2_R1.H2 := by
  intro hrecurrent hnonrecurrent c hc hi m
  let boundedParams : Set ℂ :=
    {u | ¬ Tendsto (fun k => (quadMap u)^[k] 0) atTop (cobounded ℂ)}
  have hclosure : c ∈ closure {u : ℂ | IsHyperbolicParam u} := by
    by_cases hInterior : c ∈ interior boundedParams
    · have hAttracting : c ∈ closure {u : ℂ | ∃ p z, IsAttractingCycle (quadMap u) p z ∧
          ∃ j, Tendsto (fun k => (quadMap u)^[j + p * k] 0) atTop (𝓝 z)} := by
        by_cases hReturn : MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0)
        · exact hrecurrent c hc hi hInterior hReturn
        · exact hnonrecurrent c hc hi hInterior hReturn
      exact closure_mono (fun _ hu => Or.inr hu) hAttracting
    · have hExterior : c ∈ closure boundedParamsᶜ := by
        rw [closure_compl]
        exact hInterior
      exact closure_mono (fun _ hu => Or.inl (not_not.mp hu)) hExterior
  obtain ⟨c', hc', hdist⟩ := Metric.mem_closure_iff.mp hclosure
    (1 / ((m : ℝ) + 1)) (by positivity)
  exact ⟨c', by simpa only [dist_comm c c', dist_eq_norm] using hdist, hc'⟩

end OMA.R_wp_fatou_conjecture_R1_H2_R1_H2_R1
