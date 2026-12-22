import OMAStatements.S_mo_359033

/-!
Take `c z = min 1 (infEDist z π.support)`. It is continuous, bounded by 1, and vanishes exactly on
the (closed) support. Since `X × Y` is second countable, `π` gives no mass to the complement of its
support, so `∫⁻ c ∂π = 0`; and for any measure `γ`, `∫⁻ c ∂γ = 0` iff `c = 0` `γ`-a.e. iff
`γ π.supportᶜ = 0`.
-/

-- simp with a fun_prop discharger turns the lintegral into an a.e. statement directly.
open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_359033.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν π _ _
  have hz (z) : min 1 (infEDist z π.support) = 0 ↔ z ∈ π.support := by
    simp [← mem_iff_infEDist_zero_of_closed Measure.isClosed_support]
  have h (γ : Measure _) : ∫⁻ z, min 1 (infEDist z π.support) ∂γ = 0 ↔ γ π.supportᶜ = 0 := by
    simp (disch := fun_prop) [Filter.EventuallyEq, ae_iff, Set.compl_def, hz]
  exact ⟨_, by fun_prop, by simp, hz, by simp [(h π).2 (by simp), h]⟩
