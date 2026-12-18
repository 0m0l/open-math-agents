import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H3.R1` of the 3D interaction Morawetz inequality
`NLSCritical.NLS_apriori.R1.H2.R1.H3` for the energy-critical defocusing NLS.
Credit: @ssydyc2

- `H1`: Energy conservation for local Schwartz solutions on `[-l, l]`.
- `H2`: A priori 3D interaction Morawetz `L^4_{t,x}` estimate in terms of initial `L^2` mass
  and any uniform energy upper bound `E` on `[-l, l]` (CKSTT 2004 / Tao Prop. 5.29).
- `main`: applies `H2` with `E = NLSCritical.energy (s.u 0)` justified by `H1`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1

/-- Conservation of Hamiltonian energy for local Schwartz solutions of the 3D energy-critical
defocusing NLS on `[-l, l]`. -/
def H1 : Prop :=
  ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ t ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t) = NLSCritical.energy (s.u 0)

/-- A priori 3D interaction Morawetz estimate for local Schwartz solutions under a uniform
energy bound on `[-l, l]`: purely differential/IBP estimate requiring no Strichartz machinery. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l > 0, ∀ s : NLSCritical.LocalSchwartzSolution l,
    ∀ E : ℝ, (∀ t ∈ Set.Icc (-l) l, NLSCritical.energy (s.u t) ≤ E) →
      ∫ t in Set.Icc (-l) l, ∫ x, ‖s.u t x‖ ^ 4 ≤
        C * (∫ x, ‖s.u 0 x‖ ^ 2) ^ (3 / 2 : ℝ) * E ^ (1 / 2 : ℝ)

theorem main : H1 → H2 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1.H3 := by
  intro hE hIM
  rcases hIM with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun l hl s =>
    hbound l hl s (NLSCritical.energy (s.u 0)) (fun t ht => (hE l hl s t ht).le)⟩

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H3_R1
