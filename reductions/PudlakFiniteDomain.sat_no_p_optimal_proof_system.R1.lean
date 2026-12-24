import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Köbler–Messner–Torán (2003) Degree-Invariance Reduction for `sat_no_p_optimal_proof_system`

Splits `PudlakFiniteDomain.sat_no_p_optimal_proof_system` into:
- `H1`: Many-one degree invariance of the existence of a p-optimal proof system
  (Köbler–Messner–Torán [KMT03]): if `L₂` polynomial-time many-one reduces to `L₁`,
  `L₂` is nonempty, and `L₁` admits a p-optimal proof system, then `L₂` also admits
  a p-optimal proof system.
- `H2`: The canonical open conjecture that some nonempty language `L₀ ∈ NP` admits no
  p-optimal proof system.
-/

namespace OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1

/-- Many-one downward invariance of p-optimal proof systems (Köbler–Messner–Torán [KMT03]):
if `L₂ ≤_m^p L₁`, `L₂` is nonempty, and `L₁` has a p-optimal proof system, then `L₂`
also has a p-optimal proof system. -/
def H1 : Prop :=
  ∀ (L₁ L₂ : ComplexityTheory.DecisionProblem),
    PudlakFiniteDomain.ManyOneReducible L₂ L₁ →
    (∃ y₀, L₂ y₀ = true) →
    (∃ P, PudlakFiniteDomain.IsPOptimalProofSystem L₁ P) →
    (∃ P', PudlakFiniteDomain.IsPOptimalProofSystem L₂ P')

/-- Open single-language conjecture: there exists a nonempty language in `NP` with no
p-optimal proof system. -/
def H2 : Prop :=
  ∃ L₀ : ComplexityTheory.DecisionProblem,
    L₀ ∈ ComplexityTheory.NP ∧
    (∃ y₀, L₀ y₀ = true) ∧
    ¬∃ P, PudlakFiniteDomain.IsPOptimalProofSystem L₀ P

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.sat_no_p_optimal_proof_system := by
  rintro h1 ⟨L₀, hL₀_NP, hne, hno⟩ L hL hP
  exact hno (h1 L L₀ (hL.2 L₀ hL₀_NP) hne hP)

end OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_R1
