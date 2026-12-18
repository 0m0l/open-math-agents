import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

namespace OMA.S_arxiv_1902_06560

/-- Zhang, arXiv:1902.06560, Claim 7, in its group-theoretic form.
The two right cosets are H and Hμ. The representation of H kills μ²,
as it factors through the meridional filling in the paper. -/
theorem main : ∀ {G K : Type*} [Group G] [Group K] (H : Subgroup G) [H.Normal]
    (μ : G), μ ∉ H → (∀ g : G, g ∈ H ∨ g * μ⁻¹ ∈ H) →
    ∀ (hμ : μ ^ 2 ∈ H) (ρ : H →* K), ρ ⟨μ ^ 2, hμ⟩ = 1 →
    ((∃ F : G →* K, F.comp H.subtype = ρ) ↔
      ∃ A : K, A ^ 2 = 1 ∧ ∀ b : H,
        A * ρ b * A⁻¹ = ρ ⟨μ * (b : G) * μ⁻¹,
          Subgroup.Normal.conj_mem inferInstance _ b.property μ⟩) := by
  sorry

end OMA.S_arxiv_1902_06560
