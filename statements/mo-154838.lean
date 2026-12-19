import Mathlib
/-! # Hall's subgroup topology and Weil's voisinages
https://mathoverflow.net/questions/154838 -/
namespace OMA.S_mo_154838
open Filter Topology Uniformity
theorem main : ∀ {G : Type*} [Group G] (Θ : Set (Subgroup G)), Θ.Nonempty →
 (∀ x : G, (∀ V ∈ Θ, x ∈ V) → x = 1) →
 (∀ V ∈ Θ, ∀ W ∈ Θ, V ⊓ W ∈ Θ) →
 (∀ V ∈ Θ, ∃ W ∈ Θ, W.Normal ∧ W ≤ V) →
 ∃ u : UniformSpace G, letI := u; IsTopologicalGroup G ∧ T2Space G ∧
 (∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | y * x⁻¹ ∈ V})) ∧
 (∀ x : G, (𝓝 x).HasBasis (· ∈ Θ) (fun V => {y | x⁻¹ * y ∈ V})) ∧
 (𝓤 G).HasBasis (· ∈ Θ) (fun V => {p | p.2 * p.1⁻¹ ∈ V}) := by sorry
end OMA.S_mo_154838
