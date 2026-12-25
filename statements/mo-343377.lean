import Mathlib

/-!
# Conjugacy Invariance of `Γ \ G / K` and Connected Components `ℍ⁺ ⊔ ℍ⁻` for `GL₂(ℝ)`

Source: https://mathoverflow.net/questions/343377 (question body noting that
`S_{K_f}(G) = G(ℚ) \ G(𝔸) / (A_G(ℝ)^+ K_f K_∞)` is independent of the choice
of maximal compact `K_∞` up to conjugacy, and comment citing Deligne's Corvallis
1.2.7–1.2.8 on the one or two connected components `X^+`).

This statement formalizes three exact geometric/group-theoretic facts:
1. **Conjugacy invariance of double cosets `Γ \ G / K`:**
   for any group `G`, subgroups `Γ, K₁, K₂ : Subgroup G`, and `g : G` such that
   `∀ x, x ∈ K₂ ↔ g * x * g⁻¹ ∈ K₁` (i.e. `K₂ = g⁻¹ K₁ g`), right multiplication
   by `g⁻¹` induces a bijection between the double-coset quotients of `G` by
   `(Γ, K₁)` and `(Γ, K₂)`.
2. **Orthogonal maximal compact determinant (`O_n(ℝ)`):**
   for every `Q : Matrix (Fin n) (Fin n) ℝ` with `Qᵀ * Q = 1`, we have
   `Q.det = 1 ∨ Q.det = -1`.
3. **Action of `GL₂(ℝ)` on the two half-planes `ℍ⁺ ⊔ ℍ⁻`:**
   for any `a, b, c, d : ℝ` and `z : ℂ` with `c * z + d ≠ 0`,
   `(((a : ℂ) * z + b) / (c * z + d)).im = (a * d - b * c) * z.im / Complex.normSq (c * z + d)`,
   so `a * d - b * c > 0` preserves `z.im > 0` and `z.im < 0`, while
   `a * d - b * c < 0` swaps the two half-planes!

What is not formalized: reductive groups over `ℚ`, adeles, or Deligne's
classification of Shimura data `(G, X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_343377

theorem main : (∀ (G : Type) [Group G] (Γ K₁ K₂ : Subgroup G) (g : G), (∀ x : G, x ∈ K₂ ↔ g * x * g⁻¹ ∈ K₁) → let r₁ : Setoid G := ⟨fun x y ↦ ∃ γ ∈ Γ, ∃ k ∈ K₁, y = γ * x * k, ⟨fun x ↦ ⟨1, Γ.one_mem, 1, K₁.one_mem, by simp⟩, fun ⟨γ, hγ, k, hk, hxy⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K₁.inv_mem hk, by rw [hxy]; group⟩, fun ⟨γ₁, hγ₁, k₁, hk₁, hxy⟩ ⟨γ₂, hγ₂, k₂, hk₂, hyz⟩ ↦ ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K₁.mul_mem hk₁ hk₂, by rw [hyz, hxy]; group⟩⟩⟩; let r₂ : Setoid G := ⟨fun x y ↦ ∃ γ ∈ Γ, ∃ k ∈ K₂, y = γ * x * k, ⟨fun x ↦ ⟨1, Γ.one_mem, 1, K₂.one_mem, by simp⟩, fun ⟨γ, hγ, k, hk, hxy⟩ ↦ ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K₂.inv_mem hk, by rw [hxy]; group⟩, fun ⟨γ₁, hγ₁, k₁, hk₁, hxy⟩ ⟨γ₂, hγ₂, k₂, hk₂, hyz⟩ ↦ ⟨γ₂ * γ₁, Γ.mul_mem hγ₂ hγ₁, k₁ * k₂, K₂.mul_mem hk₁ hk₂, by rw [hyz, hxy]; group⟩⟩⟩; Nonempty (Quotient r₁ ≃ Quotient r₂)) ∧ (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ), Q.transpose * Q = 1 → Q.det = 1 ∨ Q.det = -1) ∧ (∀ (a b c d : ℝ) (z : ℂ), (c : ℂ) * z + d ≠ 0 → (((a : ℂ) * z + b) / ((c : ℂ) * z + d)).im = (a * d - b * c) * z.im / Complex.normSq ((c : ℂ) * z + d)) := by sorry

end OMA.S_mo_343377
