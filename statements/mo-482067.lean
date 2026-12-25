import Mathlib

/-!
# Fields of Definition of Automorphic Galois Representations and Inner Twists

Source: https://mathoverflow.net/questions/482067 (question body noting that
if `ρ : G → GL_2` has inner twists `χ_σ`, base-changing to the fixed field
associated with the intersection of the kernels of all characters appearing in
the inner twists removes the twists and defines `ρ` over the coefficient field).

This statement formalizes four exact group/Galois-theoretic pillars directly
from the question:

1. **Exact fixed-entry subgroup from a family of inner twists (`⋂_{σ ∈ T} ker χ_σ`):**
   for any group `G`, any field `L`, any `n : ℕ`, any representation
   `ρ : G → Matrix (Fin n) (Fin n) L`, any index type `ι`, any family of field
   automorphisms `σ : ι → L ≃+* L`, and any family of characters
   `χ : ι → G →* Lˣ` satisfying the inner-twist law
   `∀ i g, (ρ g).map (σ i) = (χ i g : L) • ρ g`,
   setting **`H := ⨅ i : ι, (χ i).ker`**:
   - `H` is a **normal** subgroup of `G`,
   - for every `h ∈ H` and every `i : ι`, **`(ρ h).map (σ i) = ρ h`** (every
     matrix entry lies in the fixed field `L^{⟨σ_i⟩}`!!)!
2. **Exact fixed-field subring characterization (`{x ∈ L | ∀ i, σ i x = x}`):**
   for any field `L` and family `σ : ι → L ≃+* L`, the set of simultaneously
   fixed elements forms a `Subfield L` (so every entry of `ρ(h)` for `h ∈ H`
   lies in that single coefficient subfield `E ⊆ L`!).
3. **Finite-index bound for a finite family of finite-order inner twists:**
   for any finite family `χ : Fin k → G →* Lˣ` where each `χ i` takes values
   in a finite group (`(χ i).range` finite of order `m_i`), the map
   `g ↦ (fun i ↦ χ i g)` has kernel `⨅ i, (χ i).ker`, so the quotient
   `G ⧸ (⨅ i, (χ i).ker)` injects into `∏ i, (χ i).range` and has finite
   index dividing `∏ i, Nat.card (χ i).range` (Wait: `≤ ∏ i, ...` and
   `Nat.card (G ⧸ H) ∣ ∏ i, Nat.card (χ i).range`!)!
4. **Compatibility of inner-twist characters with matrix multiplication:**
   if `ρ (g * h) = ρ g * ρ h` and `(ρ g).map σ = c • ρ g`, `(ρ h).map σ = d • ρ h`,
   then `(ρ (g * h)).map σ = (c * d) • ρ (g * h)`.

What is not formalized: Harris-Lan-Taylor-Thorne / Scholze Galois
representations for regular algebraic cuspidal automorphic representations of `GL_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_482067

theorem main :
    (∀ (G L ι : Type) [Group G] [Field L] (n : ℕ)
      (ρ : G → Matrix (Fin n) (Fin n) L) (σ : ι → L ≃+* L) (χ : ι → G →* Lˣ),
      (∀ (i : ι) (g : G), (ρ g).map (σ i) = (χ i g : L) • ρ g) →
      let H : Subgroup G := ⨅ i : ι, (χ i).ker;
      H.Normal ∧ ∀ h ∈ H, ∀ i : ι, (ρ h).map (σ i) = ρ h) ∧
    (∀ (L ι : Type) [Field L] (σ : ι → L ≃+* L),
      ∃ E : Subfield L, (E : Set L) = {x : L | ∀ i : ι, σ i x = x}) ∧
    (∀ (G L : Type) [Group G] [Field L] (k : ℕ) (χ : Fin k → G →* Lˣ),
      (∀ i : Fin k, Finite (χ i).range) →
      let H : Subgroup G := ⨅ i : Fin k, (χ i).ker;
      Nat.card (G ⧸ H) ∣ ∏ i : Fin k, Nat.card (χ i).range) ∧
    (∀ (L : Type) [Field L] (n : ℕ) (σ : L ≃+* L)
      (A B : Matrix (Fin n) (Fin n) L) (c d : L),
      A.map σ = c • A → B.map σ = d • B → (A * B).map σ = (c * d) • (A * B)) := by
  sorry

end OMA.S_mo_482067
