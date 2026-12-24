import Mathlib

/-!
# Genus-4 Curves with Jacobian Isomorphic to `E^4`: Moduli Dimensions and Codimension Formula

Source: https://mathoverflow.net/q/347990 (question body comparing
`dim M_4 = 3 * 4 - 3 = 9`, `dim A_4 = 10`, and the 1-dimensional diagonal
locus `Δ : M_{1,1} → A_4` of fourth powers `E^4`, giving complementary
dimension `9 + 1 - 10 = 0`).

This statement formalizes four exact moduli-dimension and matrix/lattice
pillars directly from the question:

1. Exact moduli-space dimensions and Torelli codimension for all `g ≥ 2`:
   - `dimM g = 3 * g - 3`, `dimA g = g * (g + 1) / 2`,
   - exact codimension identity `2 * (dimA g - dimM g) = (g - 2) * (g - 3)`
     (in particular `dimM g ≤ dimA g` for ALL `g ≥ 2`, with **equality iff
     `g = 2 ∨ g = 3`**, and **codimension `1`** uniquely at **`g = 4`**,
     the hyperelliptic/Torelli divisor `9` inside `10`!!).
2. Exact expected intersection dimension of the diagonal locus
   `Δ_g : M_{1,1} → A_g` (`dim = 1`, sending `E ↦ E^g`) with the Torelli locus
   `M_g ↪ A_g`:
   - `expInt g = dimM g + 1 - dimA g`,
   - `g = 2`: `3 + 1 - 3 = 1` (positive-dimensional!),
   - `g = 3`: `6 + 1 - 6 = 1` (positive-dimensional!),
   - **`g = 4`: `9 + 1 - 10 = 0`** (exact zero-dimensional expected intersection
     from the question!),
   - `g ≥ 5`: `dimM g + 1 < dimA g` (strictly negative expected dimension,
     overdetermined!).
3. Exact Siegel upper-half-space period matrix realization of `E^g`:
   for `τ ∈ ℂ` with `0 < τ.im`, the diagonal matrix `Ω(τ) = τ • I_g` is
   symmetric (`Ω^T = Ω`) and has positive-definite imaginary part
   `v^T (Im Ω) v = τ.im * ∑ v_i^2 > 0` for all nonzero `v ∈ ℝ^g`, and the
   map `τ ↦ τ • I_g` is injective!
4. Exact automorphism-group lower bound on `E^g`: the symmetric group
   `Equiv.Perm (Fin g)` acts faithfully on `E^g` by permuting factors
   (`card = g!`, so `g = 4` yields at least `24` automorphisms of `E^4` as a
   ppav — and `2^g * g! = 384` including sign flips `±1` on each factor!).

What is not formalized: the exact intersection number `[M̄_4] · [Δ_4]` in
`Ā_4`, or the complete list of genus-4 curves with Jacobian `≅ E^4`.

Credit: @yhay81
-/

namespace OMA.S_mo_347990

/-- Dimension `3g - 3` of the moduli space `M_g` for `g ≥ 2`. -/
def dimM (g : ℕ) : ℕ := 3 * g - 3

/-- Dimension `g(g+1)/2` of the Siegel moduli space `A_g`. -/
def dimA (g : ℕ) : ℕ := g * (g + 1) / 2

theorem main :
    (∀ g : ℕ, 2 ≤ g →
      dimM g ≤ dimA g ∧
      2 * (dimA g - dimM g) = (g - 2) * (g - 3) ∧
      (dimM g = dimA g ↔ g = 2 ∨ g = 3) ∧
      (dimA g - dimM g = 1 ↔ g = 4) ∧
      (dimM g + 1 < dimA g ↔ 5 ≤ g)) ∧
    (dimM 4 = 9 ∧ dimA 4 = 10 ∧ (dimM 4 : ℤ) + 1 - (dimA 4 : ℤ) = 0 ∧
      (dimM 2 : ℤ) + 1 - (dimA 2 : ℤ) = 1 ∧
      (dimM 3 : ℤ) + 1 - (dimA 3 : ℤ) = 1) ∧
    (∀ (g : ℕ) (τ : ℂ), 1 ≤ g → 0 < τ.im →
      let Ω : Matrix (Fin g) (Fin g) ℂ := τ • (1 : Matrix (Fin g) (Fin g) ℂ)
      Ω.transpose = Ω ∧
      (∀ v : Fin g → ℝ, v ≠ 0 →
        0 < ∑ i : Fin g, ∑ j : Fin g, v i * (Ω i j).im * v j)) ∧
    (∀ (g : ℕ) (τ₁ τ₂ : ℂ), 1 ≤ g →
      τ₁ • (1 : Matrix (Fin g) (Fin g) ℂ) = τ₂ • (1 : Matrix (Fin g) (Fin g) ℂ) → τ₁ = τ₂) ∧
    (Fintype.card (Equiv.Perm (Fin 4)) = 24 ∧ 2 ^ 4 * Fintype.card (Equiv.Perm (Fin 4)) = 384) := by
  sorry

end OMA.S_mo_347990
