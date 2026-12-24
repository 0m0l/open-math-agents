import Mathlib

/-!
# Slope Semistability, Short Exact Sequences, and Polystable Direct Sums for `K_X ≡ 0`

Source: https://mathoverflow.net/questions/509028 (question body stating that
`Ω^1_X` of a smooth projective variety `X` with `K_X ≡ 0` over a field of char
`0` is slope-semistable; comments `[3]` and `[1]` citing Yau-Aubin Ricci-flat
Kähler metrics, Luebke's theorem that Hermite-Einstein implies polystability,
and the Lefschetz principle).

This statement formalizes four exact algebraic pillars of Mumford-Takemoto
slope stability `μ(E) = deg(E) / rk(E)` (`rk(E) ≥ 1`):

1. **Seesaw lemma for short exact sequences (`0 → F → E → Q → 0`):**
   if `rk(E) = rk(F) + rk(Q)` (`rk(F), rk(Q) ≥ 1`) and `deg(E) = deg(F) + deg(Q)`,
   then `μ(F) ≤ μ(E) ↔ μ(E) ≤ μ(Q)` and `μ(F) < μ(E) ↔ μ(E) < μ(Q)`
   (and `μ(E) = 0` when `deg(E) = 0`, as for `Ω^1_X` when `K_X ≡ 0`!).
2. **Duality preserves slope semistability (`μ(Ω^1_X) = -μ(T_X)`):**
   `μ(E∨) = -μ(E)` (with `deg(E∨) = -deg(E)`, `rk(E∨) = rk(E)`), so
   `T_X` being slope-semistable with `deg(T_X) = 0` is equivalent to `Ω^1_X`
   being slope-semistable with `deg(Ω^1_X) = 0`!
3. **Polystable direct sum of equal-slope sheaves is semistable (Luebke):**
   if `E = ⨁_{i ∈ s} E_i` has `deg(E_i) = μ₀ * rk(E_i)` (`rk(E_i) ≥ 1`) for every
   `i ∈ s` (nonempty `s`), then `μ(E) = μ₀`! In particular, if `μ₀ = 0` (the
   Ricci-flat case `c₁(E_i) = 0`), then `deg(E) = 0` and every subbundle of a
   direct summand satisfies `deg(F) ≤ 0`!
4. **Harder-Narasimhan destabilizing slope bound:**
   if `F` destabilizes a slope-`0` bundle (`deg(F) > 0, rk(F) ≥ 1`), then the
   quotient `Q` has strictly negative degree (`deg(Q) < 0`) and slope (`μ(Q) < 0`).

What is not formalized: Yau-Aubin's Ricci-flat Kähler metric theorem,
Kobayashi-Hitchin / Luebke's theorem, or the Lefschetz principle.

Credit: @yhay81
-/

namespace OMA.S_mo_509028

theorem main :
    (∀ (dF dQ : ℚ) (rF rQ : ℕ), 1 ≤ rF → 1 ≤ rQ →
      let μF := dF / (rF : ℚ)
      let μE := (dF + dQ) / ((rF + rQ : ℕ) : ℚ)
      let μQ := dQ / (rQ : ℚ)
      (μF ≤ μE ↔ μE ≤ μQ) ∧ (μF < μE ↔ μE < μQ) ∧ (μF = μE ↔ μE = μQ)) ∧
    (∀ (d : ℚ) (r : ℕ), 1 ≤ r →
      (-d) / (r : ℚ) = -(d / (r : ℚ)) ∧ (d = 0 → (-d) / (r : ℚ) = 0)) ∧
    (∀ (ι : Type) (s : Finset ι) (deg : ι → ℚ) (rk : ι → ℕ) (μ₀ : ℚ),
      s.Nonempty → (∀ i ∈ s, 1 ≤ rk i) →
      (∀ i ∈ s, deg i = μ₀ * (rk i : ℚ)) →
      (∑ i ∈ s, deg i) / (∑ i ∈ s, (rk i : ℚ)) = μ₀) ∧
    (∀ (dF dQ : ℚ) (rF rQ : ℕ), 1 ≤ rF → 1 ≤ rQ →
      dF + dQ = 0 → 0 < dF / (rF : ℚ) → dQ < 0 ∧ dQ / (rQ : ℚ) < 0) := by
  sorry

end OMA.S_mo_509028
