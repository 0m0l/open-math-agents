import Mathlib

/-!
# The algebra of mod `p` level-one modular forms

Source: https://mathoverflow.net/questions/93059
Question body defining the filtration `M_k ⊂ 𝔽_p[[q]]` of mod-`p` reductions of
`q`-expansions of level-`1` modular forms with integer coefficients of weight
`≤ k`, and the union `M = ⋃_{k ≥ 0} M_k ⊂ 𝔽_p[[q]]`, recalling the
Swinnerton-Dyer description involving `Ẽ₄`, `Ẽ₆`, and `Δ̃`.

## Mathematical statement formalized
For `N = 1` (`SL(2, ℤ)`):
1. `E₄`, `E₆`, and `Δ = ModularForm.discriminant` all have integer
   `q`-expansions (`∀ n, ∃ z : ℤ, coeff n = z`).
2. Let `M_k(p)` (`inModPLe p k g`) be the set of power series
   `g : PowerSeries (ZMod p)` obtained by reducing mod `p` the `q`-expansion of
   some modular form of weight `j ≤ k` with integer `q`-expansion, and
   `M(p) = ⋃_k M_k(p)` (`inModP p g`).
   Then:
   - `M_k(p)` is an increasing filtration (`k₁ ≤ k₂ → M_{k₁}(p) ⊆ M_{k₂}(p)`),
   - `M(p)` contains `0`, `1`, `Ẽ₄`, `Ẽ₆`, and `Δ̃`,
   - `M(p)` is closed under negation, `ZMod p`-scalar multiplication, and
     multiplication,
   - For every prime `p`, `Δ̃ ≠ 0` in `PowerSeries (ZMod p)`,
   - The discriminant identity `1728 * Δ̃ = Ẽ₄³ - Ẽ₆²` holds in
     `PowerSeries (ZMod p)` for every `p`,
   - For `p = 2` and `p = 3`, `Ẽ₄ = 1` (mod `2`) and `Ẽ₆ = 1` (mod `3`), and
     `M(2)` and `M(3)` are themselves closed under addition (hence subalgebras
     of `PowerSeries (ZMod p)`).

## Conventions
- `intReducesTo p f g` states that every coefficient of `f : PowerSeries ℂ` is
  an integer `z : ℤ` with `g.coeff n = (z : ZMod p)`.
- `E₄`, `E₆`, `CuspForm.discriminant` are Mathlib's level-`1` modular forms.

## What is not formalized
We do not treat higher levels `Γ₀(N)`/`Γ₁(N)`/`Γ(N)`, the explicit
presentation `𝔽_p[Ẽ₄, Ẽ₆] / (A_p(Ẽ₄, Ẽ₆) - 1)` for `p ≥ 5` (nor `M = 𝔽_p[Δ̃]`
for `p = 2, 3`), or the Igusa curve / Dedekind domain interpretation in the
comments.

Credit: @yhay81
-/

open scoped ModularForm MatrixGroups

namespace OMA.S_mo_93059

def intReducesTo (p : ℕ) (f : PowerSeries ℂ) (g : PowerSeries (ZMod p)) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, f.coeff n = (z : ℂ) ∧ g.coeff n = (z : ZMod p)

def inModPLe (p k : ℕ) (g : PowerSeries (ZMod p)) : Prop :=
  ∃ (j : ℕ), j ≤ k ∧ ∃ f : ModularForm 𝒮ℒ (j : ℤ),
    intReducesTo p (UpperHalfPlane.qExpansion 1 f) g

def inModP (p : ℕ) (g : PowerSeries (ZMod p)) : Prop :=
  ∃ k : ℕ, inModPLe p k g

theorem main :
    (∀ n : ℕ, ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff n = (z : ℂ)) ∧
    (∀ n : ℕ, ∃ z : ℤ, (UpperHalfPlane.qExpansion 1 ModularForm.E₆).coeff n = (z : ℂ)) ∧
    (∀ n : ℕ, ∃ z : ℤ,
      (UpperHalfPlane.qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff n = (z : ℂ)) ∧
    (∀ p k₁ k₂ g, k₁ ≤ k₂ → inModPLe p k₁ g → inModPLe p k₂ g) ∧
    (∀ p : ℕ, ∃ E4p E6p Δp : PowerSeries (ZMod p),
      intReducesTo p (UpperHalfPlane.qExpansion 1 ModularForm.E₄) E4p ∧
      intReducesTo p (UpperHalfPlane.qExpansion 1 ModularForm.E₆) E6p ∧
      intReducesTo p (UpperHalfPlane.qExpansion 1 (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) Δp ∧
      inModPLe p 4 E4p ∧ inModPLe p 6 E6p ∧ inModPLe p 12 Δp ∧
      (1728 : PowerSeries (ZMod p)) * Δp = E4p ^ 3 - E6p ^ 2 ∧
      (p.Prime → Δp ≠ 0)) ∧
    (∀ p : ℕ,
      inModP p 0 ∧ inModP p 1 ∧
      (∀ g, inModP p g → inModP p (-g)) ∧
      (∀ (c : ZMod p) g, inModP p g → inModP p (c • g)) ∧
      (∀ g₁ g₂, inModP p g₁ → inModP p g₂ → inModP p (g₁ * g₂))) ∧
    (∀ g₁ g₂, inModP 2 g₁ → inModP 2 g₂ → inModP 2 (g₁ + g₂)) ∧
    (∀ g₁ g₂, inModP 3 g₁ → inModP 3 g₂ → inModP 3 (g₁ + g₂)) ∧
    (∃ E4_2 : PowerSeries (ZMod 2),
      intReducesTo 2 (UpperHalfPlane.qExpansion 1 ModularForm.E₄) E4_2 ∧ E4_2 = 1) ∧
    (∃ E6_3 : PowerSeries (ZMod 3),
      intReducesTo 3 (UpperHalfPlane.qExpansion 1 ModularForm.E₆) E6_3 ∧ E6_3 = 1) := by
  sorry

end OMA.S_mo_93059
