import Mathlib

/-!
# Oddness Condition and `1`-Cocycle Selmer Kernel for `1`-Dimensional Galois Representations

Source: https://mathoverflow.net/questions/366877 (question body on the
Bloch–Kato–Selmer group `H^1_f(ℚ, V)` of a `1`-dimensional Galois representation
`V = χ ρ^* κ_cyc^n` with `n ≤ 0` and oddness condition `χ ρ^*(-1) · (-1)^n = -1`).

This statement formalizes two exact algebraic pillars:
1. **Parity characterization of oddness:** for any `a b : ℤ` with `a ^ 2 = 1`
   and `b ^ 2 = 1`, and any `n : ℤ`, letting `ε : ℤ := (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)`
   (the exact sign `(-1)^n` for integer `n`), we have `(a * b * ε) ^ 2 = 1` and
   `a * b * ε = -1 ↔ (a * b = 1 ∧ Odd n) ∨ (a * b = -1 ∧ Even n)`.
2. **Selmer kernel as a `K`-subspace of `1`-cocycles:** for any field `K`,
   group `G`, character `η : G →* Kˣ`, and local subgroups `L : ι → Subgroup G`
   (representing decomposition groups or inertia groups at places `v`), every
   `1`-cocycle `c : G → K` (`c (g * h) = c g + η g * c h`) satisfies `c 1 = 0`,
   every coboundary `g ↦ (η g : K) * x - x` is a `1`-cocycle, and the subspace
   of `1`-cocycles vanishing on every `L v` is closed under addition and
   `K`-scalar multiplication (and contains a coboundary `d_x` iff `x = 0` or
   `η` is trivial on every `L v`).

What is not formalized: continuous Galois cohomology `H^1(G_ℚ, V)`, Fontaine's
period ring `B_cris`, or the vanishing of `H^1_f(ℚ, χ ρ^* κ_cyc^n)`.

Credit: @yhay81
-/

namespace OMA.S_mo_366877

theorem main : (∀ (a b n : ℤ), a ^ 2 = 1 → b ^ 2 = 1 → let ε : ℤ := (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ); (a * b * ε) ^ 2 = 1 ∧ (a * b * ε = -1 ↔ (a * b = 1 ∧ Odd n) ∨ (a * b = -1 ∧ Even n))) ∧ (∀ (K G ι : Type) [Field K] [Group G] (η : G →* Kˣ) (L : ι → Subgroup G), (∀ c : G → K, (∀ g h : G, c (g * h) = c g + (η g : K) * c h) → c 1 = 0) ∧ (∀ x : K, ∀ g h : G, (η (g * h) : K) * x - x = ((η g : K) * x - x) + (η g : K) * ((η h : K) * x - x)) ∧ (∀ c₁ c₂ : G → K, ∀ t : K, (∀ g h, c₁ (g * h) = c₁ g + (η g : K) * c₁ h) → (∀ g h, c₂ (g * h) = c₂ g + (η g : K) * c₂ h) → (∀ i g, g ∈ L i → c₁ g = 0) → (∀ i g, g ∈ L i → c₂ g = 0) → (∀ g h, c₁ 1 + t * c₂ 1 = 0 ∧ c₁ (g * h) + t * c₂ (g * h) = (c₁ g + t * c₂ g) + (η g : K) * (c₁ h + t * c₂ h)) ∧ (∀ i g, g ∈ L i → c₁ g + t * c₂ g = 0)) ∧ (∀ x : K, (∀ i g, g ∈ L i → (η g : K) * x - x = 0) ↔ x = 0 ∨ ∀ i g, g ∈ L i → (η g : K) = 1)) := by sorry

end OMA.S_mo_366877
