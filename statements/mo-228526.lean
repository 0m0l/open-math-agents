import Mathlib

/-!
# Loop integrals of a central-extension cocycle are holonomies of lifts (and are not gauge invariant)
Source: https://mathoverflow.net/questions/228526

Let `E` be a central extension of a group `G` by the circle group `U(1)`, with a set-theoretic section `s`
and the 2-cocycle `θ` defined by `s g * s h = ι (θ g h) * s (g * h)`.  The asker defines the loop integral
`∮θ` for a loop `g_1 ⋯ g_N = 1` and asks whether it is the holonomy of a `U(1)`-bundle connection.

The claim below settles this precisely.
1. (holonomy) the product of the lifts `s g_1 ⋯ s g_N` of the loop lies in `U(1)` and equals `ι (∮θ)`;
2. for commuting `g, h` the commutator of the lifts is `ι (θ g h / θ h g)` (the genuinely gauge invariant datum);
3. under the asker's gauge transformation `θ → θ + ρ(g) + ρ(h) - ρ(gh)` (induced by changing the section to
   `ι (ρ g) * s g`) the loop integral changes by exactly `∏ ρ(g_k)`;
4. hence, contrary to the asker's remark that `∮θ` is the same for all `θ`, it is not gauge invariant:
   for every commuting pair `g, h` some gauge transformation changes the four term integral.
-/

namespace OMA.S_mo_228526

/-- The loop integral `∮θ = ∑ θ(g_0 ⋯ g_{n-1}, g_n)` (written multiplicatively in `Circle`),
starting from the partial product `P`. -/
noncomputable def loopInt {G : Type} [Group G] (θ : G → G → Circle) : G → List G → Circle
  | _, [] => 1
  | P, g :: l => θ P g * loopInt θ (P * g) l

/-- The gauge transformed cocycle. -/
noncomputable def gauge {G : Type} [Group G] (θ : G → G → Circle) (ρ : G → Circle) (g h : G) : Circle :=
  θ g h * ρ g * ρ h * (ρ (g * h))⁻¹

theorem main : ∀ {G E : Type} [Group G] [Group E] (π : E →* G) (_hπ : Function.Surjective π)
    (ι : Circle →* E) (_hι : Function.Injective ι) (_hker : ∀ e, π e = 1 ↔ e ∈ Set.range ι)
    (_hcent : ∀ z e, ι z * e = e * ι z)
    (s : G → E) (_hs : ∀ g, π (s g) = g) (θ : G → G → Circle)
    (hθ : ∀ g h, s g * s h = ι (θ g h) * s (g * h)),
    (∀ l : List G, l.prod = 1 → (l.map s).prod = ι (loopInt θ 1 l)) ∧
    (∀ g h : G, g * h = h * g →
      s g * s h * (s g)⁻¹ * (s h)⁻¹ = ι (θ g h * (θ h g)⁻¹)) ∧
    (∀ ρ : G → Circle,
      (∀ g h, (ι (ρ g) * s g) * (ι (ρ h) * s h) =
        ι (gauge θ ρ g h) * (ι (ρ (g * h)) * s (g * h))) ∧
      ∀ l : List G, l.prod = 1 →
        loopInt (gauge θ ρ) 1 l = loopInt θ 1 l * (l.map ρ).prod) ∧
    (∀ g h : G, g * h = h * g → ∃ ρ : G → Circle,
      loopInt (gauge θ ρ) 1 [g, h, g⁻¹, h⁻¹] ≠ loopInt θ 1 [g, h, g⁻¹, h⁻¹]) := by
  sorry

end OMA.S_mo_228526
