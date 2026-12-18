import Mathlib
/-! # Global sections of canonical line bundle on projective curve with everywhere vanishing derivative
https://mathoverflow.net/questions/394909

Function-field formulation: P indexes the closed points, ord gives their normalized
orders on nonzero functions, and L is the Riemann–Roch space in its valuation description.
The calculation works for any effective divisor, in particular the zero divisor of a regular differential. -/
namespace OMA.S_mo_394909
theorem main : ∀ (k K P : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p]
    (ord : P → Kˣ →* Multiplicative ℤ) (L : (P → ℤ) → Submodule k K),
    (∀ D (u : Kˣ), (u : K) ∈ L D ↔ ∀ x, -(ord x u).toAdd ≤ D x) →
    ∀ (Z : P →₀ ℕ) (V : Submodule k K),
    (∀ f, f ∈ V ↔ f ∈ L (fun x => (Z x : ℤ)) ∧ ∃ t : K, t ^ p = f) →
    Module.finrank k V = Module.finrank k (L (fun x => (Z x : ℤ) / p)) := by sorry
end OMA.S_mo_394909
