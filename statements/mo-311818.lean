import Mathlib

/-!
# Projecting onto the subspace with tied irreducible representations
Source: https://mathoverflow.net/questions/311818

For a finite group `G` the space of functions on `G` (the span of the group elements) decomposes via
the Fourier transform into matrix-coefficient spaces `M_μ`, one for each irreducible representation
`μ`, spanned by the states `|μ,a,b⟩`. The asker wants an operator on the space of functions on
`G × G` that keeps exactly the states `|μ,i,j⟩|μ,k,l⟩` with the same irreducible representation
on both factors and kills those with `μ ≠ ν`.

Claim: for any family `ρ i` of pairwise inequivalent irreducible complex representations of `G`
(for instance a full set of representatives of the irreducibles), the explicit operator
`P F (g,h) = ∑_μ (d_μ/|G|)^2 ∑_{x,y} χ_μ(x⁻¹) χ_μ(y⁻¹) F(gx, hy)` is an idempotent linear map,
its range lies in the span `tied` of the products `f ⊗ f'` with `f, f'` in the same
matrix-coefficient space, it fixes every such product and it kills every product `f ⊗ f'` with
`f`, `f'` coming from different representations.  (For a complete family these products span
everything, so `P` is the projection onto the tied subspace along the cross terms, with `A` and `B`
the identity.)
-/

namespace OMA.S_mo_311818

/-- The matrix coefficient space of a representation: functions `g ↦ φ (ρ g v)`. -/
def coeff {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ (v : V) (φ : Module.Dual ℂ V), f = fun g => φ (ρ g v)}

/-- The product function `(g, h) ↦ f g * f' h`. -/
def prod {G : Type} (f f' : G → ℂ) : G × G → ℂ := fun p => f p.1 * f' p.2

/-- The span of the products with the same representation on both factors. -/
def tied {G : Type} [Group G] {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i)) : Submodule ℂ (G × G → ℂ) :=
  Submodule.span ℂ {F | ∃ (i : ι) (f : G → ℂ) (f' : G → ℂ),
    f ∈ coeff (ρ i) ∧ f' ∈ coeff (ρ i) ∧ F = prod f f'}

theorem main : ∀ {G : Type} [Group G] [Fintype G] {ι : Type} [Fintype ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (_hirr : ∀ i, (ρ i).IsIrreducible)
    (_hne : ∀ i j, i ≠ j → ¬ Nonempty ((ρ i).Equiv (ρ j))),
    ∃ P : (G × G → ℂ) →ₗ[ℂ] (G × G → ℂ),
      (∀ (F : G × G → ℂ) (p : G × G), P F p = ∑ i, ∑ x : G, ∑ y : G,
        ((Module.finrank ℂ (V i) : ℂ) / (Fintype.card G : ℂ)) ^ 2 *
          (ρ i).character x⁻¹ * (ρ i).character y⁻¹ * F (p.1 * x, p.2 * y)) ∧
      (P ∘ₗ P = P) ∧
      (∀ F, P F ∈ tied ρ) ∧
      (∀ (i : ι) (f f' : G → ℂ), f ∈ coeff (ρ i) → f' ∈ coeff (ρ i) →
        P (prod f f') = prod f f') ∧
      (∀ (i j : ι), i ≠ j → ∀ (f f' : G → ℂ), f ∈ coeff (ρ i) → f' ∈ coeff (ρ j) →
        P (prod f f') = 0) := by
  sorry

end OMA.S_mo_311818
