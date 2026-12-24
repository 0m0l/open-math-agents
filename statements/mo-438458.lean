import Mathlib

/-!
# Removing the unipotent variables in the doubling integral

Source: https://mathoverflow.net/questions/438458
The integral is from Piatetski-Shapiro and Rallis, *L-functions for the classical groups*,
p. 5 (https://doi.org/10.1007/BFb0078126).

For a negligible orbit representative `γ`, the two unipotent factors `N₁, N₂` of the
stabilizer act through the block embedding of `G × G` into the doubled group `H`.
For `nᵢ ∈ Nᵢ(𝔸)`, put `p = γ (n₁,n₂) γ⁻¹`. Membership in the orbit stabilizer says
that `p` preserves the Lagrangian `L` defining the Siegel parabolic. The question asks
why its modulus `δ_P(p)` is one, so that the induced section satisfies
`f(γ (n₁,n₂) x) = f(γ x)` and can be taken outside the two unipotent integrals.

We use the defining linear actions on `V` and `V × V` over the adeles of the number
field. The unipotence of the two factors and the stabilizer inclusion are the input
from the orbit description. Since the Siegel modulus depends on the determinant of
the action on `L`, we write it as `modulus (detOn L p hp)`, where `modulus 1 = 1`.
This also covers the determinant norm convention in the question. The normalized
factor `ω` and the induction law are explicit.

The inner domains are the left quotients of `Nᵢ(𝔸)` by `Nᵢ(k)`. The outer domain is
the left quotient of `M(𝔸)` by `M(k)`, with `M` in `G × G`. We use their quotient
measures (the inner measure is the product measure) and evaluate the quotient integrands at chosen representatives. It gives precisely the product of
the two constant terms against the unipotent factors, with the section outside.
-/

open MeasureTheory

namespace OMA.S_mo_438458

abbrev Adeles (k : Type) [Field k] [NumberField k] :=
  NumberField.AdeleRing (NumberField.RingOfIntegers k) k

abbrev LeftQuot {U : Type} [Group U] (U₀ : Subgroup U) :=
  Quotient (QuotientGroup.rightRel U₀)

def Unipotent {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (u : V ≃ₗ[R] V) : Prop :=
  IsNilpotent (u.toLinearMap - 1 : Module.End R V)

noncomputable def detOn {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (L : Submodule R W) (p : W ≃ₗ[R] W) (hp : ∀ v ∈ L, p v ∈ L) : R :=
  LinearMap.det (p.toLinearMap.restrict hp)

theorem main :
    ∀ (k : Type) [Field k] [NumberField k]
    {V : Type} [AddCommGroup V] [Module (Adeles k) V]
    (G : Subgroup (V ≃ₗ[Adeles k] V)) (H : Subgroup ((V × V) ≃ₗ[Adeles k] (V × V)))
    (embed : (G × G) →* H)
    (hEmbed : ∀ a b : G,
      (embed (a, b)).val = LinearEquiv.prodCongr a.val b.val)
    (L : Submodule (Adeles k) (V × V)) [Module.Free (Adeles k) L] [Module.Finite (Adeles k) L]
    (γ : H) (N₁ N₂ : Subgroup G) (M : Subgroup (G × G))
    (N₁k : Subgroup N₁) (N₂k : Subgroup N₂) (Mk : Subgroup M)
    (h₁ : ∀ n : N₁, Unipotent n.val.val)
    (h₂ : ∀ n : N₂, Unipotent n.val.val)
    (hStab : ∀ (n₁ : N₁) (n₂ : N₂) v, v ∈ L →
      (γ * embed (n₁.val, n₂.val) * γ⁻¹).val v ∈ L)
    (modulus : Adeles k → ℝ) (hModulus : modulus 1 = 1)
    (ω : ℝ → ℂ) (hω : ω 1 = 1)
    (f : H → ℂ)
    (hSection : ∀ (p x : H) (hp : ∀ v ∈ L, p.val v ∈ L),
      f (p * x) = ω (modulus (detOn L p.val hp)) * f x)
    (φ₁ φ₂ : G → ℂ) (g₁ g₂ : G)
    [MeasurableSpace (LeftQuot N₁k)] [MeasurableSpace (LeftQuot N₂k)]
    [MeasurableSpace (LeftQuot Mk)]
    (μ₁ : Measure (LeftQuot N₁k)) (μ₂ : Measure (LeftQuot N₂k)) (μM : Measure (LeftQuot Mk))
    [SFinite μ₁] [SFinite μ₂],
    (∀ (n₁ : N₁) (n₂ : N₂),
      modulus (detOn L (γ * embed (n₁.val, n₂.val) * γ⁻¹).val
        (hStab n₁ n₂)) = 1) ∧
    (∀ (n₁ : N₁) (n₂ : N₂) (x : H),
      f (γ * embed (n₁.val, n₂.val) * x) = f (γ * x)) ∧
    (∫ m, (∫ n : LeftQuot N₁k × LeftQuot N₂k,
      f (γ * embed (n.1.out.val, n.2.out.val) * embed m.out.val * embed (g₁, g₂)) *
        (φ₁ (n.1.out.val * m.out.val.1 * g₁) *
          φ₂ (n.2.out.val * m.out.val.2 * g₂)) ∂(μ₁.prod μ₂)) ∂μM) =
    ∫ m, f (γ * embed m.out.val * embed (g₁, g₂)) *
      ((∫ n₁, φ₁ (n₁.out.val * m.out.val.1 * g₁) ∂μ₁) *
        (∫ n₂, φ₂ (n₂.out.val * m.out.val.2 * g₂) ∂μ₂)) ∂μM := by
  sorry

end OMA.S_mo_438458
