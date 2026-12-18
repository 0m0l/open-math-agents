import Mathlib

/-!
# The Clifford pairing as a cocycle commutator
Source: https://mathoverflow.net/questions/422022
Credit: @kent234535

Use multiplicative cocycles for the trivial action on complex scalars. The finite
group quotient is presented by a surjection π. The irreducible complex
representation is used in its Schur-lemma formulation: its commuting
automorphisms are exactly scalars (equivalent here by complete reducibility).
A projective extension is presented with a quotient factor set and the usual
normalization on the kernel. An ordinary extension over a cyclic subgroup is
written as a function on the ambient group with laws on the cyclic preimage.
The scalar in the conjugation equality is the value of the linear twist at x.
-/

namespace OMA.S_mo_422022

def Cocycle {A : Type} [Group A] (a : A → A → ℂˣ) : Prop :=
  (∀ x, a 1 x = 1 ∧ a x 1 = 1) ∧
    ∀ x y z, a x y * a (x * y) z = a y z * a x (y * z)

def Pairing {A : Type} [Group A] (a : A → A → ℂˣ) (x y : A) : ℂˣ :=
  a x y / a y x

theorem main :
    (∀ (A : Type) [CommGroup A] (a a' : A → A → ℂˣ) (b : A → ℂˣ),
      (∀ x y, a' x y = a x y * (b x * b y / b (x * y))) →
      Pairing a' = Pairing a) ∧
    (∀ (G A V : Type) [Group G] [Finite G] [CommGroup A] [Finite A]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (π : G →* A), Function.Surjective π →
      ∀ (ι : ℂˣ →* (V ≃ₗ[ℂ] V)), Function.Injective ι →
      (∀ z v, ι z v = (z : ℂ) • v) →
      (∀ z (L : V ≃ₗ[ℂ] V), Commute (ι z) L) →
      ∀ (ρ : π.ker →* (V ≃ₗ[ℂ] V)),
      (∀ L : V ≃ₗ[ℂ] V, (∀ u : π.ker, Commute L (ρ u)) → ∃ z, L = ι z) →
      ∀ (T : G → (V ≃ₗ[ℂ] V)) (a : A → A → ℂˣ), Cocycle a →
      (∀ u : π.ker, T u = ρ u) →
      (∀ g h, T g * T h = ι (a (π g) (π h)) * T (g * h)) →
      ∀ (g h : G) (R : G → (V ≃ₗ[ℂ] V)),
      (∀ u : π.ker, R u = ρ u) →
      (∀ u v, π u ∈ Subgroup.zpowers (π g) → π v ∈ Subgroup.zpowers (π g) →
        R (u * v) = R u * R v) →
      ∀ z : ℂˣ, ((T h)⁻¹ * R (h * g * h⁻¹) * T h = ι z * R g) ↔
        z = Pairing a (π g) (π h)) := by
  sorry

end OMA.S_mo_422022
