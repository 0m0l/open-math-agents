import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Mapping-Class Groups of Subsurfaces: Extension by Identity Homomorphism

Source: https://mathoverflow.net/questions/283567

We formalize the extension-by-identity construction from the answer and comments:
given a closed subspace `S` of a topological space `X`, every homeomorphism of
`S` fixing `frontier S` pointwise extends uniquely by the identity on `X \ S`
to a homeomorphism of `X`. This extension respects composition and identity
(giving a group homomorphism) and extends homotopies fixing `frontier S` to
homotopies on `X`, so it induces a homomorphism on mapping class groups
`Mod(S, ∂S) → Mod(X)`.
-/

open Set

namespace OMA.S_mo_283567

/-- Homeomorphisms of `S` fixing `frontier S` pointwise. -/
abbrev HomeoRelBoundary {X : Type*} [TopologicalSpace X] (S : Set X) :=
  {f : S ≃ₜ S // ∀ x : S, x.1 ∈ frontier S → f x = x}

/-- Homotopy relative to `frontier S` between boundary-fixing homeomorphisms of `S`. -/
def IsHomotopicRelBoundary {X : Type*} [TopologicalSpace X] {S : Set X}
    (f g : HomeoRelBoundary S) : Prop :=
  ∃ H : unitInterval × S → S,
    Continuous H ∧
    (∀ x : S, H (0, x) = f.1 x) ∧
    (∀ x : S, H (1, x) = g.1 x) ∧
    (∀ (t : unitInterval) (x : S), x.1 ∈ frontier S → H (t, x) = x)

/-- Homotopy between homeomorphisms of `X`. -/
def IsHomotopic {X : Type*} [TopologicalSpace X] (f g : X ≃ₜ X) : Prop :=
  ∃ H : unitInterval × X → X,
    Continuous H ∧
    (∀ x : X, H (0, x) = f x) ∧
    (∀ x : X, H (1, x) = g x)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] (S : Set X) (_ : IsClosed S),
      ∃ ext : HomeoRelBoundary S → (X ≃ₜ X),
        (∀ (f : HomeoRelBoundary S) (x : X) (hx : x ∈ S), ext f x = (f.1 ⟨x, hx⟩).1) ∧
        (∀ (f : HomeoRelBoundary S) (x : X), x ∉ S → ext f x = x) ∧
        (ext ⟨Homeomorph.refl S, fun _ _ => rfl⟩ = Homeomorph.refl X) ∧
        (∀ (f g : HomeoRelBoundary S),
          ext ⟨f.1.trans g.1, fun x hx => by
            change g.1 (f.1 x) = x
            rw [f.2 x hx, g.2 x hx]⟩ = (ext f).trans (ext g)) ∧
        (∀ (f g : HomeoRelBoundary S),
          IsHomotopicRelBoundary f g → IsHomotopic (ext f) (ext g)) := by
  sorry

end OMA.S_mo_283567
