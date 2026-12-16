import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

/-!
# What is a non-smooth connection?

Source: https://mathoverflow.net/questions/429212

The question defines a Hurewicz connection on a continuous map `p : E → B` as a continuous
section `λ : Cocyl(p) → E^I` of the natural map `E^I → Cocyl(p) = B^I ×_B E` sending a path
`γ` in `E` to `(p ∘ γ, γ(0))`, together with functoriality under reparameterization of paths.
As observed in the comments, for a trivial fiber bundle `p = Prod.fst : B × F → B`:
1. The cocylinder `Cocyl(Prod.fst)` is homeomorphic to `C(I, B) × F`.
2. `Prod.fst : B × F → B` admits a canonical continuous Hurewicz connection `λ` that is
   equivariant under every continuous reparameterization `φ : I → I` with `φ(0) = 0`.
-/

open unitInterval

namespace OMA.S_mo_429212

/-- The cocylinder `Cocyl(p) = B^I ×_B E = {(β, e) ∈ C(I, B) × E | β(0) = p(e)}`. -/
def Cocyl {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) : Type :=
  {x : C(I, B) × E // x.1 0 = p x.2}

instance instTopologicalSpaceCocyl {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) : TopologicalSpace (Cocyl p) :=
  inferInstanceAs (TopologicalSpace {x : C(I, B) × E // x.1 0 = p x.2})

/-- A Hurewicz connection on `p : C(E, B)` is a continuous map `λ : C(Cocyl p, C(I, E))`
lifting each `(β, e)` to a path `γ` in `E` with `p ∘ γ = β` and `γ 0 = e`. -/
def IsHurewiczConnection {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (lam : C(Cocyl p, C(I, E))) : Prop :=
  (∀ (x : Cocyl p) (t : I), p (lam x t) = x.1.1 t) ∧
  (∀ x : Cocyl p, lam x 0 = x.1.2)

/-- For any trivial bundle `Prod.fst : B × F → B`, the cocylinder `Cocyl(Prod.fst)` is
homeomorphic to `C(I, B) × F`, and there exists a continuous Hurewicz connection `lam` that
commutes with every continuous reparameterization `φ : C(I, I)` with `φ 0 = 0`. -/
theorem main :
    ∀ (B F : Type) [TopologicalSpace B] [TopologicalSpace F],
      let p : C(B × F, B) := ContinuousMap.fst
      Nonempty (Cocyl p ≃ₜ C(I, B) × F) ∧
      ∃ lam : C(Cocyl p, C(I, B × F)),
        IsHurewiczConnection p lam ∧
        ∀ (x : Cocyl p) (φ : C(I, I)) (hφ : φ 0 = 0) (t : I),
          lam ⟨(x.1.1.comp φ, x.1.2), by
            change x.1.1 (φ 0) = x.1.2.1
            rw [hφ]
            exact x.2⟩ t = lam x (φ t) := by
  sorry

end OMA.S_mo_429212
