import Mathlib

/-!
# MathOverflow 202245: Profinite Topology and V-Kernels of Finite Inverse Monoids

For pseudovarieties of finite groups `V` and `W` and a finite inverse monoid `M`,
the `V`-kernel `K_V(M)` is the intersection of `f⁻¹(1)` over all relational morphisms
`f : M → G` into finite groups `G ∈ V`. We formalize relational morphisms, `V`-kernels,
and the semidirect product extension class `V * W`, and state the fundamental inclusion
`K_V(K_W(M)) ⊆ K_{V*W}(M)`.
-/

namespace OMA.S_mo_202245

/-- A monoid `M` is an inverse monoid if every element has a unique generalized inverse. -/
def IsInverseMonoid (M : Type) [Monoid M] : Prop :=
  ∀ x : M, ∃! y : M, x * y * x = x ∧ y * x * y = y

/-- A relational morphism from a monoid `M` to a group `G` is a submonoid of `M × G`
whose projection to `M` is surjective. -/
def IsRelMorphism {M G : Type} [Monoid M] [Group G] (R : Submonoid (M × G)) : Prop :=
  ∀ m : M, ∃ g : G, (m, g) ∈ R

/-- The `V`-kernel `K_V(M)` of a monoid `M` with respect to a class `V` of finite groups:
the submonoid of elements `m ∈ M` such that `(m, 1) ∈ R` for every relational morphism
`R` from `M` into a finite group `G ∈ V`. -/
def VKernel (V : (G : Type) → [Group G] → [Fintype G] → Prop) (M : Type) [Monoid M] :
    Submonoid M where
  carrier := {m : M | ∀ (G : Type) [Group G] [Fintype G], V G →
    ∀ (R : Submonoid (M × G)), IsRelMorphism R → (m, (1 : G)) ∈ R}
  one_mem' := fun _ _ _ _ R _ => R.one_mem
  mul_mem' := fun ha hb G _ _ hV R hR => by
    have h1 := ha G hV R hR
    have h2 := hb G hV R hR
    simpa using R.mul_mem h1 h2

/-- The extension/semidirect product class `V * W` of finite groups: a finite group `G`
belongs to `V * W` if there is a homomorphism `φ : G →* K` into some `K ∈ W`
whose kernel lies in `V`. -/
def SemidirectClass (V W : (G : Type) → [Group G] → [Fintype G] → Prop)
    (G : Type) [Group G] [Fintype G] : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : Fintype K) (φ : G →* K) (_ : Fintype φ.ker),
    W K ∧ V φ.ker

/-- For any classes `V, W` of finite groups and any finite inverse monoid `M`,
every element of `K_V(K_W(M))` lies in `K_{V*W}(M)`. -/
theorem main :
    ∀ (V W : (G : Type) → [Group G] → [Fintype G] → Prop)
      (M : Type) [Monoid M] [Fintype M],
      IsInverseMonoid M →
      ∀ (x : VKernel W M), x ∈ VKernel V (VKernel W M) →
        (x : M) ∈ VKernel (SemidirectClass V W) M := by
  sorry

end OMA.S_mo_202245
