import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Lifting a differential operator

Source: https://mathoverflow.net/questions/230603

We formalize the local lifting construction and deck-transformation equivariance
from the answer: given a local operator `D : (M → E) → (M → F)` (modeling a
differential operator on sections), a local homeomorphism `p : Mt → M` (such as
a covering map), and a continuous group action of `Γ` on `Mt` by deck
transformations (`p (g • x) = p x`), there exists a unique local operator
`Dt : (Mt → E) → (Mt → F)` lifting `D` (i.e. `Dt (s ∘ p) = D s ∘ p`), and this
unique lift is automatically `Γ`-equivariant:
`Dt (fun y => st (g • y)) x = Dt st (g • x)`.
-/

open Filter Topology

namespace OMA.S_mo_230603

/-- An operator `D : (X → E) → (X → F)` is local if `(D s) x` depends only on
the germ of `s` at `x`. -/
def IsLocalOp {X E F : Type*} [TopologicalSpace X] (D : (X → E) → (X → F)) : Prop :=
  ∀ (s₁ s₂ : X → E) (x : X), s₁ =ᶠ[𝓝 x] s₂ → D s₁ x = D s₂ x

theorem main :
    ∀ (M Mt E F Γ : Type) [TopologicalSpace M] [TopologicalSpace Mt]
      [Nonempty E] [Group Γ] [MulAction Γ Mt] [ContinuousConstSMul Γ Mt]
      (p : Mt → M) (_ : IsLocalHomeomorph p)
      (_ : ∀ (g : Γ) (x : Mt), p (g • x) = p x)
      (D : (M → E) → (M → F)) (_ : IsLocalOp D),
      ∃! Dt : (Mt → E) → (Mt → F),
        IsLocalOp Dt ∧
        (∀ s : M → E, Dt (s ∘ p) = D s ∘ p) ∧
        (∀ (g : Γ) (st : Mt → E) (x : Mt), Dt (fun y => st (g • y)) x = Dt st (g • x)) := by
  sorry

end OMA.S_mo_230603
