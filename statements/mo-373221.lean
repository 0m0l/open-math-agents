import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
Source: https://mathoverflow.net/questions/373221
Credit: @Kay0k1

An isotrivial case of the section question. For a constant finite group
G and a G-torsor over the base, twist a fixed curve by the torsor.
Write Gamma for the absolute Galois group, F for geometric curve points
and T i for geometric torsor fibers at infinitely many rational parameters.
A rational point on a twist is expressed in descent form as a G- and
Gamma-equivariant map from the fiber to F. A common G-fixed rational
point gives a constant equivariant morphism on the entire torsor, hence
a section of the associated family.

Assume pairwise independent specializations: while fixing a chosen point
of one fiber, Galois can move the chosen point of another by any g.
We prove a dichotomy: either a common fixed point exists or the selected
images occupy pairwise disjoint G-orbits, each containing its Galois orbit.
Thus if only finitely many points have Galois orbit contained in their
G-orbit, fiberwise solubility is equivalent to a constant section.
Finiteness of points of degree at most |G| suffices; this is stronger
than finiteness over individual number fields. No Hilbert specialization
or geometric descent theorem is assumed to be proved by this calculation.
-/

namespace OMA.S_mo_373221

variable (Γ G F : Type) [Group Γ] [Group G] [MulAction Γ F] [MulAction G F]

def Small (z : F) : Prop := ∀ σ : Γ, ∃ g : G, σ • z = g • z

def ConstantSection : Prop :=
  ∃ z : F, (∀ g : G, g • z = z) ∧ ∀ σ : Γ, σ • z = z

def Descends (T : Type) [MulAction Γ T] [MulAction G T] (f : T → F) : Prop :=
  (∀ (g : G) t, f (g • t) = g • f t) ∧ ∀ (σ : Γ) t, f (σ • t) = σ • f t

theorem main :
    ∀ (Γ G F I : Type) [Group Γ] [Group G] [Finite G] [Infinite I]
      [MulAction Γ F] [MulAction G F] (T : I → Type)
      [∀ i, MulAction Γ (T i)] [∀ i, MulAction G (T i)] (x : ∀ i, T i),
    (∀ (σ : Γ) (g : G) (z : F), σ • (g • z) = g • (σ • z)) →
    (∀ i (t : T i), ∃ g : G, t = g • x i) →
    (∀ i j, i ≠ j → ∀ g : G, ∃ σ : Γ, σ • x i = g • x i ∧ σ • x j = x j) →
    ((∀ f : ∀ i, T i → F, (∀ i, Descends Γ G F (T i) (f i)) →
      ConstantSection Γ G F ∨
      ((∀ i, Small Γ G F (f i (x i))) ∧
        ∀ i j, i ≠ j → ∀ g : G, f i (x i) ≠ g • f j (x j))) ∧
    (Finite {z : F // Small Γ G F z} →
      ((∀ i, ∃ f, Descends Γ G F (T i) f) ↔ ConstantSection Γ G F))) := by
  sorry

end OMA.S_mo_373221
