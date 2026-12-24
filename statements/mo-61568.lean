import Mathlib

/-!
# Trivial summands of tensor powers

Source: https://mathoverflow.net/questions/61568

The post observes that for every irreducible complex representation `V` of a group
`G`, the trivial representation occurs in the decomposition of `V^{⊗ k}` for
some `k > 2`. This is the existence claim that accompanies the question about
what the Schur type of an invariant multilinear form can reveal.

A trivial direct summand is expressed by a fixed vector `v` and an invariant
linear functional `f` with `f v = 1`. The action on the tensor power is diagonal.
The assertion is restricted to finite groups and finite-dimensional representations (since it fails for infinite groups, e.g. non-torsion 1D characters).
-/

namespace OMA.S_mo_61568

/-- The diagonal action on the homogeneous tensor power. -/
noncomputable def tensorPowerAction {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (k : ℕ) (g : G) :
    Module.End ℂ (TensorPower ℂ k V) :=
  PiTensorProduct.map (fun _ : Fin k => ρ g)

theorem main :
    ∀ (G V : Type) [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V] (ρ : Representation ℂ G V), ρ.IsIrreducible →
      ∃ k : ℕ, 2 < k ∧
        ∃ (v : TensorPower ℂ k V) (f : TensorPower ℂ k V →ₗ[ℂ] ℂ),
          f v = 1 ∧
          (∀ g, tensorPowerAction ρ k g v = v) ∧
          (∀ g x, f (tensorPowerAction ρ k g x) = f x) := by
  sorry

end OMA.S_mo_61568
