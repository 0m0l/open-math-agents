import Mathlib

/-!
# Injective resolution of the ring of entire functions

Source: https://mathoverflow.net/questions/324216
Credit: @bufoproover

Let `R` be the ring of entire functions on `ℂ`, with pointwise operations.
A function is entire if it is complex differentiable at every point of `ℂ`.
The source mentions that the global dimension may depend on the continuum
hypothesis and asks whether one can explicitly write down a minimal injective
resolution of the regular module `R`, and what it looks like.

The resolution asserted here is `0 → R → K → K/R → 0`, where `K` is
the fraction field of `R`. The first map is the canonical inclusion and
the second is the quotient by its image as an `R`-submodule. The sequence
is exact, `K` and `K/R` are injective `R`-modules in degrees zero and one,
respectively, and all later terms are zero. For minimality, the inclusion
is essential: every nonzero `R`-submodule of `K` intersects the image of
`R` nontrivially. The cokernel of the inclusion is already injective, so
its embedding into the degree-one term is the identity.
-/

namespace OMA.S_mo_324216

noncomputable def entireSubring : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := by
    change Differentiable ℂ (fun _ : ℂ => (0 : ℂ))
    fun_prop
  one_mem' := by
    change Differentiable ℂ (fun _ : ℂ => (1 : ℂ))
    fun_prop
  add_mem' := by
    intro f g hf hg
    change Differentiable ℂ f at hf
    change Differentiable ℂ g at hg
    change Differentiable ℂ (f + g)
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change Differentiable ℂ f at hf
    change Differentiable ℂ g at hg
    change Differentiable ℂ (f * g)
    exact hf.mul hg
  neg_mem' := by
    intro f hf
    change Differentiable ℂ f at hf
    change Differentiable ℂ (-f)
    exact hf.neg

abbrev R := ↥entireSubring

abbrev K := FractionRing R

theorem main :
    let i := Algebra.linearMap R K
    let S := LinearMap.range i
    let q := Submodule.mkQ S
    Function.Injective i ∧
      Function.Exact i q ∧
      Function.Surjective q ∧
      Module.Injective R K ∧
      Module.Injective R (K ⧸ S) ∧
      (∀ N : Submodule R K, N ≠ ⊥ → N ⊓ S ≠ ⊥) := by
  sorry

end OMA.S_mo_324216
