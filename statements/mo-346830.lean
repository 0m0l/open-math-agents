import Mathlib

/-!
# Weakly holomorphic modular forms as a finite module
Source: https://mathoverflow.net/questions/346830

The module is finitely generated at every positive level and every integer
weight. There is a cutoff `m` such that dividing a finite family of holomorphic
forms of weight `k + 12*m` by `Δ^m` (for instance, a basis) gives generators.
Their coefficients can already be taken in `ℂ[j]`, a subring of the weight-zero
ring. The cutoff is only shown to exist. No explicit value of `m` or minimal
generating set is given, so the request to find generators is answered only in
this form.

A weakly holomorphic form is represented by a holomorphic form divided by a
power of the discriminant. The discriminant has no zero on the upper half-plane
and vanishes at each cusp, so this representation allows precisely the finite
cusp poles in the question. The answer on the page treats only level one.
-/

namespace OMA.S_mo_346830

open Complex UpperHalfPlane CongruenceSubgroup
open scoped BigOperators ModularForm MatrixGroups

noncomputable def j (z : ℍ) : ℂ := (ModularForm.E₄ z) ^ 3 / ModularForm.discriminant z

def WeaklyHolomorphic (N : ℕ) (k : ℤ) (F : ℍ → ℂ) : Prop :=
  ∃ (m : ℕ) (f : ModularForm (Gamma0 N) (k + 12 * (m : ℤ))),
    ∀ z, F z = f z / (ModularForm.discriminant z) ^ m

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ k : ℤ,
      ∃ (m n : ℕ) (g : Fin n → ModularForm (Gamma0 N) (k + 12 * (m : ℤ))),
        ∀ F : ℍ → ℂ, WeaklyHolomorphic N k F →
          ∃ a : Fin n → Polynomial ℂ, ∀ z,
            F z = ∑ i, (a i).eval (j z) *
              (g i z / (ModularForm.discriminant z) ^ m) := by
  sorry

end OMA.S_mo_346830
