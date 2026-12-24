import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Lemmas

/-!
Source: https://mathoverflow.net/questions/391114
Credit: @Kay0k1

Explicit infinitesimal calculation for q = 0 and n = p^r. Assume universal
constant global functions: on an affine base change with ring A, the
ring B of global functions is identified with A by e. Sections of mu_n
are precisely functions b with b^n = 1 (automatically units).
The representing algebra in the translated coordinate T = b - 1 is
k[T]/T^n, of dimension n. The point formula is natural under base
change, and multiplication has the infinitesimal law s + t + st.
This computes the degree-zero functor given the global functions
hypothesis; no higher flat direct image or geometric base change
theorem is asserted.
-/

namespace OMA.S_mo_391114

open Polynomial AdjoinRoot

theorem main :
    ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (r : ℕ),
      let P := (X : k[X]) ^ (p^r)
      Module.finrank k (AdjoinRoot P) = p^r ∧
      ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        [CharP A p] (e : A ≃ₐ[k] B),
        let point := fun f : AdjoinRoot P →ₐ[k] A => e (1 + f (root P))
        Function.Injective point ∧
        (∀ b : B, (∃ f, point f = b) ↔ b ^ (p^r) = 1) ∧
        (∀ f g, e.symm (point f * point g) - 1 =
          f (root P) + g (root P) + f (root P) * g (root P)) ∧
        (∀ (C : Type) [CommRing C] [Algebra k C] (u : A →ₐ[k] C) f,
          u (e.symm (point f)) = 1 + (u.comp f) (root P)) := by
  sorry

end OMA.S_mo_391114
