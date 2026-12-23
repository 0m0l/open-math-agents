import Mathlib

/-!
# If p = 0 and df = 0, is f a pth power? (polynomial ring case)

Source: https://mathoverflow.net/questions/81219

The question: let `p` be a prime and `A` a ring with `p = 0` in `A` which is perfect in the
sense `A^p = A` (not assumed integral or reduced). Let `B` be an `A`-algebra and `f ∈ B` with
`df = 0` in `Ω_{B/A}`. Under what conditions may we deduce `f ∈ B^p`? The question asserts:
the conclusion is true, for instance, when `B` is a polynomial ring over `A`.

`main` states that asserted case: for every prime `p`, every commutative ring `A` with
`(p : A) = 0` in which every element is a `p`th power, every set of variables `σ` and every
`f` in the polynomial ring `B = A[x_s : s ∈ σ]` with `d f = 0` in the Kaehler differentials
`Ω[B⁄A]`, there is `g ∈ B` with `f = g ^ p`.
A disproof would be such an `A`, `σ` and `f` with `d f = 0` but `f` not a `p`th power.

Formalization notes:
* `p = 0 in A` is the hypothesis `(p : A) = 0`; no integrality or reducedness is assumed
  (the zero ring is allowed, where the claim is trivial).
* `A^p = A` is the hypothesis that every `a : A` equals `b ^ p` for some `b : A`.
* A polynomial ring over `A` is `MvPolynomial σ A`, with an arbitrary type `σ` of variables
  (finitely or infinitely many).
* `df` is `KaehlerDifferential.D A B f`, the universal derivation into `Ω[B⁄A]`, the module of
  relative differentials.
* `f ∈ B^p` is `∃ g, f = g ^ p`.
* The general question (which conditions on `A`, `B` suffice) is open-ended and not formalized.
-/

namespace OMA.S_mo_81219

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (A : Type) [CommRing A], (p : A) = 0 →
      (∀ a : A, ∃ b : A, b ^ p = a) →
      ∀ (σ : Type) (f : MvPolynomial σ A),
        KaehlerDifferential.D A (MvPolynomial σ A) f = 0 →
        ∃ g : MvPolynomial σ A, f = g ^ p := by
  sorry

end OMA.S_mo_81219
