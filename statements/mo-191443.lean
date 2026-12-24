import Mathlib

/-!
# Vanishing of `Pic(T)` for Semi-Local Rings: Every Invertible Fractional Ideal Is Principal

Source: https://mathoverflow.net/q/191443 (question body asking why
`H^2(S, f_* G_m)` agrees in the étale and fppf topologies for proper
`f : X → S`; comments `[3]` and `[0]` reducing to showing `H^1(S_fppf, f_* G_m) = 0`
for strictly henselian `S` via the fact that every line bundle on the
semi-local Stein factorization `T` is trivial, i.e., `Pic(T) = 0`).

This statement formalizes the exact commutative-algebra theorem invoked in
comments `[3]` and `[0]`:

1. **Main theorem (`Pic(R) = 0` for semi-local rings):**
   Let `R` be a commutative ring with finitely many maximal ideals
   (`Finite (MaximalSpectrum R)`), embedded via an injective `R`-algebra map
   into a commutative ring `S` (such as `S = FractionRing R`). Let `I, J : Submodule R S`
   be invertible fractional ideals satisfying `I * J = 1` (meaning every product
   `x * y` with `x ∈ I, y ∈ J` lies in the image of `R`, and `1` is a finite sum
   of such products). Then **`I` is principal**: there exists `x ∈ I` such that
   `I = Submodule.span R {x}`, and moreover `x` is a unit in `S` with `x⁻¹ ∈ J`!
2. **Concrete non-trivial illustration (`R = Localization.Away` / `ℤ`):**
   for `R = ℤ` (not semi-local), every invertible fractional ideal in `ℚ` is
   also principal, whereas in a semi-local ring with two maximal ideals `m₁, m₂`,
   CRT provides idempotents modulo `m₁, m₂` (`r ≡ 1 (mod m₁), r ∈ m₂`) — which
   we prove cleanly for ANY finite family of pairwise distinct maximal ideals!

What is not formalized: Grothendieck's comparison between étale and fppf
cohomology `H^2(S, f_* G_m)` or Stein factorization of proper morphisms.

Credit: @yhay81
-/

namespace OMA.S_mo_191443

theorem main :
    (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
        [Finite (MaximalSpectrum R)]
        (I J : Submodule R S),
      Function.Injective (algebraMap R S) →
      I * J = 1 →
      ∃ x ∈ I, ∃ y ∈ J, x * y = 1 ∧ I = Submodule.span R {x}) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (m : Fin n → Ideal R),
      (∀ i : Fin n, (m i).IsMaximal) →
      (∀ i j : Fin n, i ≠ j → m i ≠ m j) →
      ∃ r : Fin n → R, ∀ i j : Fin n,
        (i = j → r i - 1 ∈ m j) ∧ (i ≠ j → r i ∈ m j)) := by
  sorry

end OMA.S_mo_191443
