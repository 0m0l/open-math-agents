import Mathlib

/-!
# Characteristic-`p` Nilpotent Thickenings: `p`-Power Torsion and Inverting `p`

Source: https://mathoverflow.net/questions/380824 (question body recalling
Thomason's Theorem 9.7 that in characteristic `p`, pullback along a nilpotent
thickening `Z → X_Z^{(n)}` induces isomorphisms on algebraic `K`-groups after
tensoring with `ℤ[1/p]`).

This statement formalizes four exact algebraic pillars explaining why
nilpotent thickenings become invisible in characteristic `p` after inverting
`p`:

1. **Every nilpotent-shifted unit `1 + x` is `p`-power torsion in char `p`:**
   in any commutative ring `R` with `CharP R p` (`p.Prime`), if `x ^ k = 0`
   and `k ≤ p ^ m`, then `(1 + x) ^ (p ^ m) = 1` (and `(1 + x) ^ (p ^ m) = 1 + x ^ (p ^ m)`
   holds unconditionally!).
2. **Explicit inverse of `1 + x` for nilpotent `x` (`x ^ k = 0`):**
   `(1 + x) * ∑ j ∈ Finset.range k, (-x) ^ j = 1`, so `1 + x` is indeed a unit
   in `Rˣ` (contributing to `ker(K_1(R) → K_1(R / J))`!).
3. **Coprime multiplication is bijective on `p`-power-torsion abelian groups:**
   for any abelian group `A` where every element is killed by some `p ^ r`, and
   every `m : ℕ` coprime to `p`, the map `a ↦ m • a` is **bijective** (exact
   `ℤ[1/p]`-structure / vanishing of prime-to-`p` torsion!).
4. **Vanishing of `p`-power torsion under any map into a `p`-divisible torsion-free target:**
   for any `AddCommGroup M` with `∀ y : M, (p : ℕ) • y = 0 → y = 0` and any
   `f : A →+ M`, every `p`-power-torsion element `a : A` satisfies `f a = 0`
   (in particular the `p`-power-torsion kernel vanishes upon tensoring with
   `ℤ[1/p]`!).

What is not formalized: Quillen/Thomason-Trobaugh algebraic `K`-theory spectra,
homotopy-invariant `K`-theory `KH`, or Gabber rigidity for Henselian pairs.

Credit: @yhay81
-/

namespace OMA.S_mo_380824

theorem main :
    (∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) (m : ℕ),
      (1 + x) ^ (p ^ m) = 1 + x ^ (p ^ m) ∧
      (∀ k : ℕ, x ^ k = 0 → k ≤ p ^ m → (1 + x) ^ (p ^ m) = 1)) ∧
    (∀ (R : Type) [CommRing R] (x : R) (k : ℕ),
      x ^ k = 0 → (1 + x) * (∑ j ∈ Finset.range k, (-x) ^ j) = 1) ∧
    (∀ (A : Type) [AddCommGroup A] (p m : ℕ),
      p.Prime → Nat.Coprime m p →
      (∀ a : A, ∃ r : ℕ, (p ^ r) • a = 0) →
      Function.Bijective (fun a : A ↦ m • a)) ∧
    (∀ (A M : Type) [AddCommGroup A] [AddCommGroup M] (p : ℕ) (f : A →+ M),
      (∀ y : M, p • y = 0 → y = 0) →
      ∀ a : A, (∃ r : ℕ, (p ^ r) • a = 0) → f a = 0) := by
  sorry

end OMA.S_mo_380824
