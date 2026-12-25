import Mathlib

/-!
# Milnor `K_2` Steinberg Symbol Identities Underlying Beilinson's Conjecture

Source: https://mathoverflow.net/questions/36870 (question body discussing
Beilinson's conjecture relating the regulator map on `K_2` of curves to
special values of `L`-functions, as in Dokchitser-de Jeu-Zagier).

This statement formalizes four exact algebraic pillars of the Milnor `K_2(K)`
Steinberg symbol `{·, ·} : Kˣ → Kˣ → A` (for any field `K` and abelian group
`A`, determined by bimultiplicativity and the Steinberg relation `{u, 1 - u} = 0`
for `u ≠ 0, 1`):

1. **The fundamental identity `{u, -u} = 0`:**
   for every unit `u : Kˣ`, `sym u (-u) = 0` (via `-u = (1 - u) * (1 - u⁻¹)⁻¹`
   when `u ≠ 1`, and bimultiplicativity when `u = 1`).
2. **Skew-symmetry `{u, v} = -{v, u}`:**
   for all units `u, v : Kˣ`, `sym u v + sym v u = 0` (expanding
   `sym (u * v) (-(u * v)) = 0`).
3. **2-torsion identities `2 • {u, u} = 0`, `2 • {u, -1} = 0`, and `2 • {-1, -1} = 0`:**
   every diagonal symbol `{u, u}` and every symbol `{u, -1}` is killed by `2`
   (and `{u, u} = {u, -1}`!).
4. **Hyperelliptic curve norm factorization:**
   over any commutative ring `R`, if `a ^ 2 - f * b ^ 2 = c` and `y ^ 2 = f * b ^ 2`,
   then `(a - y) * (a + y) = c` (producing `K_2` elements from rational points
   on hyperelliptic curves as in Dokchitser-de Jeu-Zagier!).

What is not formalized: Beilinson regulators, higher Chow groups, or `p`-adic
Beilinson conjectures (Colmez).

Credit: @yhay81
-/

namespace OMA.S_mo_36870

theorem main :
    (∀ (K A : Type) [Field K] [AddCommGroup A] (sym : Kˣ → Kˣ → A),
      (∀ u₁ u₂ v : Kˣ, sym (u₁ * u₂) v = sym u₁ v + sym u₂ v) →
      (∀ u v₁ v₂ : Kˣ, sym u (v₁ * v₂) = sym u v₁ + sym u v₂) →
      (∀ (u v : Kˣ), (u : K) + (v : K) = 1 → sym u v = 0) →
      (∀ u : Kˣ, sym u (-u) = 0) ∧
      (∀ u v : Kˣ, sym u v + sym v u = 0) ∧
      (∀ u : Kˣ, sym u u = sym u (-1) ∧ 2 • sym u u = 0 ∧ 2 • sym u (-1) = 0) ∧
      (2 • sym (-1) (-1) = 0)) ∧
    (∀ (R : Type) [CommRing R] (a b c f y : R),
      a ^ 2 - f * b ^ 2 = c → y ^ 2 = f * b ^ 2 →
      (a - y) * (a + y) = c) := by
  sorry

end OMA.S_mo_36870
