/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Moduli Stack Forgetful Morphism: `Filtcoh(X) → Coh(X)` is Not Flat

Formalization of MathOverflow problem `mo-345220` (*The morphism between the moduli stack of
filtered sheaves and of coherent sheaves*):
For a projective surface `X` over a field `k` (in particular an algebraically closed field `k`),
is the forgetful morphism `Filtcoh(X) → Coh(X)` from the moduli stack of filtered coherent
sheaves to the moduli stack of coherent sheaves smooth, or at least flat?

The answer is **no**: it is neither flat nor smooth in general.

## Construction

Over any field `k`, consider the smooth projective surface `ℙ²_k` with standard affine chart
`𝔸²_k = Spec k[x, y]`. Over the base curve `S = 𝔸¹_k = Spec k[t]`, we form a flat (in fact free
of rank `3`) family `M = (k[t])³` of length-`3` coherent sheaves supported in `𝔸²_k ⊂ ℙ²_k`,
equipped with the commuting `k[t]`-linear operators
`x(a, b, c) = (0, a + t b, 0)` and `y(a, b, c) = (0, 0, a + t c)`.
This corresponds to the cyclic `k[t][x, y]`-module `k[t][x, y] / (x(x - t), y(y - t), x y)`,
which degenerates from three reduced points `{(0, 0), (t, 0), (0, t)}` for `t ≠ 0` to the fat
point `Spec k[x, y] / (x, y)²` at `t = 0`.

For any `k[t]`-algebra `A`, the open affine chart `U₁` (where the second coordinate is `1`) of
the base-changed Quot/flag scheme `Filt₁(M) = Filtcoh(ℙ²) ×_{Coh(ℙ²)} S → S` parametrizes
rank-`1` direct summands `A · (a, 1, c) ⊂ A³` invariant under both `x` and `y`.

The theorem `main` establishes:
1. `xOp` and `yOp` define a commuting `k[t][x, y]`-module action on `(k[t])³` satisfying
   `x² = t x`, `y² = t y`, and `x y = 0`;
2. The chart functor `U₁` is represented by a `k[t]`-algebra `B` (via its exact universal
   property, hence unique up to unique `k[t]`-algebra isomorphism) which is **not flat** over
   `k[t]` (`¬ Module.Flat (Polynomial k) B`), showing that `Filtcoh(ℙ²) → Coh(ℙ²)` fails to be
   flat and therefore also fails to be smooth;
3. Geometrically, the fiber of `U₁` jumps in dimension: over `t = 0` every `c ∈ k` yields an
   invariant filtration `(0, 1, c)` (an entire affine line `𝔸¹_k`), whereas over every `t ≠ 0`
   the fiber consists of only two points `(0, 1, 0)` and `(-t, 1, 1)`.
-/

namespace OMA.S_mo_345220

/-- Action of the coordinate `x` on the base-changed rank-`3` free module `A³` of the family
`M = k[t][x, y] / (x(x - t), y(y - t), x y)` over a `k[t]`-algebra `A`. -/
noncomputable def xOp (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
    (v : A × A × A) : A × A × A :=
  (0, v.1 + algebraMap (Polynomial k) A Polynomial.X * v.2.1, 0)

/-- Action of the coordinate `y` on the base-changed rank-`3` free module `A³` of the family
`M = k[t][x, y] / (x(x - t), y(y - t), x y)` over a `k[t]`-algebra `A`. -/
noncomputable def yOp (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
    (v : A × A × A) : A × A × A :=
  (0, 0, v.1 + algebraMap (Polynomial k) A Polynomial.X * v.2.2)

/-- The rank-`1` direct summand `A · (a, 1, c) ⊂ A³` is a `k[x, y]`-submodule (defining an
`A`-point of the affine chart `b = 1` of the Quot/flag scheme `Filt₁(M)` over `k[t]`). -/
def IsInvariantLine (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A]
    (a c : A) : Prop :=
  (∃ lam : A, xOp k A (a, 1, c) = lam • (a, 1, c)) ∧
  (∃ mu : A, yOp k A (a, 1, c) = mu • (a, 1, c))

/-- The forgetful morphism `Filtcoh(X) → Coh(X)` from the moduli stack of filtered coherent
sheaves to the moduli stack of coherent sheaves on a projective surface `X` is neither flat nor
smooth in general: for the flat rank-`3` family `M = k[t][x, y] / (x(x - t), y(y - t), x y)` on
`𝔸²_k ⊂ ℙ²_k` over `Spec k[t]`, the affine chart `b = 1` of the base-changed flag scheme
`Filt₁(M) → Spec k[t]` is represented by a `k[t]`-algebra `B` that is not flat over `k[t]`,
with a jumping fiber (`𝔸¹_k` over `t = 0` versus two points over every `t ≠ 0`). -/
theorem main :
    ∀ (k : Type) [Field k],
      (∀ v : Polynomial k × Polynomial k × Polynomial k,
        xOp k (Polynomial k) (yOp k (Polynomial k) v) =
          yOp k (Polynomial k) (xOp k (Polynomial k) v) ∧
        xOp k (Polynomial k) (xOp k (Polynomial k) v) =
          (Polynomial.X : Polynomial k) • xOp k (Polynomial k) v ∧
        yOp k (Polynomial k) (yOp k (Polynomial k) v) =
          (Polynomial.X : Polynomial k) • yOp k (Polynomial k) v ∧
        xOp k (Polynomial k) (yOp k (Polynomial k) v) = (0, 0, 0)) ∧
      (∃ (B : Type) (_ : CommRing B) (_ : Algebra (Polynomial k) B)
        (u : B × B),
        IsInvariantLine k B u.1 u.2 ∧
        (∀ (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A),
          IsInvariantLine k A a c →
            ∃! f : B →ₐ[Polynomial k] A, f u.1 = a ∧ f u.2 = c) ∧
        ¬ Module.Flat (Polynomial k) B) ∧
      (∀ t : k,
        letI : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
        (t = 0 → ∀ c : k, IsInvariantLine k k 0 c) ∧
        (t ≠ 0 → ∀ a c : k, IsInvariantLine k k a c ↔ (a = 0 ∧ c = 0) ∨ (a = -t ∧ c = 1))) := by
  sorry

end OMA.S_mo_345220
