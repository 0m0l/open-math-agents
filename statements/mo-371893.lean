/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# Spherical Space Form Conjecture: Free Linear Actions, Quaternions, and Conjugacy (`mo-371893`)

The spherical space form conjecture (proved by Perelman via Geometrization) states that every
free smooth action of a finite group `G` on `S^3` is conjugate to a free orthogonal action in
`SO(4)`. By Moise's theorem, every free topological action on `S^3` is smoothable and hence
also linearizable; by contrast, non-free topological actions can be wild (Bing 1952) and
fail to be topologically conjugate to any orthogonal action.

We formalize three core structural theorems underlying the conjecture:
1. **Unique central involution obstruction**: in any free additive group action on a
   nontrivial abelian group `V` (such as `ℝ^4` for a linear action on `S^3`), every
   involution acts as `-id`, there is at most one involution, and any involution is central —
   ruling out `ℤ/2 × ℤ/2` and all dihedral groups `D_{2n}` (`n ≥ 2`).
2. **Quaternion model `Sp(1) ⊂ SO(4)`**: over any strictly ordered commutative ring `K`
   (such as `ℝ`), Hamilton quaternion multiplication `quatMul` on `K^4` is associative,
   preserves the Euclidean four-square norm `quatNorm` (orthogonality on `S^3`), acts freely
   by left multiplication for `q ≠ 1`, and has `(-1, 0, 0, 0)` as its unique involution.
3. **Conjugacy invariance of fixed-point sets and complements**: any bijection `φ` conjugating
   `g` to `h = φ ∘ g ∘ φ⁻¹` induces bijections `Fix(g) ≃ Fix(h)` and
   `(X \ Fix(g)) ≃ (X \ Fix(h))` and preserves freeness, explaining why wild topological
   involutions (whose fixed-point complements are non-tame) cannot be conjugate to orthogonal
   involutions.
-/

namespace OMA.S_mo_371893

/-- Hamilton quaternion multiplication on `K^4`. -/
def quatMul {K : Type} [CommRing K] (p q : K × K × K × K) : K × K × K × K :=
  (p.1 * q.1 - p.2.1 * q.2.1 - p.2.2.1 * q.2.2.1 - p.2.2.2 * q.2.2.2,
   p.1 * q.2.1 + p.2.1 * q.1 + p.2.2.1 * q.2.2.2 - p.2.2.2 * q.2.2.1,
   p.1 * q.2.2.1 - p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1,
   p.1 * q.2.2.2 + p.2.1 * q.2.2.1 - p.2.2.1 * q.2.1 + p.2.2.2 * q.1)

/-- Euclidean four-square norm on `K^4`. -/
def quatNorm {K : Type} [CommRing K] (p : K × K × K × K) : K :=
  p.1 * p.1 + p.2.1 * p.2.1 + p.2.2.1 * p.2.2.1 + p.2.2.2 * p.2.2.2

/-- Spherical space form structural theorems: unique central involution in free linear actions,
free orthogonal left-action of quaternions on `S^3`, and conjugacy invariance of fixed-point
sets and complements. -/
theorem main :
    (∀ (G : Type) [Group G] (V : Type) [AddCommGroup V]
       (act : G → V → V)
       (_h1 : ∀ v, act 1 v = v)
       (_hmul : ∀ g h v, act (g * h) v = act g (act h v))
       (_hadd : ∀ g v w, act g (v + w) = act g v + act g w)
       (_hfree : ∀ g v, act g v = v → g = 1 ∨ v = 0)
       (_hV : ∃ v : V, v ≠ 0),
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v) ∧
       (∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂) ∧
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ h : G, h * g * h⁻¹ = g)) ∧
    (∀ (K : Type) [CommRing K] [LinearOrder K] [IsStrictOrderedRing K],
       (∀ p q r : K × K × K × K, quatMul (quatMul p q) r = quatMul p (quatMul q r)) ∧
       (∀ p q : K × K × K × K, quatNorm (quatMul p q) = quatNorm p * quatNorm q) ∧
       (∀ q x : K × K × K × K, quatMul q x = x →
         q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0)) ∧
       (∀ q : K × K × K × K, quatMul q q = (1, 0, 0, 0) →
         q ≠ (1, 0, 0, 0) → q = (-1, 0, 0, 0))) ∧
    (∀ (X : Type) (φ φ_inv g : X → X)
       (_hleft : ∀ x, φ_inv (φ x) = x)
       (_hright : ∀ y, φ (φ_inv y) = y),
       let h : X → X := fun y => φ (g (φ_inv y))
       (∀ x, h (φ x) = φ x ↔ g x = x) ∧
       ((∀ x, g x ≠ x) ↔ (∀ y, h y ≠ y)) ∧
       (∀ y, h y ≠ y → g (φ_inv y) ≠ φ_inv y)) := by
  sorry

end OMA.S_mo_371893
