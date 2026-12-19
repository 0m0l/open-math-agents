/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `mo-376499`: Possible cardinalities of spherical tiling

Consider tilings of the `n`-dimensional unit sphere `S^n subset R^{n+1}` by `N` isometric tiles
strictly contained inside the right-angled spherical `n`-simplex (the positive orthant
`{x in S^n | forall i, x_i >= 0}`).

This file formalizes:
1. For every dimension `n >= 1` and every integer `m >= 5`, there exists an isometric tiling of `S^n`
   by `2^(n - 1) * m` tiles strictly contained inside the right-angled `n`-simplex (with non-empty
   interior, full spherical covering, and pairwise disjoint interiors).
2. In particular, for `n = 4`, every multiple `8 * m` (`m >= 5`) is an achievable tiling
   cardinality.
3. Consequently, for every `n >= 1` and every bound `B`, there exists a prime `p > B` dividing
   the number of tiles `N` of an isometric tiling of `S^n` strictly inside the right-angled
   `n`-simplex, refuting any upper bound on the highest prime divisor (such as one from the Jordan
   number of `SO(n)`).
-/

namespace OMA.S_mo_376499

/-- A point on the unit `n`-sphere `S^n subset R^{n+1}`. -/
def SpherePoint (n : Nat) : Type :=
  {x : Fin (n + 1) → Real // (Finset.univ.sum fun i => (x i) ^ 2) = 1}

/-- The right-angled spherical `n`-simplex (the positive orthant of `S^n`). -/
def RightAngledSimplex (n : Nat) (x : SpherePoint n) : Prop :=
  ∀ i : Fin (n + 1), 0 ≤ x.1 i

/-- A bijective inner-product-preserving isometry of `S^n` (action of `O(n + 1)`). -/
def IsSphereIsometry (n : Nat) (g : SpherePoint n → SpherePoint n) : Prop :=
  Function.Bijective g ∧
  ∀ x y : SpherePoint n,
    (Finset.univ.sum fun i => (g x).1 i * (g y).1 i) =
      Finset.univ.sum fun i => x.1 i * y.1 i

/-- A tile `(T, T_int)` with non-empty interior `T_int subset T` strictly contained inside the
right-angled spherical `n`-simplex. -/
def IsStrictSubSimplexTile (n : Nat) (T T_int : SpherePoint n → Prop) : Prop :=
  (∀ x, T_int x → T x) ∧
  (∃ x, T_int x) ∧
  (∀ x, T x → RightAngledSimplex n x) ∧
  (∃ x, RightAngledSimplex n x ∧ ¬ T x)

/-- `S^n` admits a tiling by `N` isometric copies of a tile strictly contained inside the
right-angled `n`-simplex, covering `S^n` with pairwise disjoint interiors. -/
def HasIsometricTiling (n N : Nat) : Prop :=
  ∃ (T T_int : SpherePoint n → Prop) (g : Fin N → SpherePoint n → SpherePoint n),
    IsStrictSubSimplexTile n T T_int ∧
    (∀ k : Fin N, IsSphereIsometry n (g k)) ∧
    (∀ x : SpherePoint n, ∃ k : Fin N, ∃ y : SpherePoint n, T y ∧ g k y = x) ∧
    (∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → ∀ y₁ y₂ : SpherePoint n,
      T_int y₁ → T_int y₂ → g k₁ y₁ ≠ g k₂ y₂)

/--
For every `n >= 1`, the set of achievable cardinalities of isometric tilings of `S^n` by tiles
strictly contained inside the right-angled `n`-simplex contains `2^(n - 1) * m` for all `m >= 5`
(in particular `8 * m` for `n = 4`), and admits arbitrarily large prime divisors.
-/
theorem main :
    (∀ n m : Nat, 1 ≤ n → 5 ≤ m → HasIsometricTiling n (2 ^ (n - 1) * m)) ∧
    (∀ m : Nat, 5 ≤ m → HasIsometricTiling 4 (8 * m)) ∧
    (∀ n B : Nat, 1 ≤ n → ∃ p N : Nat, Nat.Prime p ∧ B < p ∧ p ∣ N ∧ HasIsometricTiling n N) := by
  sorry

end OMA.S_mo_376499
