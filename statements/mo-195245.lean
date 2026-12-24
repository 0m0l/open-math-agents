import Mathlib.Algebra.Group.Defs

/-!
# Connected sum of chiral manifolds

Source: https://mathoverflow.net/questions/195245

MathOverflow 195245 asks about the two connected sums `M # N` and `M # N̄` of two
closed, smooth, orientable, chiral manifolds `M, N` of the same dimension:
what methods distinguish them up to (unoriented) diffeomorphism, and whether
there exist chiral manifolds for which the two connected sums are accidentally
diffeomorphic.

We formalize the complete algebraic-topological picture in the commutative monoid
of oriented diffeomorphism classes with orientation-reversal involution `rev`:
1. Up to unoriented equivalence (`x = y ∨ x = rev y`), reversing both orientations
   recovers the same manifold, leaving at most the two sums `M # N` and `M # rev N`.
2. Signature criterion (for `4k`-manifolds, such as `ℂP²`): any additive
   orientation-reversing invariant `sig : S → ℤ` proves chirality whenever
   `sig M ≠ 0`, and separates `M # N` from `M # rev N` up to unoriented
   equivalence whenever `sig M ≠ 0` and `sig N ≠ 0`.
3. Cancellation dichotomy:
   - In any cancellative connected-sum monoid (such as oriented 3-manifolds by
     Milnor's unique prime decomposition, or homotopy spheres), `M # N` and
     `M # rev N` are never unoriented-equivalent for chiral `M, N`.
   - When cancellation fails (as under `S² × S²`-stabilization in dimension 4),
     accidental equivalence does occur: there exists an `OrientedManifoldMonoid`
     with chiral `M, N` such that `M # N` and `M # rev N` are equivalent.
4. Concrete 3-manifold lens spaces `L(p, q)` (`p ≥ 3`, `gcd(p, |q|) = 1`):
   `L(p, q)` is achiral (`L(p, q) ≅⁺ L(p, -q)`) if and only if
   `(q * q + 1) % p = 0`; in particular `L(3, 1)`, `L(5, 1)`, `L(7, 1)`, and
   `L(7, 2)` are chiral whereas `L(5, 2)` is achiral.
-/

namespace OMA.S_mo_195245

/-- Commutative monoid of oriented manifold classes under connected sum `csum`,
with unit `sphere` and orientation-reversal involution `rev`. -/
structure OrientedManifoldMonoid (S : Type) where
  csum : S → S → S
  sphere : S
  rev : S → S
  csum_assoc : ∀ x y z, csum (csum x y) z = csum x (csum y z)
  csum_comm : ∀ x y, csum x y = csum y x
  sphere_csum : ∀ x, csum sphere x = x
  rev_rev : ∀ x, rev (rev x) = x
  rev_sphere : rev sphere = sphere
  rev_csum : ∀ x y, rev (csum x y) = csum (rev x) (rev y)

/-- A manifold class `M` is chiral if it is not oriented-equivalent to its reverse. -/
def OrientedManifoldMonoid.IsChiral {S : Type} (O : OrientedManifoldMonoid S) (M : S) : Prop :=
  O.rev M ≠ M

/-- Unoriented equivalence: `x` is equivalent either to `y` or to `rev y`. -/
def OrientedManifoldMonoid.UnorientedEquiv {S : Type} (O : OrientedManifoldMonoid S)
    (x y : S) : Prop :=
  x = y ∨ x = O.rev y

/-- Oriented diffeomorphism criterion for 3-dimensional lens spaces `L(p, q₁)` and `L(p, q₂)`:
`q₁ ≡ q₂ (mod p)` or `q₁ * q₂ ≡ 1 (mod p)`. -/
def LensOrientedEquiv (p : ℕ) (q₁ q₂ : ℤ) : Prop :=
  (q₁ - q₂) % (p : ℤ) = 0 ∨ (q₁ * q₂ - 1) % (p : ℤ) = 0

theorem main :
    (∀ {S : Type} (O : OrientedManifoldMonoid S) (M N : S),
      O.UnorientedEquiv (O.csum (O.rev M) (O.rev N)) (O.csum M N) ∧
      O.UnorientedEquiv (O.csum (O.rev M) N) (O.csum M (O.rev N))) ∧
    (∀ {S : Type} (O : OrientedManifoldMonoid S) (sig : S → ℤ),
      (∀ x y, sig (O.csum x y) = sig x + sig y) →
      (∀ x, sig (O.rev x) = -sig x) →
        (∀ M, sig M ≠ 0 → O.IsChiral M) ∧
        (∀ M N, sig M ≠ 0 → sig N ≠ 0 →
          ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N)))) ∧
    (∀ {S : Type} (O : OrientedManifoldMonoid S),
      (∀ a b c, O.csum a b = O.csum a c → b = c) →
        ∀ M N, O.IsChiral M → O.IsChiral N →
          ¬ O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N))) ∧
    (∃ (S : Type) (O : OrientedManifoldMonoid S) (M N : S),
      O.IsChiral M ∧ O.IsChiral N ∧
      O.UnorientedEquiv (O.csum M N) (O.csum M (O.rev N))) ∧
    ((∀ (p : ℕ) (q : ℤ), 3 ≤ p → Nat.gcd p q.natAbs = 1 →
        (LensOrientedEquiv p q (-q) ↔ (q * q + 1) % (p : ℤ) = 0)) ∧
      ¬ LensOrientedEquiv 3 1 (-1) ∧
      ¬ LensOrientedEquiv 5 1 (-1) ∧
      LensOrientedEquiv 5 2 (-2) ∧
      ¬ LensOrientedEquiv 7 1 (-1) ∧
      ¬ LensOrientedEquiv 7 2 (-2)) := by
  sorry

end OMA.S_mo_195245
