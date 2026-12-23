import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Real.Basic

/-!
# Torsion-free Cartan connections

Source: https://mathoverflow.net/questions/397360

As discussed in the answer and its comments, the torsion of an affine (Koszul) connection `∇`
is `T(X, Y) = ∇_X Y - ∇_Y X - [X, Y]`, which is skew-symmetric and `A`-bilinear (tensorial),
and acts as the obstruction to finding commuting frames / coordinates in which the connection
symbols vanish at a point:
1. For any Koszul connection `∇` on a module `V` of derivations/vector fields over a
   commutative ring `A`, the torsion `T(X, Y) = ∇_X Y - ∇_Y X - [X, Y]` is skew-symmetric and
   `A`-bilinear in both arguments.
2. Whenever `∇_X Y = 0` and `∇_Y X = 0`, we have `[X, Y] = -T(X, Y)`; in particular, if
   `[X, Y] = 0` (coordinate vector fields) and `∇_X Y = ∇_Y X = 0`, then `T(X, Y) = 0`.
3. Conversely, for any Christoffel symbols `Γ : Fin n → Fin n → Fin n → ℝ` at a point,
   symmetry `Γ i j k = Γ j i k` (vanishing torsion `Γ i j k - Γ j i k = 0`) is equivalent to
   the existence of a symmetric quadratic coordinate change `Q : Fin n → Fin n → Fin n → ℝ`
   (`Q i j k = Q j i k`) satisfying `Γ i j k - Q i j k = 0`.
-/

namespace OMA.S_mo_397360

/-- Algebraic axioms for a Koszul connection `nabla` on a module `V` of vector fields over a
commutative ring `A`, with action `act : V → A → A` and skew-symmetric Lie bracket `br`. -/
structure KoszulConnection (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] where
  act : V → A → A
  br : V → V → V
  nabla : V → V → V
  br_antisymm : ∀ X Y, br X Y = -br Y X
  br_smul_right : ∀ (f : A) X Y, br X (f • Y) = act X f • Y + f • br X Y
  nabla_smul_left : ∀ (f : A) X Y, nabla (f • X) Y = f • nabla X Y
  nabla_smul_right : ∀ (f : A) X Y, nabla X (f • Y) = act X f • Y + f • nabla X Y

/-- The torsion tensor `T(X, Y) = ∇_X Y - ∇_Y X - [X, Y]` of a Koszul connection. -/
def torsion {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (K : KoszulConnection A V) (X Y : V) : V :=
  K.nabla X Y - K.nabla Y X - K.br X Y

/-- Torsion of a Koszul connection is skew-symmetric and `A`-bilinear, satisfies
`[X, Y] = -T(X, Y)` whenever `∇_X Y = ∇_Y X = 0`, vanishes on commuting frames with
vanishing connection symbols, and at a point vanishing torsion (`Γ i j k = Γ j i k`) is
equivalent to killing `Γ` by a symmetric quadratic coordinate change. -/
theorem main :
    (∀ (A V : Type) [CommRing A] [AddCommGroup V] [Module A V] (K : KoszulConnection A V),
      (∀ X Y, torsion K X Y = -torsion K Y X) ∧
      (∀ (f : A) X Y, torsion K (f • X) Y = f • torsion K X Y) ∧
      (∀ (f : A) X Y, torsion K X (f • Y) = f • torsion K X Y) ∧
      (∀ X Y, K.nabla X Y = 0 → K.nabla Y X = 0 → K.br X Y = -torsion K X Y) ∧
      (∀ X Y, K.br X Y = 0 → K.nabla X Y = 0 → K.nabla Y X = 0 → torsion K X Y = 0)) ∧
    (∀ (n : ℕ) (Γ : Fin n → Fin n → Fin n → ℝ),
      (∀ i j k, Γ i j k - Γ j i k = 0) ↔
      ∃ Q : Fin n → Fin n → Fin n → ℝ,
        (∀ i j k, Q i j k = Q j i k) ∧ ∀ i j k, Γ i j k - Q i j k = 0) := by
  sorry

end OMA.S_mo_397360
