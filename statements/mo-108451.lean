import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A field of definition obstruction for the first Hurwitz triplet
https://mathoverflow.net/questions/108451

The question asks in particular in what sense the action of PSL(2,13)
on the noncongruence Hurwitz curve could be defined over Q(zeta_13).
In the usual sense of descent of a curve with its *specified* group action
this is impossible. Realizing a projective representation over a field
does not in general define the action on a curve over that field.

We use the function field description of a marked Hurwitz cover. Use
k = Qbar, K = k(X), and the ordered multiplicative integers with zero
as value group. The points of a smooth projective curve are its normalized
discrete valuations trivial on constants, with residue field k. The
signature (2,3,7) has a single branch fibre of index seven, i.e. a single
orbit of points with stabilizer of order seven. Take v over that branch
point, with the product of the order two and three branch generators
generating its inertia. The group has order 84(14-1) = 1092. We need no
other properties of PSL(2,13) or of the presentation of the curve.

Descent of the action requires semilinear lifts to the function field
commuting with each marked automorphism. We rule out even separate lifts
without any cocycle condition. This says nothing about descent with
Galois allowed to permute the automorphisms. We use a primitive 91st
root to specify both cyclotomic fields without a choice of embeddings.
-/
noncomputable section
namespace OMA.S_mo_108451

variable {G k K Γ : Type} [Group G] [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ]

def point (k : Type) [Field k] [Algebra k K] (v : Valuation K Γ) : Prop :=
  Function.Surjective v ∧
  (∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) ∧
  ∀ a : K, v a = 1 → ∃ c : k, v (a - algebraMap k K c) < 1

def stab (ρ : G →* (K ≃ₐ[k] K)) (v : Valuation K Γ) : Subgroup G where
  carrier := {g | ∀ a, v (ρ g a) = v a}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb t
    rw [map_mul, AlgEquiv.mul_apply, ha, hb]
  inv_mem' := by
    intro a ha t
    have e := ha (ρ a⁻¹ t)
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at e
    exact e.symm

def lifts [CharZero k] (ρ : G →* (K ≃ₐ[k] K)) (τ : k ≃ₐ[ℚ] k) : Prop :=
  ∃ σ : K ≃+* K, (∀ c : k, σ (algebraMap k K c) = algebraMap k K (τ c)) ∧
    ∀ g a, σ (ρ g a) = ρ g (σ a)

theorem main : ∀ {G k K Γ : Type} [Group G] [Finite G] [Field k] [CharZero k]
    [Normal ℚ k] [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ]
    (ρ : G →* (K ≃ₐ[k] K)), Function.Injective ρ → Nat.card G = 1092 →
    ∀ (x y : G), orderOf x = 2 → y^3 = 1 → orderOf (x*y) = 7 →
    ∀ v : Valuation K Γ, point k v → Nat.card (stab ρ v) = 7 → x*y ∈ stab ρ v →
    (∀ w : Valuation K Γ, point k w → Nat.card (stab ρ w) = 7 →
       ∃ h : G, ∀ a, w a = v (ρ h a)) →
    ∀ ζ : k, IsPrimitiveRoot ζ 91 →
      ∃ τ : k ≃ₐ[ℚ] k, τ (ζ^7) = ζ^7 ∧ ¬ lifts ρ τ := by
  sorry

end OMA.S_mo_108451
