import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic

/-!
# MathOverflow 183044: Pseudovarieties of Monoids

Posed by E W H Lee (October 9, 2014): is every subpseudovariety of the pseudovariety of finite
monoids defined by the identities `x h x y t y = x h y x t y` and `x h y t x y = x h y t y x`
finitely based?
-/

namespace OMA.S_mo_183044

/-- An `n`-ary implicit operation on finite monoids: an assignment of an `n`-ary operation on every
finite monoid commuting with every monoid homomorphism between finite monoids. -/
structure ImplicitOp (n : ℕ) where
  /-- Evaluation of the implicit operation on a finite monoid `M`. -/
  eval : (M : Type) → [Monoid M] → [Finite M] → (Fin n → M) → M
  /-- Naturality with respect to monoid homomorphisms between finite monoids. -/
  map_hom :
    ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N) (a : Fin n → M),
      f (eval M a) = eval N (f ∘ a)

/-- A pseudoidentity `u = v` for finite monoids: a pair of implicit operations of common arity. -/
structure Pseudoidentity where
  /-- Common arity of both sides of the pseudoidentity. -/
  arity : ℕ
  /-- Left-hand side implicit operation. -/
  lhs : ImplicitOp arity
  /-- Right-hand side implicit operation. -/
  rhs : ImplicitOp arity

/-- A finite monoid `M` satisfies a pseudoidentity `p` if its two sides agree on all tuples. -/
def Pseudoidentity.Holds (p : Pseudoidentity) (M : Type) [Monoid M] [Finite M] : Prop :=
  ∀ a : Fin p.arity → M, p.lhs.eval M a = p.rhs.eval M a

/-- A pseudovariety of finite monoids: a class of finite monoids containing the trivial monoid and
closed under submonoids (injective homomorphisms), homomorphic images (surjective homomorphisms),
and binary direct products. -/
structure MonoidPseudovariety where
  /-- Membership predicate on finite monoids. -/
  Mem : (M : Type) → [Monoid M] → [Finite M] → Prop
  /-- The trivial one-element monoid belongs to the pseudovariety. -/
  unit_mem : Mem Unit
  /-- Closure under finite submonoids (and isomorphisms). -/
  submonoid_mem :
    ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
      Function.Injective f → Mem N → Mem M
  /-- Closure under homomorphic images. -/
  quotient_mem :
    ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N] (f : M →* N),
      Function.Surjective f → Mem M → Mem N
  /-- Closure under binary direct products. -/
  prod_mem :
    ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N],
      Mem M → Mem N → Mem (M × N)

/-- A pseudovariety `W` of finite monoids is finitely based if it is axiomatized among all finite
monoids by a finite set of pseudoidentities. -/
def MonoidPseudovariety.IsFinitelyBased (W : MonoidPseudovariety) : Prop :=
  ∃ B : Finset Pseudoidentity,
    ∀ (M : Type) [Monoid M] [Finite M], W.Mem M ↔ ∀ p ∈ B, p.Holds M

/-- Every subpseudovariety of the pseudovariety of finite monoids defined by the identities
`x h x y t y = x h y x t y` and `x h y t x y = x h y t y x` is finitely based. -/
theorem main :
    ∀ (W : MonoidPseudovariety),
      (∀ (M : Type) [Monoid M] [Finite M], W.Mem M →
        (∀ x h y t : M, x * h * x * y * t * y = x * h * y * x * t * y) ∧
        (∀ x h y t : M, x * h * y * t * x * y = x * h * y * t * y * x)) →
      W.IsFinitelyBased := by
  sorry

end OMA.S_mo_183044
