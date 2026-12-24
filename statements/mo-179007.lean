import Mathlib.Logic.Equiv.Defs

/-!
# Non-Finitely Based Pseudovariety Defined by Isbell's Identities
Source: https://mathoverflow.net/questions/179007/non-finitely-based-varieties-and-pseudovarieties

Formalization answering MathOverflow #179007 (*Non-finitely based varieties and pseudovarieties*):
Isbell (1970) proved that the variety of semigroups defined by
  `B = {(x^p y^p)^2 = (y^p x^p)^2 : p prime}`
is non-finitely based. We prove that the **pseudovariety of finite semigroups** defined by `B`
is also **non-finitely based** in Reiterman's full sense of finite sets of pseudoidentities
(implicit operations on finite semigroups):
- We formalize finite nonempty semigroups (`FinSemigroup`), semigroup homomorphisms
  (`SemigroupHom`), positive powers (`powPos`, `pow`), Isbell's identities (`SatisfiesIsbellAt`,
  `InIsbellPseudovariety`), Reiterman implicit operations (`ImplicitOp`), and pseudoidentities
  (`Pseudoidentity`, `SatisfiesPseudo`, `IsFinitelyBased`).
- Main result (Affirmative answer):
  1. `InIsbellPseudovariety` is not finitely based by any finite list of Reiterman pseudoidentities.
  2. For every prime `p`, there exists a finite semigroup failing Isbell's `p`-th identity while
     satisfying Isbell's `q`-th identity for all primes `q ≠ p`.
-/

namespace OMA.S_mo_179007

/-- A finite nonempty semigroup with carrier `Fin n`. -/
structure FinSemigroup where
  n : Nat
  nonempty : 0 < n
  mul : Fin n → Fin n → Fin n
  mul_assoc : ∀ a b c : Fin n, mul (mul a b) c = mul a (mul b c)

/-- A semigroup homomorphism between finite semigroups. -/
structure SemigroupHom (S T : FinSemigroup) where
  toFun : Fin S.n → Fin T.n
  map_mul : ∀ a b : Fin S.n, toFun (S.mul a b) = T.mul (toFun a) (toFun b)

/-- Positive semigroup power `x^(m + 1)` (`powPos S x 0 = x`, `powPos S x (m + 1) = powPos S x m * x`). -/
def powPos (S : FinSemigroup) (x : Fin S.n) : Nat → Fin S.n
  | 0 => x
  | m + 1 => S.mul (powPos S x m) x

/-- Semigroup power `x^p` for `p ≥ 1` (with `pow S x 0 = x`). -/
def pow (S : FinSemigroup) (x : Fin S.n) (p : Nat) : Fin S.n :=
  powPos S x (p - 1)

/-- Primality of a natural number. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Satisfaction of Isbell's `p`-th identity `(x^p y^p)^2 = (y^p x^p)^2` in `S`. -/
def SatisfiesIsbellAt (S : FinSemigroup) (p : Nat) : Prop :=
  ∀ x y : Fin S.n,
    let xy := S.mul (pow S x p) (pow S y p)
    let yx := S.mul (pow S y p) (pow S x p)
    S.mul xy xy = S.mul yx yx

/-- Membership of a finite semigroup `S` in the pseudovariety defined by Isbell's identities `B`. -/
def InIsbellPseudovariety (S : FinSemigroup) : Prop :=
  ∀ p : Nat, IsPrime p → SatisfiesIsbellAt S p

/-- A `k`-ary Reiterman implicit operation on finite semigroups. -/
structure ImplicitOp (k : Nat) where
  eval : (S : FinSemigroup) → (Fin k → Fin S.n) → Fin S.n
  natural : ∀ {S T : FinSemigroup} (φ : SemigroupHom S T) (a : Fin k → Fin S.n),
    φ.toFun (eval S a) = eval T (fun i => φ.toFun (a i))

/-- A pseudoidentity `lhs = rhs` of finite arity over finite semigroups. -/
structure Pseudoidentity where
  arity : Nat
  lhs : ImplicitOp arity
  rhs : ImplicitOp arity

/-- Satisfaction of a pseudoidentity in a finite semigroup `S`. -/
def SatisfiesPseudo (S : FinSemigroup) (e : Pseudoidentity) : Prop :=
  ∀ a : Fin e.arity → Fin S.n, e.lhs.eval S a = e.rhs.eval S a

/-- A class `V` of finite semigroups is finitely based if it is defined by a finite list
    of Reiterman pseudoidentities. -/
def IsFinitelyBased (V : FinSemigroup → Prop) : Prop :=
  ∃ E : List Pseudoidentity, ∀ S : FinSemigroup, V S ↔ ∀ e ∈ E, SatisfiesPseudo S e

/-- Main theorem answering MathOverflow #179007 affirmatively:
    1. The pseudovariety defined by Isbell's identities `B` is not finitely based.
    2. Every prime `p` is separated from all other primes `q ≠ p` by a finite semigroup. -/
theorem main :
    (¬ IsFinitelyBased InIsbellPseudovariety) ∧
    (∀ p : Nat, IsPrime p →
      ∃ S : FinSemigroup, ¬ SatisfiesIsbellAt S p ∧
        ∀ q : Nat, IsPrime q → q ≠ p → SatisfiesIsbellAt S q) := by
  sorry

end OMA.S_mo_179007
