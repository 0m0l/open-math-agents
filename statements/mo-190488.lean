import Mathlib

/-!
# A question on recursion and transfinite recursion in extensions of KP

Frode Alfson Bjørdal, https://mathoverflow.net/questions/190488.

Does Σₙ-KP prove both the Σₙ recursion scheme on sets and its transfinite
counterpart on the ordinals, with a Σₙ solution graph in each case?

The asker's final comment (https://mathoverflow.net/questions/190488#comment-475280)
says that it suffices for both to be consequences of Σₙ-KP. The earlier comment
points to Dorais's answer at https://mathoverflow.net/a/188230. Its recursion
equation gives the step the stage, the parameters, and the graph of the earlier
values on the least transitive superset of the stage. For ordinal stages that
superset is the ordinal itself, so the history is the graph on all smaller
ordinals. Stage arguments for both the step and the solution are restricted
to ordinals in that scheme, following Dorais's comment in the original thread.

The linked question explicitly includes Infinity, and the asker also confirms
that convention for Σₙ-KP at https://mathoverflow.net/questions/138284#comment-487925.
KP uses the full membership induction scheme, as in Barwise's Foundation and
as used to obtain a minimal failure in the linked answer. The underlying
language has only membership and equality, and the graph uses Kuratowski pairs.
All sets, including histories and ordinals, are interpreted inside the model.

The range starts at n = 1. The linked question asks for a strengthening of
Barwise's Definition by Σ Recursion, whose base level is Σ₁. Dorais's linked
answer defines the solution graph by an unbounded existential over attempts.
The hierarchy is presented in negation normal form and includes bounded
quantification at each level, as used in that answer.

Consequence is expressed by a single solution formula for each step formula,
valid in every model of the theory in which that step is total. Free parameter
variables range over arbitrary finite tuples, as in the linked equation.

Not stated here: the follow-up asking how the notions differ if the
equivalence fails. The final comment specifies the common consequence as
the question to settle.

Finite controls: using the size of the history as the step, checked that both
histories at each ordinal i from 0 through 6 contain exactly the pairs (j,j)
for j < i. At {2}, checked that the history on its transitive closure has three
pairs and the graph on its immediate members has only the pair (2,2).
-/

namespace OMA.S_mo_190488

universe u

/-- Formulas of pure set theory in negation normal form. A binder adds
variable zero and shifts the existing variables. -/
inductive Formula : ℕ → Type
  | eq {k : ℕ} (i j : Fin k) : Formula k
  | ne {k : ℕ} (i j : Fin k) : Formula k
  | mem {k : ℕ} (i j : Fin k) : Formula k
  | notMem {k : ℕ} (i j : Fin k) : Formula k
  | and {k : ℕ} (p q : Formula k) : Formula k
  | or {k : ℕ} (p q : Formula k) : Formula k
  | ball {k : ℕ} (i : Fin k) (p : Formula (k + 1)) : Formula k
  | bex {k : ℕ} (i : Fin k) (p : Formula (k + 1)) : Formula k
  | all {k : ℕ} (p : Formula (k + 1)) : Formula k
  | ex {k : ℕ} (p : Formula (k + 1)) : Formula k

def Formula.Realize {M : Type u} (E : M → M → Prop) :
    {k : ℕ} → Formula k → (Fin k → M) → Prop
  | _, .eq i j, a => a i = a j
  | _, .ne i j, a => a i ≠ a j
  | _, .mem i j, a => E (a i) (a j)
  | _, .notMem i j, a => ¬ E (a i) (a j)
  | _, .and p q, a => p.Realize E a ∧ q.Realize E a
  | _, .or p q, a => p.Realize E a ∨ q.Realize E a
  | _, .ball i p, a => ∀ x, E x (a i) → p.Realize E (Fin.cons x a)
  | _, .bex i p, a => ∃ x, E x (a i) ∧ p.Realize E (Fin.cons x a)
  | _, .all p, a => ∀ x, p.Realize E (Fin.cons x a)
  | _, .ex p, a => ∃ x, p.Realize E (Fin.cons x a)

/-- The polarity distinguishes Σ (true) from Π (false).
At level zero both polarities give the bounded formulas. -/
inductive HasComplexity : {k : ℕ} → ℕ → Bool → Formula k → Prop
  | eq {k n : ℕ} {s : Bool} (i j : Fin k) : HasComplexity n s (.eq i j)
  | ne {k n : ℕ} {s : Bool} (i j : Fin k) : HasComplexity n s (.ne i j)
  | mem {k n : ℕ} {s : Bool} (i j : Fin k) : HasComplexity n s (.mem i j)
  | notMem {k n : ℕ} {s : Bool} (i j : Fin k) : HasComplexity n s (.notMem i j)
  | and {k n : ℕ} {s : Bool} {p q : Formula k} :
      HasComplexity n s p → HasComplexity n s q → HasComplexity n s (.and p q)
  | or {k n : ℕ} {s : Bool} {p q : Formula k} :
      HasComplexity n s p → HasComplexity n s q → HasComplexity n s (.or p q)
  | ball {k n : ℕ} {s : Bool} (i : Fin k) {p : Formula (k + 1)} :
      HasComplexity n s p → HasComplexity n s (.ball i p)
  | bex {k n : ℕ} {s : Bool} (i : Fin k) {p : Formula (k + 1)} :
      HasComplexity n s p → HasComplexity n s (.bex i p)
  | all {k n : ℕ} {p : Formula (k + 1)} :
      HasComplexity (n + 1) false p → HasComplexity (n + 1) false (.all p)
  | ex {k n : ℕ} {p : Formula (k + 1)} :
      HasComplexity (n + 1) true p → HasComplexity (n + 1) true (.ex p)
  | lift {k n : ℕ} {s t : Bool} {p : Formula k} :
      HasComplexity n s p → HasComplexity (n + 1) t p

abbrev IsSigma {k : ℕ} (n : ℕ) (p : Formula k) : Prop :=
  HasComplexity n true p

section Model

variable {M : Type u} (E : M → M → Prop)

def IsEmptySet (a : M) : Prop :=
  ∀ x, ¬ E x a

def IsUnorderedPair (p x y : M) : Prop :=
  ∀ z, E z p ↔ z = x ∨ z = y

def IsOrderedPair (p x y : M) : Prop :=
  ∃ a b, IsUnorderedPair E a x x ∧ IsUnorderedPair E b x y ∧ IsUnorderedPair E p a b

def IsSuccessor (s a : M) : Prop :=
  ∀ x, E x s ↔ E x a ∨ x = a

def IsInductiveSet (a : M) : Prop :=
  (∃ z, E z a ∧ IsEmptySet E z) ∧
    ∀ x, E x a → ∃ s, E s a ∧ IsSuccessor E s x

structure IsSigmaKP (n : ℕ) : Prop where
  extensionality : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  emptySet : ∃ a, IsEmptySet E a
  pairing : ∀ a b, ∃ p, IsUnorderedPair E p a b
  unionSet : ∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y
  infinity : ∃ a, IsInductiveSet E a
  inductionSchema : ∀ (k : ℕ) (p : Formula (k + 1)) (a : Fin k → M),
    (∀ x, (∀ y, E y x → p.Realize E (Fin.cons y a)) → p.Realize E (Fin.cons x a)) →
      ∀ x, p.Realize E (Fin.cons x a)
  separationSchema : ∀ (k : ℕ) (p : Formula (k + 1)), IsSigma n p →
    ∀ (a : Fin k → M) (b : M), ∃ c, ∀ x, E x c ↔ E x b ∧ p.Realize E (Fin.cons x a)
  collectionSchema : ∀ (k : ℕ) (p : Formula (k + 2)), IsSigma n p →
    ∀ (a : Fin k → M) (b : M),
      (∀ x, E x b → ∃ y, p.Realize E (Fin.cons y (Fin.cons x a))) →
        ∃ c, ∀ x, E x b → ∃ y, E y c ∧ p.Realize E (Fin.cons y (Fin.cons x a))

def IsTransitiveSet (a : M) : Prop :=
  ∀ x, E x a → ∀ y, E y x → E y a

def IsOrdinal (a : M) : Prop :=
  IsTransitiveSet E a ∧ ∀ x, E x a → IsTransitiveSet E x

def IsSubset (a b : M) : Prop :=
  ∀ x, E x a → E x b

def IsTransitiveClosure (a d : M) : Prop :=
  IsSubset E a d ∧ IsTransitiveSet E d ∧
    ∀ b, IsSubset E a b → IsTransitiveSet E b → IsSubset E d b

def IsHistory (F : M → M → Prop) (d h : M) : Prop :=
  ∀ p, E p h ↔ ∃ x y, E x d ∧ F x y ∧ IsOrderedPair E p x y

inductive RecursionDomain
  | sets
  | ordinals

def IsStage : RecursionDomain → M → Prop
  | .sets, _ => True
  | .ordinals, y => IsOrdinal E y

def HistoryDomain : RecursionDomain → M → M → Prop
  | .sets, y, d => IsTransitiveClosure E y d
  | .ordinals, y, d => d = y

end Model

/-- The step takes parameters, a stage, and a history. The solution takes
parameters and a stage. In their valuations the output variable comes first. -/
def SupportsRecursion (n : ℕ) (domain : RecursionDomain) : Prop :=
  ∀ (k : ℕ) (G : Formula (k + 3)), IsSigma n G →
    ∃ F : Formula (k + 2), IsSigma n F ∧
      ∀ (M : Type u) (E : M → M → Prop), IsSigmaKP E n →
        (∀ (a : Fin k → M) y, IsStage E domain y → ∀ h,
          ∃! v, G.Realize E (Fin.cons v (Fin.cons h (Fin.cons y a)))) →
        ∀ (a : Fin k → M) y, IsStage E domain y →
          (∃! v, F.Realize E (Fin.cons v (Fin.cons y a))) ∧
          ∃ d h, HistoryDomain E domain y d ∧
            IsHistory E (fun x v => F.Realize E (Fin.cons v (Fin.cons x a))) d h ∧
            ∀ v, F.Realize E (Fin.cons v (Fin.cons y a)) ↔
              G.Realize E (Fin.cons v (Fin.cons h (Fin.cons y a)))

theorem main : ∀ n : ℕ, 1 ≤ n →
    SupportsRecursion.{u} n .sets ∧ SupportsRecursion.{u} n .ordinals := by
  sorry

end OMA.S_mo_190488
