import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.Data.List.OfFn

/-!
# A finite diagram test for a fixed set of sorts

Source: varkor, https://mathoverflow.net/questions/383070, including the
clarification about the syntactic definition in the comments.
Credit: @fallen-blossom
We use the definition with total operations, domains given by finite systems
of total equations, and weak equations between partial terms. See
https://ncatlab.org/nlab/show/essentially+algebraic+theory .
For the distinction between cartesian and essentially algebraic theories at
fixed sorts see Lucyshyn-Wright, Krenz and Parker, CT 2026,
https://ct2026.com/ct/abstracts/rory-lucyshyn-wright/ .

We give a criterion on a small finite-limit category C with distinguished
objects X indexed by S. Its models are left exact functors to sets, with
carriers obtained by evaluation at X. The test asks for a full concrete
embedding by natural operations with equational domains, with image closed
under local separation by finite diagrams. It quantifies over no system of
laws. In the singleton case X just picks one object. Sort names are labels,
so the criterion also works when different sorts have isomorphic carriers.
-/

namespace OMA.S_mo_383070

open CategoryTheory CategoryTheory.Limits

universe u

variable {S : Type u}

/-- Typed finitary operation symbols. -/
structure Ops (S : Type u) where
  sym : Type u
  ar : sym → ℕ
  input : (o : sym) → Fin (ar o) → S
  out : sym → S

/-- Terms in a fixed finite input context, using only the total symbols. -/
inductive Total (T : Ops S) {n : ℕ} (a : Fin n → S) : S → Type u
  | var (i : Fin n) : Total T a (a i)
  | app (o : T.sym) (t : ∀ i, Total T a (T.input o i)) : Total T a (T.out o)

structure Signature (S : Type u) where
  ops : Ops S
  tot : Ops S
  embed : tot.sym → ops.sym
  inj : Function.Injective embed
  arity : ∀ o, ops.ar (embed o) = tot.ar o
  source : ∀ o i, ops.input (embed o) i = tot.input o (Fin.cast (arity o) i)
  target : ∀ o, ops.out (embed o) = tot.out o
  dom : (o : ops.sym) → List (Σ s, Total tot (ops.input o) s × Total tot (ops.input o) s)
  full : ∀ o, dom (embed o) = []

variable {L : Signature S}

def Total.run {T : Ops S} {A : S → Type u}
    (f : ∀ o, (∀ i, A (T.input o i)) → A (T.out o))
    {n : ℕ} {a : Fin n → S} (x : ∀ i, A (a i)) :
    ∀ {s}, Total T a s → A s
  | _, .var i => x i
  | _, .app o t => f o (fun i => (t i).run f x)

/-- A structure before imposing laws. Graphs are single-valued and defined
precisely on the specified intersections of equalizers. -/
structure Alg (L : Signature S) where
  car : S → Type u
  total : ∀ o, (∀ i, car (L.tot.input o i)) → car (L.tot.out o)
  graph : ∀ o, (∀ i, car (L.ops.input o i)) → car (L.ops.out o) → Prop
  unique : ∀ o x y z, graph o x y → graph o x z → y = z
  exactDom : ∀ o x, (∃ y, graph o x y) ↔
    ∀ d ∈ L.dom o, d.2.1.run total x = d.2.2.run total x
  agrees : ∀ o x, graph (L.embed o)
    (fun i => (L.source o i).symm ▸ x (Fin.cast (L.arity o) i))
    ((L.target o).symm ▸ total o x)

/-- A guard is the canonical partial projection (a,b,c) ↦ c with domain a=b.
This is an admissible derived symbol with a total-equation domain. Its
value on that domain is fixed by the weak equation with the last projection.
It needs no extra sort, choice of interpretation or structure on a model. -/
inductive Term (L : Signature S) (V : S → Type u) : S → Type u
  | var {s} (v : V s) : Term L V s
  | app (o : L.ops.sym) (t : ∀ i, Term L V (L.ops.input o i)) :
      Term L V (L.ops.out o)
  | guard {s r} (a b : Term L V r) (t : Term L V s) : Term L V s

/-- Only the finitely many variables occurring in a term need values.
This permits arbitrary reservoirs of variable names even with empty sorts. -/
inductive Eval (A : Alg L) {V : S → Type u} (v : ∀ s, V s → Option (A.car s)) :
    ∀ {s}, Term L V s → A.car s → Prop
  | var {s} {i : V s} {x} (h : v s i = some x) : Eval A v (.var i) x
  | app {o} {t : ∀ i, Term L V (L.ops.input o i)} {x y}
      (args : ∀ i, Eval A v (t i) (x i)) (h : A.graph o x y) : Eval A v (.app o t) y
  | guard {s r} {a b : Term L V r} {t : Term L V s} {w z}
      (ha : Eval A v a w) (hb : Eval A v b w) (ht : Eval A v t z) :
      Eval A v (.guard a b t) z

structure Law (L : Signature S) where
  V : S → Type u
  s : S
  lhs : Term L V s
  rhs : Term L V s

def Satisfies (A : Alg L) (e : Law L) : Prop :=
  ∀ v x y, Eval A v e.lhs x → Eval A v e.rhs y → x = y

def Hom (A B : Alg L) (f : ∀ s, A.car s → B.car s) : Prop :=
  ∀ o x y, A.graph o x y → B.graph o (fun i => f _ (x i)) (f _ y)

def Isomorphic (A B : Alg L) : Prop :=
  ∃ f : ∀ s, A.car s ≃ B.car s, Hom A B (fun s => f s) ∧ Hom B A (fun s => (f s).symm)

/-- A vertex or an operation-graph tuple in the positive diagram of A. -/
inductive Fact (A : Alg L) : Type u
  | point {s} (x : A.car s)
  | row (o : L.ops.sym) (x : ∀ i, A.car (L.ops.input o i)) (y : A.car (L.ops.out o))
      (h : A.graph o x y)

def Respects {A B : Alg L} (p : ∀ s, A.car s → Option (B.car s)) : Fact A → Prop
  | .point x => ∃ z, p _ x = some z
  | .row o x y _ => ∃ a b, (∀ i, p _ (x i) = some (a i)) ∧
      p _ y = some b ∧ B.graph o a b

/-- Each pair of distinct vertices in one sort can be separated while
realizing any prescribed finite part of the diagram in an image object. -/
def Separated (K : Alg L → Prop) (A : Alg L) : Prop :=
  ∀ (D : List (Fact A)) (s : S) (x y : A.car s), x ≠ y →
    ∃ (B : Alg L) (_ : K B) (p : ∀ r, A.car r → Option (B.car r)) (a b : B.car s),
      (∀ d ∈ D, Respects (B := B) p d) ∧ p s x = some a ∧ p s y = some b ∧ a ≠ b

variable {C : Type u} [SmallCategory C]

abbrev Models (C : Type u) [SmallCategory C] :=
  {F : C ⥤ Type u // PreservesFiniteLimits F}

/-- Evaluation with natural operations, full and faithful on maps.
The displayed identifications transport the chosen carriers. -/
structure Comparison (X : S → C) (L : Signature S) where
  obj : Models C → Alg L
  carrier : ∀ M s, M.val.obj (X s) ≃ (obj M).car s
  natural : ∀ (M N : Models C) (η : M.val ⟶ N.val),
    Hom (obj M) (obj N) (fun s x => carrier N s (η.app (X s) ((carrier M s).symm x)))
  maps : ∀ M N (f : ∀ s, (obj M).car s → (obj N).car s),
    Hom (obj M) (obj N) f ↔
      ∃! η : M.val ⟶ N.val, ∀ s x, carrier N s (η.app (X s) x) = f s (carrier M s x)

def Image {X : S → C} (J : Comparison X L) (A : Alg L) : Prop :=
  ∃ M, Isomorphic A (J.obj M)

/-- Equivalence over S-sorted sets to the models of a syntactic theory. -/
def EssentiallyAlgebraic (X : S → C) : Prop :=
  ∃ (L : Signature S) (J : Comparison X L) (E : Set (Law L)),
    ∀ A, Image J A ↔ ∀ e ∈ E, Satisfies A e

def DiagramCriterion (X : S → C) : Prop :=
  ∃ (L : Signature S) (J : Comparison X L), ∀ A, Separated (Image J) A → Image J A

theorem main :
    ∀ (S C : Type u) [SmallCategory C] [HasFiniteLimits C] (X : S → C),
      EssentiallyAlgebraic X ↔ DiagramCriterion X := by
  sorry

end OMA.S_mo_383070
