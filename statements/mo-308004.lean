import Mathlib

/-!
Source: https://mathoverflow.net/questions/308004/strongly-reducible-but-not-effectively-interpretable

Claim: There are countable structures A and B such that A is strongly (Medvedev)
reducible to B but is not effectively interpretable in B.

Both structures have carrier ℕ. The witness languages are countable relational languages:
the predicates of A are indexed by (x,y) and hold at i exactly when A i x = y.
The predicates of B are indexed by n and hold on (i,j) exactly when B i j = n.
These tables and their complete atomic diagrams compute each other uniformly, by
searching for the unique value of an entry in the reverse direction.

Strong reducibility uses one oracle program for all permutations of the input
presentation. Effective interpretability uses the parameter-free computable
infinitary existential definition in the linked paper (Definition 2), which
Theorem 5 characterizes by computable functors.
-/

namespace OMA.S_mo_308004

abbrev Table := ℕ → ℕ → ℕ

/-- Partial recursive programs with access to one numerical oracle. -/
inductive OracleCode where
  | ordinary : Nat.Partrec.Code → OracleCode
  | query : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | search : OracleCode → OracleCode

def OracleCode.eval (O : ℕ → ℕ) : OracleCode → ℕ →. ℕ
  | .ordinary c => c.eval
  | .query => fun n => Part.some (O n)
  | .pair a b => fun n => Nat.pair <$> a.eval O n <*> b.eval O n
  | .comp f g => fun n => g.eval O n >>= f.eval O
  | .prec f g => fun p =>
      Nat.rec (f.eval O p.unpair.1)
        (fun t v => v >>= fun a => g.eval O (Nat.pair p.unpair.1 (Nat.pair t a)))
        p.unpair.2
  | .search f => fun n => Nat.rfind fun t => (fun v => decide (v = 0)) <$> f.eval O (Nat.pair n t)

def StronglyReducible (A B : Table) : Prop :=
  ∃ c : OracleCode, ∀ p : Equiv.Perm ℕ,
    ∃ q : Equiv.Perm ℕ, ∀ i x : ℕ,
      A (q i) x ∈ c.eval (fun n => B (p n.unpair.1) (p n.unpair.2)) (Nat.pair i x)

/-- The complete diagram on a finite tuple, including equality of its entries.
The lengths specifying the free variables are supplied separately to the formula code. -/
def diagram (B : Table) (l : List ℕ) : List (List (Bool × ℕ)) :=
  l.map fun i => l.map fun j => (decide (i = j), B i j)

/-- A computably enumerable disjunction of finite diagram conditions, each of
which can use extra existential variables. The key specifies the formula and its arity. -/
def Holds (c : Nat.Partrec.Code) (B : Table) (key : List ℕ) (l : List ℕ) : Prop :=
  ∃ w : List ℕ, 0 ∈ c.eval (Encodable.encode (key, diagram B (l ++ w)))

def dom (c : Nat.Partrec.Code) (B : Table) (l : List ℕ) : Prop :=
  Holds c B [0, l.length] l

def outside (c : Nat.Partrec.Code) (B : Table) (l : List ℕ) : Prop :=
  Holds c B [1, l.length] l

def related (c : Nat.Partrec.Code) (B : Table) (l m : List ℕ) (negative : Bool) : Prop :=
  Holds c B [2, l.length, m.length, negative.toNat] (l ++ m)

def graph (c : Nat.Partrec.Code) (B : Table) (l : List ℕ) (x y : ℕ)
    (negative : Bool) : Prop :=
  Holds c B [3, l.length, x, y, negative.toNat] l

/-- Effective interpretation of A in B, using finite tuples, with uniformly
computably enumerable existential definitions for the domain, equality and
relations, and for their complements on the relevant domain. -/
def EffectivelyInterpretable (A B : Table) : Prop :=
  ∃ (c : Nat.Partrec.Code) (realize : List ℕ → ℕ),
    (∀ l, outside c B l ↔ ¬ dom c B l) ∧
    (∀ i, ∃ l, dom c B l ∧ realize l = i) ∧
    (∀ l m, dom c B l → dom c B m →
      (related c B l m false ↔ realize l = realize m) ∧
      (related c B l m true ↔ realize l ≠ realize m)) ∧
    (∀ l, dom c B l → ∀ x y,
      (graph c B l x y false ↔ A (realize l) x = y) ∧
      (graph c B l x y true ↔ A (realize l) x ≠ y))

theorem main :
    ∃ A B : Table, StronglyReducible A B ∧ ¬ EffectivelyInterpretable A B := by
  sorry

end OMA.S_mo_308004
