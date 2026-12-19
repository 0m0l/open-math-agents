import Mathlib

/-!
# Strong induction and disjunction-free axioms for Heyting arithmetic

https://mathoverflow.net/questions/398493

Can the usual induction schema of HA be replaced by strong induction and a
collection of disjunction-free sentences, retaining the listed Robinson axioms?

We use the Kripke-model criterion for equivalence of first-order intuitionistic
theories. Domains are nonempty, and transition maps preserve the arithmetic
operations. Maps may identify elements later: equality in intuitionistic logic
with equality is persistent and need not be decidable. This is equivalently the
presentation by expanding domains with persistent congruences for equality.

Variables have de Bruijn indices. An environment supplies all free parameters;
extra axioms are read under universal closure, which preserves disjunction-freeness.
The forcing clauses for implication and universal quantification range over all
future worlds. The two induction predicates express validity of each instance at
each world and parameter tuple. The strict order is the existential formula in
the question. The exclusive use of formulas in the schemas keeps induction
first order.

The MathOverflow question has no posted answer.

The statement is false, so no such theory is equivalent to Heyting arithmetic.
Glue two copies of the standard model below a root whose domain is the product of
the two copies. Disjunction-free formulas hold at the root exactly when they hold in
both copies, and strong induction holds there because the strict order decreases in
each coordinate. But the root does not force `x = 0 ∨ ∃ y, x = S y` at the pair (0, 1),
so induction fails.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_398493

inductive Term where
  | var (i : ℕ)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)

inductive Formula where
  | eq (s t : Term)
  | bot
  | conj (p q : Formula)
  | disj (p q : Formula)
  | impl (p q : Formula)
  | all (p : Formula)
  | ex (p : Formula)

def NoOr : Formula → Prop
  | .eq .. | .bot => True
  | .disj .. => False
  | .conj p q | .impl p q => NoOr p ∧ NoOr q
  | .all p | .ex p => NoOr p

structure Arith (D : Type) where
  zero : D
  succ : D → D
  add : D → D → D
  mul : D → D → D

def val {D} (a : Arith D) (ρ : ℕ → D) : Term → D
  | .var i => ρ i
  | .zero => a.zero
  | .succ t => a.succ (val a ρ t)
  | .add s t => a.add (val a ρ s) (val a ρ t)
  | .mul s t => a.mul (val a ρ s) (val a ρ t)

structure Model where
  W : Type
  rel : W → W → Prop
  refl : ∀ w, rel w w
  trans : ∀ {w v u}, rel w v → rel v u → rel w u
  D : W → Type
  ar : (w : W) → Arith (D w)
  push : ∀ {w v}, rel w v → D w → D v
  push_id : ∀ w x, push (refl w) x = x
  push_comp : ∀ {w v u} (h : rel w v) (k : rel v u) x,
    push k (push h x) = push (trans h k) x
  push_zero : ∀ {w v} (h : rel w v), push h (ar w).zero = (ar v).zero
  push_succ : ∀ {w v} (h : rel w v) x, push h ((ar w).succ x) = (ar v).succ (push h x)
  push_add : ∀ {w v} (h : rel w v) x y,
    push h ((ar w).add x y) = (ar v).add (push h x) (push h y)
  push_mul : ∀ {w v} (h : rel w v) x y,
    push h ((ar w).mul x y) = (ar v).mul (push h x) (push h y)

def cons {D : Type} (x : D) (ρ : ℕ → D) : ℕ → D
  | 0 => x
  | n+1 => ρ n

def Forces (K : Model) (p : Formula) (w : K.W) (ρ : ℕ → K.D w) : Prop :=
  match p with
  | .eq s t => val (K.ar w) ρ s = val (K.ar w) ρ t
  | .bot => False
  | .conj a b => Forces K a w ρ ∧ Forces K b w ρ
  | .disj a b => Forces K a w ρ ∨ Forces K b w ρ
  | .impl a b => ∀ v (h : K.rel w v), Forces K a v (K.push h ∘ ρ) → Forces K b v (K.push h ∘ ρ)
  | .all a => ∀ v (h : K.rel w v) x, Forces K a v (cons x (K.push h ∘ ρ))
  | .ex a => ∃ x, Forces K a w (cons x ρ)

def Robinson (K : Model) : Prop :=
  ∀ w, let a := K.ar w
    Function.Injective a.succ ∧ (∀ x, a.succ x ≠ a.zero) ∧
    (∀ x, (∀ v (h : K.rel w v), K.push h x ≠ (K.ar v).zero) → ∃ y, x = a.succ y) ∧
    (∀ x, a.add x a.zero = x) ∧ (∀ x y, a.add x (a.succ y) = a.succ (a.add x y)) ∧
    (∀ x, a.mul x a.zero = a.zero) ∧ (∀ x y, a.mul x (a.succ y) = a.add (a.mul x y) x)

def Below (K : Model) (w) (y x : K.D w) : Prop :=
  ∃ z, (K.ar w).add y ((K.ar w).succ z) = x

def Induction (K : Model) : Prop :=
  ∀ (P : Formula) w (ρ : ℕ → K.D w),
    Forces K P w (cons (K.ar w).zero ρ) →
    (∀ v (h : K.rel w v) x, Forces K P v (cons x (K.push h ∘ ρ)) →
      Forces K P v (cons ((K.ar v).succ x) (K.push h ∘ ρ))) →
    ∀ x, Forces K P w (cons x ρ)

def StrongInduction (K : Model) : Prop :=
  ∀ (P : Formula) w (ρ : ℕ → K.D w),
    (∀ v (h : K.rel w v) x, (∀ u (k : K.rel v u) y, Below K u y (K.push k x) →
        Forces K P u (cons y (K.push (K.trans h k) ∘ ρ))) →
      Forces K P v (cons x (K.push h ∘ ρ))) →
    ∀ x, Forces K P w (cons x ρ)

def Models (K : Model) (Γ : Set Formula) : Prop := ∀ p ∈ Γ, ∀ w ρ, Forces K p w ρ

theorem main : ∃ Γ : Set Formula, (∀ p ∈ Γ, NoOr p) ∧ ∀ K : Model,
    (Robinson K ∧ StrongInduction K ∧ Models K Γ) ↔ (Robinson K ∧ Induction K) := by
  sorry

end OMA.S_mo_398493
