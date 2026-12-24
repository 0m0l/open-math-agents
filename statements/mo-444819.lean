import Mathlib

namespace OMA.S_mo_444819

/- MO 444819. All tests are before moves, with no extra test at theta. -/
namespace Moving

structure Sig where
  count : ℕ
  arity : Fin count → ℕ

structure Model (L : Sig) where
  D : Type
  inhabited : Nonempty D
  rel : (s : Fin L.count) → (Fin (L.arity s) → D) → Prop

inductive QF (L : Sig) (n : ℕ) where
  | bot
  | eq (i j : Fin n)
  | atom (s : Fin L.count) (args : Fin (L.arity s) → Fin n)
  | neg (p : QF L n)
  | conj (p q : QF L n)

variable {L : Sig} {n : ℕ} {T I A B : Type}

def eval (M : Model L) (v : Fin n → M.D) : QF L n → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .atom s a => M.rel s (v ∘ a)
  | .neg p => ¬ eval M v p
  | .conj p q => eval M v p ∧ eval M v q

variable [LinearOrder T] [WellFoundedLT T]

/-- Copy the last defined entry if it exists, leaving the new entry
undefined at an unmoved coordinate whose domain has no maximum. -/
noncomputable def history (k : T → Fin n) (x : T → A) (i : Fin n) : T → Option A := by
  classical
  exact wellFounded_lt.fix fun t (prev : ∀ u, u < t → Option A) =>
    if k t = i then some (x t)
    else
      let last := fun u : {u : T // u < t} =>
        prev u.val u.property ≠ none ∧
        ∀ v (hv : v < t), prev v hv ≠ none → v ≤ u.val
      if h : ∃ u, last u then prev h.choose.val h.choose.property else none

/-- The first conjunct says the cut is strictly below the supremum
of the domain before t. Tail times are independent for each variable. -/
def diagram (M : Model L) (k : T → Fin n) (x : T → M.D) (t : T) (p : QF L n) : Prop :=
  ∃ cut : Fin n → T,
    (∀ i, ∃ b, b < t ∧ cut i < b ∧ history k x i b ≠ none) ∧
    ∀ (b : Fin n → T) (v : Fin n → M.D),
      (∀ i, cut i ≤ b i ∧ b i < t ∧ history k x i (b i) = some (v i)) →
      eval M v p

abbrev Input (T : Type) (n : ℕ) (A B : Type) := T → Fin n × (A ⊕ B)

/-- Causality makes the answer depend only on the challenges through
the current round. Only the component opposite the chosen side is used. -/
structure Plan (T : Type) [LinearOrder T] (n : ℕ) (A B : Type) where
  run : Input T n A B → T → A × B
  causal : ∀ c d t, (∀ u, u ≤ t → c u = d u) → run c t = run d t

def coord (c : Input T n A B) (t : T) := (c t).1
def side (c : Input T n A B) (t : T) := (c t).2.isLeft
def left (c : Input T n A B) (r : T → A × B) (t : T) : A :=
  (c t).2.elim id (fun _ => (r t).1)
def right (c : Input T n A B) (r : T → A × B) (t : T) : B :=
  (c t).2.elim (fun _ => (r t).2) id

def Wins (T : Type) [LinearOrder T] [WellFoundedLT T] (n : ℕ) (M N : Model L) : Prop :=
  ∃ f : Plan T n M.D N.D, ∀ c,
    diagram M (coord c) (left c (f.run c)) = diagram N (coord c) (right c (f.run c))

/-- An infinitary disjunction of complete Boolean descriptions, one for
each accepted record. Atoms read register and binder choices, syntactic
labels and stage-indexed eventual QF truth values. The matrix has no
access to the actual object stream. -/
structure Sentence (L : Sig) (T : Type) (n : ℕ) where
  Label : Type
  matrix : (T → Fin n) → (T → Bool) → (T → Label) → (T → QF L n → Prop) → Prop

/-- Each round universal selects a register and either a conjunction
index (existential picks an object) or an object (existential picks
a disjunction index). Only the object sort is interpreted in M. -/
def Holds (s : Sentence L T n) (M : Model L) : Prop :=
  ∃ f : Plan T n s.Label M.D, ∀ c,
    s.matrix (coord c) (side c) (left c (f.run c))
      (diagram M (coord c) (right c (f.run c)))

end Moving

open Moving

theorem main : ∀ (L : Sig) (n : ℕ) (θ : Ordinal.{0}), Ordinal.omega0 < θ →
    ∀ M N : Model L, Wins θ.ToType n M N ↔
      ∀ s : Sentence L θ.ToType n, Holds s M ↔ Holds s N := by sorry

end OMA.S_mo_444819
