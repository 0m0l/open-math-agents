import Mathlib

/-!
MO 350778. We prove a stronger implication, dropping Barwise compactness,
the HC coding requirement, and even the infinitary extension requirement.
We work extensionally with classes of models. There is no assumption about
how to translate codes. Only a fragment of regularity is used.

For a finite vocabulary we use its original structures and one finite
many-sorted expansion with two disjoint copies and an auxiliary sort.
As usual, sorts can be read as unary predicates partitioning the universe.
The two copies have separate renamed symbols. Functions on a sort can be
extended arbitrarily off it, with closure of the sort imposed by first-order
sentences. Quantification below is guarded by the indicated sort. Thus
taking a sentence on either copy uses just renaming and relativization,
and single-sentence downward LS applies after conjoining the sort axioms.
-/
namespace OMA.S_mo_350778
open Cardinal

structure Sig where
  nr : ℕ
  nf : ℕ
  r : Fin nr → ℕ
  f : Fin nf → ℕ

structure Str (L : Sig) where
  U : Type
  inhabited : Nonempty U
  rel : ∀ i, (Fin (L.r i) → U) → Prop
  op : ∀ i, (Fin (L.f i) → U) → U

variable {L : Sig}

def Iso (A B : Str L) : Prop :=
  ∃ e : A.U ≃ B.U,
    (∀ i x, A.rel i x ↔ B.rel i (fun k => e (x k))) ∧
    (∀ i x, e (A.op i x) = B.op i (fun k => e (x k)))

-- Atomic agreement on matched points, using the graphs of the functions.
def Atomic (A B : Str L) (R : A.U → B.U → Prop) : Prop :=
  (∀ a b a' b', R a b → R a' b' → (a = a' ↔ b = b')) ∧
  (∀ i x y, (∀ k, R (x k) (y k)) → (A.rel i x ↔ B.rel i y)) ∧
  (∀ i x y a b, (∀ k, R (x k) (y k)) → R a b →
    (A.op i x = a ↔ B.op i y = b))

abbrev Round := (ℵ_ (1 : Ordinal.{0})).ord.ToType

/-- A strategy as a causal map on complete Spoiler plays. Each output pair
includes the challenged point. The winning condition tests the entire play.
Graph agreement suffices even with functions: any finite list of term
values could also be challenged in subsequent rounds. -/
def EF (A B : Str L) : Prop :=
  ∃ play : (Round → A.U ⊕ B.U) → Round → A.U × B.U,
    (∀ p q i, (∀ j, j ≤ i → p j = q j) → play p i = play q i) ∧
    (∀ p i, p i = Sum.inl (play p i).1 ∨ p i = Sum.inr (play p i).2) ∧
    (∀ p, Atomic A B (fun a b => ∃ i, play p i = (a,b)))

structure Exp (L : Sig) where
  A : Str L
  B : Str L
  I : Type
  inhabited : Nonempty I
  edge : I → A.U → B.U → Prop

/-- Ordinary finitary first-order syntax for the part of the expanded
language we need. X,Y,Z name variables of the three sorts. Blocks of
variables and indexed conjunctions are finite, including empty blocks. -/
inductive Form (L : Sig) : Type → Type → Type → Type 1 where
  | edge {X Y Z} : Z → X → Y → Form L X Y Z
  | eqA {X Y Z} : X → X → Form L X Y Z
  | eqB {X Y Z} : Y → Y → Form L X Y Z
  | relA {X Y Z} (i : Fin L.nr) : (Fin (L.r i) → X) → Form L X Y Z
  | relB {X Y Z} (i : Fin L.nr) : (Fin (L.r i) → Y) → Form L X Y Z
  | opA {X Y Z} (i : Fin L.nf) : (Fin (L.f i) → X) → X → Form L X Y Z
  | opB {X Y Z} (i : Fin L.nf) : (Fin (L.f i) → Y) → Y → Form L X Y Z
  | conj {X Y Z} : Form L X Y Z → Form L X Y Z → Form L X Y Z
  | imp {X Y Z} : Form L X Y Z → Form L X Y Z → Form L X Y Z
  | iffF {X Y Z} : Form L X Y Z → Form L X Y Z → Form L X Y Z
  | meet {X Y Z} (n : ℕ) : (Fin n → Form L X Y Z) → Form L X Y Z
  | allA {X Y Z} : Form L (Option X) Y Z → Form L X Y Z
  | allB {X Y Z} : Form L X (Option Y) Z → Form L X Y Z
  | allI {X Y Z} : Form L X Y (Option Z) → Form L X Y Z
  | exI {X Y Z} : Form L X Y (Option Z) → Form L X Y Z
  | exA {X Y Z} : Form L (Option X) Y Z → Form L X Y Z
  | exB {X Y Z} : Form L X (Option Y) Z → Form L X Y Z
  | block {X Y Z} (n : ℕ) : Form L (Fin n ⊕ X) (Fin n ⊕ Y) Z → Form L X Y Z

def extend {X U : Type} (x : X → U) (a : U) : Option X → U
  | none => a
  | some t => x t

def eval (D : Exp L) {X Y Z : Type} (p : Form L X Y Z)
    (x : X → D.A.U) (y : Y → D.B.U) (z : Z → D.I) : Prop :=
  match p with
  | .edge s a b => D.edge (z s) (x a) (y b)
  | .eqA a b => x a = x b
  | .eqB a b => y a = y b
  | .relA i v => D.A.rel i (fun k => x (v k))
  | .relB i v => D.B.rel i (fun k => y (v k))
  | .opA i v a => D.A.op i (fun k => x (v k)) = x a
  | .opB i v b => D.B.op i (fun k => y (v k)) = y b
  | .conj u v => eval D u x y z ∧ eval D v x y z
  | .imp u v => eval D u x y z → eval D v x y z
  | .iffF u v => eval D u x y z ↔ eval D v x y z
  | .meet _ f => ∀ i, eval D (f i) x y z
  | .allA u => ∀ a, eval D u (extend x a) y z
  | .allB u => ∀ b, eval D u x (extend y b) z
  | .allI u => ∀ s, eval D u x y (extend z s)
  | .exI u => ∃ s, eval D u x y (extend z s)
  | .exA u => ∃ a, eval D u (extend x a) y z
  | .exB u => ∃ b, eval D u x (extend y b) z
  | .block _ u => ∀ a b, eval D u (Sum.elim a x) (Sum.elim b y) z

def holds (p : Form L Empty Empty Empty) (D : Exp L) : Prop :=
  eval D p Empty.elim Empty.elim Empty.elim

/-- The two collections are the model classes of single sentences in
the original and expanded vocabulary respectively. -/
structure Logic (L : Sig) where
  sent : (Str L → Prop) → Prop
  expanded : (Exp L → Prop) → Prop
  invariant : ∀ P, sent P → ∀ A B, Iso A B → (P A ↔ P B)
  left : ∀ P, sent P → expanded (fun D => P D.A)
  right : ∀ P, sent P → expanded (fun D => P D.B)
  neg : ∀ P, expanded P → expanded (fun D => ¬ P D)
  andF : ∀ P Q, expanded P → expanded Q → expanded (fun D => P D ∧ Q D)
  firstOrder : ∀ p, expanded (holds p)

def Downward (K : Logic L) : Prop :=
  ∀ P, K.expanded P → (∃ D, P D) →
    ∃ D, P D ∧ Countable D.A.U ∧ Countable D.B.U ∧ Countable D.I

theorem main : ∀ (L : Sig) (K : Logic L), Downward K →
    ∀ A B : Str L, EF A B → ∀ P, K.sent P → (P A ↔ P B) := by sorry

end OMA.S_mo_350778
