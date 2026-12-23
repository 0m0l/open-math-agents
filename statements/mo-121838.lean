import Mathlib

namespace OMA.S_mo_121838

namespace ManyOutputs

abbrev Family := ℕ → ℕ → Type

/-- Ports are numbered starting at zero. The first argument counts inputs. -/
structure Operations where
  H : Family
  wire : ∀ {a b}, (Fin a ≃ Fin b) → H a b
  seq : ∀ {a b c}, H a b → H b c → H a c
  par : ∀ {a b c d}, H a b → H c d → H (a+c) (b+d)

def Operations.unit (P : Operations) (n : ℕ) := P.wire (Equiv.refl (Fin n))

def blocks {a b c d : ℕ} (s : Fin a ≃ Fin b) (t : Fin c ≃ Fin d) :
    Fin (a+c) ≃ Fin (b+d) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr s t).trans finSumFinEquiv)

def exchange (a b : ℕ) : Fin (a+b) ≃ Fin (b+a) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)

/-- One-colour PROPs. HEq accounts for the arithmetic unit and associativity
of the object tensor, which are not all definitional equalities in Lean. -/
structure PROP extends Operations where
  leftId : ∀ {a b} (f : H a b), seq (toOperations.unit a) f = f
  rightId : ∀ {a b} (f : H a b), seq f (toOperations.unit b) = f
  assoc : ∀ {a b c d} (f : H a b) (g : H b c) (h : H c d),
    seq (seq f g) h = seq f (seq g h)
  wires : ∀ {a b c} (s : Fin a ≃ Fin b) (t : Fin b ≃ Fin c),
    seq (wire s) (wire t) = wire (s.trans t)
  parallelWires : ∀ {a b c d} (s : Fin a ≃ Fin b) (t : Fin c ≃ Fin d),
    par (wire s) (wire t) = wire (blocks s t)
  interchange : ∀ {a b c d e k} (f : H a b) (g : H b c) (h : H d e) (i : H e k),
    par (seq f g) (seq h i) = seq (par f h) (par g i)
  symmetry : ∀ {a b c d} (f : H a b) (g : H c d),
    seq (par f g) (wire (exchange b d)) = seq (wire (exchange a c)) (par g f)
  parLeft : ∀ {a b} (f : H a b), HEq (par (toOperations.unit 0) f) f
  parRight : ∀ {a b} (f : H a b), HEq (par f (toOperations.unit 0)) f
  parAssoc : ∀ {a b c d e k} (f : H a b) (g : H c d) (h : H e k),
    HEq (par (par f g) h) (par f (par g h))

/-- Substitution into the inputs, commuting with relabelling the outputs. -/
structure RightModule (P : PROP) where
  M : Family
  act : ∀ {a b q}, P.H a b → M b q → M a q
  out : ∀ {a q r}, M a q → (Fin q ≃ Fin r) → M a r
  actId : ∀ {a q} (x : M a q), act (P.unit a) x = x
  actSeq : ∀ {a b c q} (f : P.H a b) (g : P.H b c) (x : M c q),
    act (P.seq f g) x = act f (act g x)
  outId : ∀ {a q} (x : M a q), out x (Equiv.refl _) = x
  outSeq : ∀ {a q r s} (x : M a q) (u : Fin q ≃ Fin r) (v : Fin r ≃ Fin s),
    out (out x u) v = out x (u.trans v)
  commute : ∀ {a b q r} (f : P.H a b) (x : M b q) (u : Fin q ≃ Fin r),
    out (act f x) u = act f (out x u)

/-- The regular module is free on the collection of bijections.
An equivariant map from this collection is specified by the images of identities. -/
def RegularFree (P : PROP) : Prop :=
  ∃ R : RightModule P, ∃ j : ∀ a b, P.H a b ≃ R.M a b,
    (∀ a b c (f : P.H a b) (g : P.H b c), j a c (P.seq f g) = R.act f (j b c g)) ∧
    (∀ a b c (g : P.H a b) (u : Fin b ≃ Fin c),
      j a c (P.seq g (P.wire u)) = R.out (j a b g) u) ∧
    ∀ (N : RightModule P) (x : ∀ n, N.M n n),
      (∀ a b (u : Fin a ≃ Fin b), N.out (x a) u = N.act (P.wire u) (x b)) →
      ∃! F : ∀ a b, R.M a b → N.M a b,
        (∀ n, F n n (j n n (P.unit n)) = x n) ∧
        (∀ a b c (f : P.H a b) (y : R.M b c), F a c (R.act f y) = N.act f (F b c y)) ∧
        (∀ a b c (y : R.M a b) (u : Fin b ≃ Fin c), F a c (R.out y u) = N.out (F a b y) u)

/-- Typed pastings before quotienting by equations. -/
inductive Diagram (G : Family) : Family
  | gen {a b} : G a b → Diagram G a b
  | wire {a b} : (Fin a ≃ Fin b) → Diagram G a b
  | seq {a b c} : Diagram G a b → Diagram G b c → Diagram G a c
  | par {a b c d} : Diagram G a b → Diagram G c d → Diagram G (a+c) (b+d)

def evaluate {G : Family} (T : Operations) (v : ∀ a b, G a b → T.H a b) :
    ∀ {a b}, Diagram G a b → T.H a b
  | _, _, .gen g => v _ _ g
  | _, _, .wire u => T.wire u
  | _, _, .seq f g => T.seq (evaluate T v f) (evaluate T v g)
  | _, _, .par f g => T.par (evaluate T v f) (evaluate T v g)

/-- Endomorphism operations for representations on a set X. -/
def endSet (X : Type) : Operations where
  H a b := (Fin a → X) → (Fin b → X)
  wire u x i := x (u.symm i)
  seq f g x := g (f x)
  par {a _ c _} f g x := Fin.append (f (fun i => x (Fin.castAdd c i)))
    (g (fun i => x (Fin.natAdd a i)))

/-- T may be endSet X or the corresponding operations on tensor powers. -/
def Representation (P : PROP) (T : Operations) (F : ∀ a b, P.H a b → T.H a b) : Prop :=
  (∀ a b (u : Fin a ≃ Fin b), F a b (P.wire u) = T.wire u) ∧
  (∀ a b c (f : P.H a b) (g : P.H b c), F a c (P.seq f g) = T.seq (F a b f) (F b c g)) ∧
  (∀ a b c d (f : P.H a b) (g : P.H c d),
    F (a+c) (b+d) (P.par f g) = T.par (F a b f) (F c d g))

def ByGenerators (P : PROP) : Prop :=
  ∀ (G : Family) (i : ∀ a b, G a b → P.H a b),
    (∀ a b, Function.Surjective (@evaluate G P.toOperations i a b)) →
    ∀ (T : Operations) (v : ∀ a b, G a b → T.H a b),
      (∀ a b (d e : Diagram G a b), evaluate P.toOperations i d = evaluate P.toOperations i e →
        evaluate T v d = evaluate T v e) ↔
      ∃! F : ∀ a b, P.H a b → T.H a b, Representation P T F ∧
        ∀ a b (g : G a b), F a b (i a b g) = v a b g

/-- When joint states split coherently into tuples, postcomposition on
states gives a representation on X, determined by its values on states. -/
def FromStates (P : PROP) : Prop :=
  ∀ (X : Type) (e : ∀ n, P.H 0 n ≃ (Fin n → X)),
    (∀ a b (s : P.H 0 a) (u : Fin a ≃ Fin b),
      e b (P.seq s (P.wire u)) = fun j => e a s (u.symm j)) →
    (∀ a b (s : P.H 0 a) (t : P.H 0 b),
      e (a+b) (P.par s t) = Fin.append (e a s) (e b t)) →
    ∃! F : ∀ a b, P.H a b → (Fin a → X) → (Fin b → X),
      Representation P (endSet X) F ∧
      ∀ a b (f : P.H a b) (s : P.H 0 a), F a b f (e a s) = e b (P.seq s f)

/-- Even the two-output states need not come from two one-output states. -/
def JointOutputs : Prop :=
  ∃ P : PROP, Nonempty (P.H 0 2) ∧ IsEmpty (P.H 0 1)

end ManyOutputs

open ManyOutputs

theorem main : (∀ P : PROP, RegularFree P ∧ ByGenerators P ∧ FromStates P) ∧ JointOutputs := by sorry

end OMA.S_mo_121838
