import Mathlib

namespace OMA.S_mo_508574

/-- First-order formulas in an n-variable context. The flag enables the
additional unary predicate U. A quantifier binds variable zero. -/
inductive SetFm (u : Bool) : ℕ → Type where
  | equal {n : ℕ} : Fin n → Fin n → SetFm u n
  | mem {n : ℕ} : Fin n → Fin n → SetFm u n
  | unary {n : ℕ} : u = true → Fin n → SetFm u n
  | neg {n : ℕ} : SetFm u n → SetFm u n
  | conj {n : ℕ} : SetFm u n → SetFm u n → SetFm u n
  | ex {n : ℕ} : SetFm u (n+1) → SetFm u n

def prependVal {D : Type} {n : ℕ} (x : D) (v : Fin n → D) : Fin (n+1) → D :=
  fun i => Fin.cases x v i

def SetFm.eval {D : Type} {u : Bool} (E : D → D → Prop) (U : D → Prop) :
    {n : ℕ} → SetFm u n → (Fin n → D) → Prop
  | _, .equal i j, v => v i = v j
  | _, .mem i j, v => E (v i) (v j)
  | _, .unary _ i, v => U (v i)
  | _, .neg p, v => ¬ SetFm.eval E U p v
  | _, .conj p q, v => SetFm.eval E U p v ∧ SetFm.eval E U q v
  | _, .ex p, v => ∃ x, SetFm.eval E U p (prependVal x v)

abbrev Sentence := SetFm true 0

def Holds (φ : Sentence) (D : Type) (E : D → D → Prop) (U : D → Prop) : Prop :=
  SetFm.eval E U φ Fin.elim0

def PureSat {D : Type} {n : ℕ} (E : D → D → Prop) (p : SetFm false n)
    (v : Fin n → D) : Prop :=
  SetFm.eval E (fun _ => False) p v

/-- Ordinary first-order ZFC. The relation E may be externally ill-founded.
Choice is expressed by transversals of pairwise disjoint families of
nonempty sets. Both axiom schemes range over arbitrary finite tuples of
parameters and formulas in the pure membership language. -/
def ModelsZFC (D : Type) (E : D → D → Prop) : Prop :=
  Nonempty D ∧
  (∀ a b, (∀ x, E x a ↔ E x b) → a = b) ∧
  (∃ a, ∀ x, ¬ E x a) ∧
  (∀ a b, ∃ c, ∀ x, E x c ↔ x = a ∨ x = b) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ ∃ y, E y a ∧ E x y) ∧
  (∀ a, ∃ b, ∀ x, E x b ↔ ∀ y, E y x → E y a) ∧
  (∃ a, (∃ z, E z a ∧ ∀ x, ¬ E x z) ∧
    ∀ x, E x a → ∃ y, E y a ∧ ∀ t, E t y ↔ E t x ∨ t = x) ∧
  (∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a) ∧
  (∀ a, (∀ x, E x a → ∃ y, E y x) →
    (∀ x y, E x a → E y a → (∃ z, E z x ∧ E z y) → x = y) →
    ∃ b, ∀ x, E x a → ∃! y, E y x ∧ E y b) ∧
  (∀ (n : ℕ) (p : SetFm false (n+1)) (v : Fin n → D) (a : D),
    ∃ b, ∀ x, E x b ↔ E x a ∧ PureSat E p (prependVal x v)) ∧
  (∀ (n : ℕ) (p : SetFm false (n+2)) (v : Fin n → D) (a : D),
    (∀ x, E x a → ∃! y, PureSat E p (prependVal x (prependVal y v))) →
    ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ PureSat E p (prependVal x (prependVal y v)))

/-- By first-order soundness, completeness and downward Löwenheim–Skolem,
provability of each universally closed substitution instance is equivalent
to its validity in all small ZFC models. Interpreting U directly by the
extension of ψ with parameter y implements capture-free substitution. -/
def Scheme (φ : Sentence) : Prop :=
  ∀ (ψ : SetFm false 2) (D : Type) (E : D → D → Prop), ModelsZFC D E →
    ∀ y : D, Holds φ D E (fun x => PureSat E ψ ![x, y])

/-- A class of ordinals meeting every closed unbounded class. -/
def Stationary (A : Set Ordinal.{0}) : Prop := IsStationary A

/- We work in the full class interpretation, with ZFSet.{0} for sets,
Ordinal.{0} for Ord and predicates on these types for classes. No use
of Vopěnka's principle is needed for the negative answer.

A signature separates constants, unary relations, nullary relations,
positive-arity functions and the remaining relations, so that adjoining
one fresh constant or one fresh unary symbol is literally Option. -/
structure Sig where
  c : Type
  u : Type
  p : Type
  f : ℕ → Type
  r : ℕ → Type

def Sig.addC (S : Sig) : Sig := { S with c := Option S.c }
def Sig.addU (S : Sig) : Sig := { S with u := Option S.u }

structure Str (S : Sig) (D : Type) where
  c : S.c → D
  u : S.u → D → Prop
  p : S.p → Prop
  f : ∀ n, S.f n → (Fin (n+1) → D) → D
  r : ∀ n, S.r n → (Fin (n+2) → D) → Prop

variable {S T : Sig} {D E : Type}

def Str.name (M : Str S D) (x : D) : Str S.addC D :=
  ⟨(fun a => Option.elim a x M.c), M.u, M.p, M.f, M.r⟩

def Str.expand (M : Str S D) (U : D → Prop) : Str S.addU D :=
  ⟨M.c, (fun a => Option.elim a U M.u), M.p, M.f, M.r⟩

def Respects (M : Str S D) (N : Str S E) (i : D → E) : Prop :=
  (∀ a, i (M.c a) = N.c a) ∧
  (∀ a x, M.u a x ↔ N.u a (i x)) ∧
  (∀ a, M.p a ↔ N.p a) ∧
  (∀ n a v, i (M.f n a v) = N.f n a (i ∘ v)) ∧
  (∀ n a v, M.r n a v ↔ N.r n a (i ∘ v))

structure Ren (S T : Sig) where
  c : S.c ↪ T.c
  u : S.u ↪ T.u
  p : S.p ↪ T.p
  f : ∀ n, S.f n ↪ T.f n
  r : ∀ n, S.r n ↪ T.r n

def reduct (i : Ren S T) (M : Str T D) : Str S D :=
  ⟨M.c ∘ i.c, M.u ∘ i.u, M.p ∘ i.p, fun n => M.f n ∘ i.f n, fun n => M.r n ∘ i.r n⟩

/-- A small stock of primitive tests per signature. The tests need no
syntactic presentation. Transport along injections includes renaming
and passage to larger vocabularies. -/
structure Basis where
  code : Sig → Type
  sat : ∀ S, code S → ∀ D : Type, Str S D → Prop
  iso : ∀ S a D E (M : Str S D) (N : Str S E) (e : D ≃ E),
    Respects M N e → (sat S a D M ↔ sat S a E N)
  rename : ∀ S T (i : Ren S T) (a : code S), ∃ b : code T,
    ∀ D (M : Str T D), sat T b D M ↔ sat S a D (reduct i M)

/-- Selecting a smaller vocabulary before evaluating a sentence matters,
for example when a new function does not preserve a relativizing domain. -/
structure PartSig (S : Sig) where
  c : Set S.c
  u : Set S.u
  p : Set S.p
  f : ∀ n, Set (S.f n)
  r : ∀ n, Set (S.r n)

def PartSig.sig (A : PartSig S) : Sig :=
  ⟨↥A.c, ↥A.u, ↥A.p, fun n => ↥(A.f n), fun n => ↥(A.r n)⟩

def Str.cut (M : Str S D) (A : PartSig S) : Str A.sig D :=
  ⟨fun a => M.c a.val, fun a => M.u a.val, fun a => M.p a.val,
    fun n a => M.f n a.val, fun n a => M.r n a.val⟩

/-- Presentation of nice logics by generators and finitary closure.
Any nice logic can take *all* its sentences as primitive tests. Closure
then adds no expressive power. Conversely the finite stages below give
a small type of sentences per vocabulary. Bijective renamings transport
subsignatures and lift over fresh symbols, and cut handles weakening.
Each operation preserves isomorphism invariance. Free variables are fresh
constants. Atomic function graphs suffice for all terms by existentially
naming their values. -/
inductive Step (S : Sig) (F : Sig → Type) : Type where
  | keep : F S → Step S F
  | eq : S.c → S.c → Step S F
  | pred : S.u → S.c → Step S F
  | prop : S.p → Step S F
  | graph (n : ℕ) : S.f n → (Fin (n+1) → S.c) → S.c → Step S F
  | rel (n : ℕ) : S.r n → (Fin (n+2) → S.c) → Step S F
  | neg : F S → Step S F
  | and : F S → F S → Step S F
  | ex : F S.addC → Step S F
  | cut (A : PartSig S) : F A.sig → Step S F
  | relativize : S.u → F S → Step S F
  | subst : F S.addC → F S.addU → Step S F

/-- Restriction is false if the selected subset is empty or is not a
substructure. To relativize along a fresh predicate, first use cut to
view the old sentence in the enlarged vocabulary. -/
def restrictSat (M : Str S D) (u : S.u) (P : ∀ X : Type, Str S X → Prop) : Prop :=
  let A := {x : D // M.u u x}
  Nonempty A ∧ ∃ B : Str S A, Respects B M Subtype.val ∧ P A B

def Stage (L : Basis) : ℕ → Sig → Type
  | 0 => L.code
  | k+1 => fun S => Step S (Stage L k)

variable {L : Basis}

def eval (L : Basis) : (k : ℕ) → (S : Sig) → Stage L k S → ∀ D : Type, Str S D → Prop
  | 0 => L.sat
  | k+1 => fun S a D M =>
    match (show Step S (Stage L k) from a) with
    | .keep b => eval L k S b D M
    | .eq b c => M.c b = M.c c
    | .pred b c => M.u b (M.c c)
    | .prop b => M.p b
    | .graph n b v c => M.f n b (M.c ∘ v) = M.c c
    | .rel n b v => M.r n b (M.c ∘ v)
    | .neg b => ¬ eval L k S b D M
    | .and b c => eval L k S b D M ∧ eval L k S c D M
    | .ex b => ∃ x, eval L k _ b D (M.name x)
    | .cut A b => eval L k _ b D (M.cut A)
    | .relativize u b => restrictSat M u (eval L k S b)
    | .subst b c => eval L k _ c D (M.expand (fun x => eval L k _ b D (M.name x)))

def memSig (n : ℕ) : Sig :=
  ⟨Fin n, Empty, Empty, fun _ => Empty, fun k => PLift (k = 0)⟩

def memStr (R : D → D → Prop) {n : ℕ} (v : Fin n → D) : Str (memSig n) D :=
  ⟨v, Empty.elim, Empty.elim, fun _ => Empty.elim, fun _ _ w => R (w 0) (w 1)⟩

noncomputable abbrev Level (o : Ordinal.{0}) : Type :=
  Shrink.{0} ↥(ZFSet.vonNeumann o)

noncomputable def member (o : Ordinal.{0}) (x y : Level o) : Prop :=
  let e := (equivShrink.{0} ↥(ZFSet.vonNeumann o)).symm
  (e x).val ∈ (e y).val

/-- All instances with parameters, evaluated on the actual rank segment. -/
def spectrum (φ : Sentence) (B : Basis) : Set Ordinal.{0} :=
  {o | ModelsZFC (Level o) (member o) ∧
    ∀ (n : ℕ) (k : ℕ) (a : Stage B k (memSig n).addC) (v : Fin n → Level o),
      Holds φ (Level o) (member o)
        (fun x => eval B k _ a (Level o) ((memStr (member o) v).name x))}

theorem main : ∃ φ : Sentence, Scheme φ ∧
    (∀ L : Basis, ∀ α : Ordinal.{0}, ∃ β ∈ spectrum φ L, α < β) ∧
    (∀ A : Set Ordinal.{0}, Stationary A → ∃ L : Basis, spectrum φ L ⊆ A) := by sorry

end OMA.S_mo_508574
