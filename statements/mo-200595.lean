import Mathlib

/-!
# Identities of the operation of forcing iteration

Source: https://mathoverflow.net/questions/200595/what-algebraic-identities-does-the-iteration-of-forcing-operation-satisfy
Credit: @Cameron-Lyons

Exactly associativity and its consequences, assuming ZFC consistent.
Thus no free magma even on one letter, but there is a free semigroup
on countably many letters. Even a four-element atomic algebra suffices
for a free semigroup on one generator.

We state the algebraic calculation on full name presentations and
the separation result on explicit Boolean completions. The standard
metatheoretic reduction for nonprovability is to test in V=L, available
relative to consistency of ZFC. Only the initial universe needs V=L.
Each generator i uses the parameter-free definition in the CURRENT
universe: read the largest n with the constructible aleph_n countable,
then collapse the constructible aleph_(pair(n,i)+1) to countable size.
If there is no largest n, use the trivial algebra. Always specify all
algebras isomorphic to the regular open completion. No parameters from
a previously visited universe are used. The constructible ordinals in
this test are the fixed ground alephs K n of the calculation below.

For a prefix of the iteration, the choice of the next factor must
actually be forced. This is checked using decision tables for
surjections from ω below arbitrary conditions. Once the index is
decided, the finite words in a fixed ordinal are absolute, so the
ordinary product is a dense presentation of the next two-step
iteration. Conditions are recorded in reverse chronological order.
The completion is represented by the regular open cuts, ordered by
inclusion. Order isomorphism is equivalent to complete Boolean
isomorphism. No identification merely by having the same extensions
is used.
-/

namespace OMA.S_mo_200595

open Set Function Cardinal
open scoped Cardinal Classical

noncomputable section

/-- Name calculation for reassociation. B is the first algebra, C and D
index full lists of names for elements at the second and third levels.
Use the usual two-step translation of names, so a third-level name
can be read as a name over B*C or as a B-name for a C-name. Repetitions
are allowed. A full list can always be taken to be a set, by mixing
names from the named underlying set. -/
def preTruth {B T : Type} [CompleteBooleanAlgebra B] (r : T → T → B) :=
  (∀ x, r x x = ⊤) ∧ ∀ x y z, r x y ⊓ r y z ≤ r x z

/-- Quotient by truth-one equality, represented by principal downsets. -/
def down {B C : Type} [CompleteBooleanAlgebra B] (r : C → C → B) (y : C) :=
  {x | r x y = ⊤}

/-- For (B*C)*D the comparison has to be the top of the *descended*
second algebra. v names the C-valued comparisons of D-names. -/
def outside {B C D : Type} [CompleteBooleanAlgebra B] (r : C → C → B)
    (v : D → D → C) (d : D) : Set D :=
  {x | down r (v x d) = Set.univ}

/-- For B*(C*D) take the principal downsets internally. Membership
means the comparison value is top in C, checked with B-valued truth.
These B-valued subsets are actual representatives of the descent. -/
def inside {B C D : Type} [CompleteBooleanAlgebra B] (r : C → C → B)
    (one : C) (v : D → D → C) (d : D) : D → B :=
  fun x => r one (v x d)

def reassociation : Prop :=
  ∀ (B C D : Type) [CompleteBooleanAlgebra B] (r : C → C → B)
    (one : C) (v : D → D → C), preTruth r → (∀ x, r x one = ⊤) →
    preTruth (fun x y => r one (v x y)) →
    Nonempty (range (outside r v) ≃o range (inside r one v))

/-- The fixed sequence of ground initial ordinals. -/
def sizeAt (n : ℕ) : Cardinal.{0} := ℵ_ (n : Ordinal.{0})
abbrev K (n : ℕ) := (sizeAt n).ord.ToType

def Cond : List ℕ → Type
  | [] => Unit
  | n :: h => List (K n) × Cond h

def after : (h : List ℕ) → Cond h → Cond h → Prop
  | [], _, _ => True
  | n :: h, p, q =>
    (show List (K n) × Cond h from p).1 <+: (show List (K n) × Cond h from q).1 ∧
    after h (show List (K n) × Cond h from p).2 (show List (K n) × Cond h from q).2

/-- Forcing a surjection from ω onto a ground set, by a table of
persistent positive decisions with dense domain and range. -/
def collapsed (h : List ℕ) (p : Cond h) (n : ℕ) : Prop :=
  ∃ u : Cond h → ℕ → K n → Prop,
    (∀ q r, after h q r → ∀ i x, u q i x → u r i x) ∧
    ∀ q, after h p q →
      (∀ i x y, u q i x → u q i y → x = y) ∧
      (∀ i, ∃ r, after h q r ∧ ∃ x, u r i x) ∧
      (∀ x, ∃ r, after h q r ∧ ∃ i, u r i x)

def marker (h : List ℕ) (n : ℕ) : Prop :=
  ∀ p : Cond h, ∀ j, collapsed h p j ↔ j ≤ n

def readIndex (h : List ℕ) : ℕ :=
  if g : ∃ n, marker h n then g.choose else 0

def addLetter (h : List ℕ) (i : ℕ) : List ℕ :=
  (Nat.pair (readIndex h) i + 1) :: h

inductive Term
  | var (i : ℕ)
  | mul (u v : Term)

def letters : Term → List ℕ
  | .var i => [i]
  | .mul t u => letters t ++ letters u

def stages : Term → List ℕ → List ℕ
  | .var i, h => addLetter h i
  | .mul t u, h => stages u (stages t h)

def regular (h : List ℕ) (s : Set (Cond h)) : Prop :=
  ∀ p, p ∈ s ↔ ∀ q, after h p q → ∃ r, after h q r ∧ r ∈ s

abbrev RO (h : List ℕ) := {s : Set (Cond h) // regular h s}

/-- n iterations of the four-element algebra. The independent binary
lotteries have the discrete space of histories as their dense atoms. -/
abbrev Toss (n : ℕ) := Set (Fin n → Bool)

theorem main :
    reassociation ∧
    (∀ w : List ℕ, ∃ n, marker (w.foldl addLetter []) n) ∧
    (∀ s t, Nonempty (RO (stages s []) ≃o RO (stages t [])) ↔ letters s = letters t) ∧
    (∀ m n, Nonempty (Toss m ≃o Toss n) ↔ m = n) ∧
    #(Toss 1) = 4 ∧ #(Toss 1) ≤ 𝔠 := by
  sorry

end

end OMA.S_mo_200595
