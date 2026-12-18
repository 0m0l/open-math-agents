import Mathlib.Computability.PartrecCode

namespace OMA.S_mo_481051

open Encodable Denumerable Nat.Partrec

/-- A finite computation certificate consists of a time bound, an enumeration
index and finitely many signed oracle answers. -/
abbrev Cert := ℕ × ℕ × List (ℕ × Bool)

/-- Effectively open subsets of Cantor space. The nonzero program tags
enumerate basic cylinders by ordinary recursive programs, on an input
parameter paired with an enumeration index. Tag zero is a direct query. -/
def Emits (e : ℕ) (w : Cert) : Prop :=
  (e.unpair.1 = 0 ∧ w.2.2 = [(e.unpair.2, true)]) ∨
  (e.unpair.1 ≠ 0 ∧
    Code.evaln w.1 (ofNat Code (e.unpair.1 - 1)) (Nat.pair e.unpair.2 w.2.1) =
      some (encode w.2.2))

/-- A universal oracle halting set. A computation succeeds if one of the
enumerated finite sets of answers agrees with the oracle. -/
def jump (Y : Set ℕ) : Set ℕ :=
  {e | ∃ w : Cert, Emits e w ∧ ∀ q ∈ w.2.2, (q.1 ∈ Y ↔ q.2 = true)}

/-- Turing reducibility in its equivalent two-sided enumeration form.
Both membership and nonmembership are semidecidable relative to Y.
For an oracle machine, enumerate the finite signed transcripts leading to each
output, using its fixed program tag and the input as parameters. Conversely,
search both enumerations in parallel, checking each transcript against Y. -/
def TuringLe (X Y : Set ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
    (∀ n, n ∈ X ↔ f n ∈ jump Y) ∧ (∀ n, n ∉ X ↔ g n ∈ jump Y)

def ArithLe (X Y : Set ℕ) : Prop := ∃ d : ℕ, TuringLe X (jump^[d] Y)

def ArithLt (X Y : Set ℕ) : Prop := ArithLe X Y ∧ ¬ ArithLe Y X

def ArithEquiv (X Y : Set ℕ) : Prop := ArithLe X Y ∧ ArithLe Y X

/-- The effective join of all finite Turing jumps, starting at the oracle. -/
def omegaJump (Y : Set ℕ) : Set ℕ :=
  {p | p.unpair.2 ∈ jump^[p.unpair.1] Y}

/-- Construct an incomplete arithmetically high degree below the first
arithmetic jump of the empty set. The proof is to give a direct construction. -/
theorem main :
    ∃ X : Set ℕ, ArithLt X (omegaJump ∅) ∧
      ArithEquiv (omegaJump X) (omegaJump (omegaJump ∅)) := by sorry

end OMA.S_mo_481051
