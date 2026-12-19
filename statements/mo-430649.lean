import Mathlib

namespace OMA.S_mo_430649

open Turing

structure Instruction (n : ℕ) where
  write : Bool
  move : Dir
  next : Option (Fin n)

abbrev Machine (n : ℕ) := Fin n × Bool → Instruction n

def writeOnes {n : ℕ} (M : Machine n) : ℕ :=
  (Finset.univ.filter fun p => (M p).write = true).card

abbrev Config (n : ℕ) := Option (Fin n) × Tape Bool

def step {n : ℕ} (M : Machine n) : Config n → Config n
  | (none, tape) => (none, tape)
  | (some q, tape) =>
    let i := M (q, tape.head)
    let written : Tape Bool := { tape with head := i.write }
    (i.next, Tape.move i.move written)

def haltsAfter {n : ℕ} (M : Machine n) (start : Fin n) (t : ℕ) : Prop :=
  let initial : Config n := (some start, ⟨false, ListBlank.mk [], ListBlank.mk []⟩)
  ((step M)^[t] initial).1 = none ∧
    ∀ s < t, ((step M)^[s] initial).1 ≠ none

def hasComputableBound (k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Computable f ∧
    ∀ (n : ℕ) (M : Machine n), writeOnes M ≤ k →
      ∀ (start : Fin n) (t : ℕ), haltsAfter M start t → t ≤ f n

theorem main : ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, hasComputableBound k ↔ k ≤ K := by sorry

end OMA.S_mo_430649
