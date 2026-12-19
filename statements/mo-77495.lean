import Mathlib

/-!
# A pure-equality theory with a busy-beaver finite spectrum

Source: https://mathoverflow.net/questions/77495

For each positive state count use the finite pool of all one-tape,
two-symbol, deterministic Turing machines of that size, running from a blank
two-way infinite tape. For every positive time bound b by which every
eventually halting machine in the pool has halted, take the first-order
sentence "there are at most b elements" as an axiom. This specifies a set of
ordinary first-order sentences. Its membership criterion is metamathematical.
The question does not require an effective enumeration of the axioms.

The models have a largest finite size, attained by an actual model, and there
is always a one-element model. Any explicit numerical upper bound on their
sizes gives a bounded simulation deciding exactly which machines halt.

In particular take 7,910 states. Yedidia and Aaronson, "A Relatively Small
Turing Machine Whose Behavior Is Independent of Set Theory"
(https://arxiv.org/abs/1605.04343), give an explicit binary machine of that
size whose nonhalting cannot be proved in consistent ZFC. Under the intended
nonhalting assumption, a ZFC proof of any particular numeral bound would
yield the missing nonhalting proof by a finite computation. The mathematical
claim below proves the spectrum and bounded-simulation equivalence; the
metamathematical application uses their published machine.
-/

namespace OMA.S_mo_77495

open FirstOrder Language

-- The parameter q is one less than the number of nonhalting states.
abbrev Machine (q : ℕ) := Fin (q+1) × Bool → Option (Fin (q+1) × Bool × Bool)

structure Config (q : ℕ) where
  state : Fin (q+1)
  left : List Bool
  scan : Bool
  right : List Bool

def blank (q : ℕ) : Config q := ⟨0, [], false, []⟩

def step {q : ℕ} (M : Machine q) (c : Config q) : Option (Config q) := do
  let (s, w, goRight) ← M (c.state, c.scan)
  if goRight then
    return ⟨s, w :: c.left, c.right.headD false, c.right.tail⟩
  else
    return ⟨s, c.left.tail, c.left.headD false, w :: c.right⟩

def run {q : ℕ} (M : Machine q) : ℕ → Option (Config q)
  | 0 => some (blank q)
  | t+1 => (run M t).bind (step M)

def Halts {q : ℕ} (M : Machine q) : Prop := ∃ t, (run M t).isNone = true

def good (q b : ℕ) : Prop :=
  1 ≤ b ∧ ∀ M : Machine q, Halts M → (run M b).isNone = true

def cutoff (b : ℕ) : Language.empty.Sentence :=
  (Sentence.cardGe Language.empty (b+1)).not

def theory (q : ℕ) : Language.empty.Theory :=
  {φ | ∃ b, good q b ∧ φ = cutoff b}

def Models (q : ℕ) (X : Type*) : Prop :=
  letI : Language.empty.Structure X := Language.emptyStructure
  X ⊨ theory q

theorem main :
    (∀ q : ℕ, Models q (Fin 1) ∧
      (∃ B : ℕ, 0 < B ∧ Models q (Fin B) ∧
        ∀ X : Type, Models q X ↔ Cardinal.mk X ≤ B) ∧
      (∀ X : Type, Models q X → Finite X) ∧
      (∀ b : ℕ, (∀ X : Type, Models q X → Cardinal.mk X ≤ b) ↔ good q b)) ∧
    (∀ b : ℕ, (∀ X : Type, Models 7909 X → Cardinal.mk X ≤ b) →
      ∀ M : Machine 7909, Halts M ↔ (run M b).isNone = true) := by
  sorry

end OMA.S_mo_77495
