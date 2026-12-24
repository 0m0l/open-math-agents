import Mathlib

namespace OMA.S_mo_445856
namespace SecondArithmetic

abbrev RealSet := Set ℕ
abbrev Family := Set RealSet

-- Contexts count number and set variables separately.
inductive Term (n : ℕ) where
  | var : Fin n → Term n
  | zero : Term n
  | one : Term n
  | add : Term n → Term n → Term n
  | mul : Term n → Term n → Term n

def Term.eval {n : ℕ} (a : Fin n → ℕ) : Term n → ℕ
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .add s t => s.eval a + t.eval a
  | .mul s t => s.eval a * t.eval a

-- Negation, conjunction and existential quantification suffice.
inductive Formula : ℕ → ℕ → Type where
  | eq {n m} : Term n → Term n → Formula n m
  | lt {n m} : Term n → Term n → Formula n m
  | mem {n m} : Term n → Fin m → Formula n m
  | setEq {n m} : Fin m → Fin m → Formula n m
  | neg {n m} : Formula n m → Formula n m
  | conj {n m} : Formula n m → Formula n m → Formula n m
  | exNum {n m} : Formula (n+1) m → Formula n m
  | exSet {n m} : Formula n (m+1) → Formula n m

def Formula.holds (S : Family) {n m : ℕ} (a : Fin n → ℕ) (b : Fin m → RealSet) :
    Formula n m → Prop
  | .eq s t => s.eval a = t.eval a
  | .lt s t => s.eval a < t.eval a
  | .mem t i => t.eval a ∈ b i
  | .setEq i j => b i = b j
  | .neg p => ¬ p.holds S a b
  | .conj p q => p.holds S a b ∧ q.holds S a b
  | .exNum p => ∃ k : ℕ, p.holds S (Fin.cons k a) b
  | .exSet p => ∃ X ∈ S, p.holds S a (Fin.cons X b)

abbrev Sentence := Formula 0 0

def Models (S : Family) (p : Sentence) : Prop :=
  p.holds S Fin.elim0 Fin.elim0

def Elementary (S : Family) : Prop :=
  S.Nonempty ∧ ∀ (n m : ℕ) (a : Fin n → ℕ) (b : Fin m → RealSet),
    (∀ i, b i ∈ S) → ∀ p : Formula n m,
      p.holds S a b ↔ p.holds Set.univ a b

noncomputable def oracle (X : RealSet) : ℕ →. ℕ := by
  classical
  exact fun k => Part.some (if k ∈ X then 1 else 0)

def join (X Y : RealSet) : RealSet :=
  {k | (∃ i ∈ X, k = 2*i) ∨ (∃ i ∈ Y, k = 2*i+1)}

def TuringIdeal (I : Family) : Prop :=
  I.Nonempty ∧
  (∀ X ∈ I, ∀ Y, TuringReducible (oracle Y) (oracle X) → Y ∈ I) ∧
  (∀ X ∈ I, ∀ Y ∈ I, join X Y ∈ I)

def extension (S : Family) (r : RealSet) : Family :=
  {X | ∀ I : Family, TuringIdeal I → S ⊆ I → r ∈ I → X ∈ I}

def OneEntails (p q : Sentence) : Prop :=
  ∀ S : Family, S.Countable → Elementary S → ∀ r : RealSet,
    Models (extension S r) p → Models (extension S r) q

-- The cone clause of the post quantifies over every countable omega-model
-- of p containing r. Membership of r ensures a nonempty set sort.
-- A convention imposing RCA₀ in addition to p would require TuringIdeal S here.
def ConeEntails (p q : Sentence) : Prop :=
  ∃ r : RealSet, ∀ S : Family, S.Countable → r ∈ S → Models S p → Models S q

end SecondArithmetic

open SecondArithmetic

theorem main : ∀ p q : Sentence, OneEntails p q ↔ ConeEntails p q := by sorry

end OMA.S_mo_445856
