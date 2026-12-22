import Mathlib
/-! # A SAT test for extension of partial rank-three signs
Source: https://mathoverflow.net/questions/76657

`rank = false` tests exactly the displayed extension condition in the question.
`rank = true` additionally imposes the usual alternating and nonzero axioms.
The indexed CNF uses three one-hot bits per ordered triple, supplied-value
unit clauses, and at most 3^6 blocking clauses per quintuple. Alternation
uses binary blocking clauses; nondegeneracy uses one positive clause.
All index sets are finite and all clause-generation tests are decidable.
-/
namespace OMA.S_mo_76657
abbrev Sign := Fin 3
abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
def val (s : Sign) : Int := (s : Nat) - 1
def good (p : Fin 6 → Sign) : Prop :=
  let x := val (p 0) * val (p 1)
  let y := -(val (p 2) * val (p 3))
  let z := val (p 4) * val (p 5)
  ((x = -1 ∨ y = -1 ∨ z = -1) ∧ (x = 1 ∨ y = 1 ∨ z = 1)) ∨
    (x = 0 ∧ y = 0 ∧ z = 0)
def slots {n : Nat} (k a b c d : Fin n) : Fin 6 → Triple n :=
  ![(k,a,b), (k,c,d), (k,a,c), (k,b,d), (k,a,d), (k,b,c)]
def alternating {n : Nat} (g : Triple n → Sign) : Prop :=
  (∀ a b c, (a = b ∨ a = c ∨ b = c) → val (g (a,b,c)) = 0) ∧
  (∀ a b c, val (g (b,a,c)) = - val (g (a,b,c))) ∧
  (∀ a b c, val (g (a,c,b)) = - val (g (a,b,c)))
def extension {n : Nat} (rank : Bool) (f : Triple n → Option Sign)
    (g : Triple n → Sign) : Prop :=
  (∀ t s, f t = some s → g t = s) ∧
  (∀ k a b c d, a ≠ k → b ≠ k → c ≠ k → d ≠ k →
    good (fun i => g (slots k a b c d i))) ∧
  (rank = true → alternating g ∧ ∃ t, val (g t) ≠ 0)
def rankClauses {n : Nat} (B : Triple n → Sign → Bool) : Prop :=
  (∀ a b c s, (a = b ∨ a = c ∨ b = c) → val s ≠ 0 → B (a,b,c) s = false) ∧
  (∀ a b c s r, val r ≠ -val s → B (a,b,c) s = false ∨ B (b,a,c) r = false) ∧
  (∀ a b c s r, val r ≠ -val s → B (a,b,c) s = false ∨ B (a,c,b) r = false) ∧
  (∃ t s, val s ≠ 0 ∧ B t s = true)
/-- Finitely indexed CNF satisfaction. Quantifiers over signs in positive
clauses mean finite disjunctions, not extra propositional variables. -/
def sat {n : Nat} (rank : Bool) (f : Triple n → Option Sign)
    (B : Triple n → Sign → Bool) : Prop :=
  (∀ t, ∃ s, B t s = true) ∧
  (∀ t s r, s ≠ r → B t s = false ∨ B t r = false) ∧
  (∀ t s, f t = some s → B t s = true) ∧
  (∀ k a b c d, a ≠ k → b ≠ k → c ≠ k → d ≠ k →
    ∀ p : Fin 6 → Sign, ¬ good p →
      ∃ i, B (slots k a b c d i) (p i) = false) ∧
  (rank = true → rankClauses B)
theorem main : ∀ (n : Nat) (rank : Bool) (f : Triple n → Option Sign),
    (∃ B, sat rank f B) ↔ ∃ g, extension rank f g := by sorry
end OMA.S_mo_76657
