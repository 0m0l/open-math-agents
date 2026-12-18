import Mathlib

/-!
# A least upper bound that is a noncomputable real

Source: https://mathoverflow.net/questions/218868

The question asks for a specific noncomputable real defined without concepts from computability
theory, preferably as an extremum in geometry. The author's comment corrects the illustrative
universal-cover question to ask about diameters. The claim formalized here gives an example on
the real line, following the suggestion in Hamkins's comment to encode truth in the digits.

Take the first-order arithmetic of natural numbers with equality, order, the square-shell pairing
bijection and its projections, successor, and Gödel's remainder function. All of these operations
are defined by elementary arithmetic. Code each formula by its finite construction tree. At
position `pair c a`, keep a segment of length `4^(-(pair c a + 1))` exactly when the formula
of code `c` is true at input `a`. Concatenate the retained segments in order, using only
positions below a finite cutoff. The least upper bound of the resulting lengths is noncomputable.

A real here is computable if a computable sequence of dyadic approximations has absolute error
at most `2^(-k)` at precision `k`. Natural numerators suffice for this nonnegative length:
clipping negative approximations to zero cannot increase their error.
-/

namespace OMA.S_mo_218868

/-- Arithmetic terms with one natural-number input, which can hold a tuple by pairing. -/
inductive Term where
  | input
  | zero
  | succ (t : Term)
  | left (t : Term)
  | right (t : Term)
  | pair (s t : Term)
  | beta (s t : Term)

def Term.value : Term → ℕ → ℕ
  | .input, a => a
  | .zero, _ => 0
  | .succ t, a => t.value a + 1
  | .left t, a => (t.value a).unpair.1
  | .right t, a => (t.value a).unpair.2
  | .pair s t, a => Nat.pair (s.value a) (t.value a)
  | .beta s t, a => Nat.beta (s.value a) (t.value a)

def Term.code : Term → ℕ
  | .input => Nat.pair 0 0
  | .zero => Nat.pair 1 0
  | .succ t => Nat.pair 2 t.code
  | .left t => Nat.pair 3 t.code
  | .right t => Nat.pair 4 t.code
  | .pair s t => Nat.pair 5 (Nat.pair s.code t.code)
  | .beta s t => Nat.pair 6 (Nat.pair s.code t.code)

/-- A quantifier pairs the old input with the quantified number. -/
inductive Formula where
  | eq (s t : Term)
  | lt (s t : Term)
  | conj (p q : Formula)
  | neg (p : Formula)
  | ex (p : Formula)
  | all (p : Formula)
  | subst (p : Formula) (t : Term)

def Formula.holds : Formula → ℕ → Prop
  | .eq s t, a => s.value a = t.value a
  | .lt s t, a => s.value a < t.value a
  | .conj p q, a => p.holds a ∧ q.holds a
  | .neg p, a => ¬ p.holds a
  | .ex p, a => ∃ b, p.holds (Nat.pair a b)
  | .all p, a => ∀ b, p.holds (Nat.pair a b)
  | .subst p t, a => p.holds (t.value a)

def Formula.code : Formula → ℕ
  | .eq s t => Nat.pair 0 (Nat.pair s.code t.code)
  | .lt s t => Nat.pair 1 (Nat.pair s.code t.code)
  | .conj p q => Nat.pair 2 (Nat.pair p.code q.code)
  | .neg p => Nat.pair 3 p.code
  | .ex p => Nat.pair 4 p.code
  | .all p => Nat.pair 5 p.code
  | .subst p t => Nat.pair 6 (Nat.pair p.code t.code)

def retained (i : ℕ) : Prop :=
  ∃ p : Formula, p.code = i.unpair.1 ∧ p.holds i.unpair.2

noncomputable def digit (i : ℕ) : ℕ :=
  @ite ℕ (retained i) (Classical.propDecidable _) 1 0

/-- The integer whose base-four digits are the first `n` retention bits. -/
noncomputable def digitsValue : ℕ → ℕ
  | 0 => 0
  | n + 1 => 4 * digitsValue n + digit n

noncomputable def length (n : ℕ) : ℝ :=
  (digitsValue n : ℝ) / 4 ^ n

noncomputable def totalLength : ℝ :=
  sSup (Set.range length)

def DyadicComputable (x : ℝ) : Prop :=
  ∃ q : ℕ → ℕ, Computable q ∧
    ∀ k, |(q k : ℝ) - (2 : ℝ) ^ k * x| ≤ 1

theorem main : IsLUB (Set.range length) totalLength ∧ ¬ DyadicComputable totalLength := by
  sorry

end OMA.S_mo_218868
