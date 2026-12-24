import Mathlib

/-!
# Probability of complete conversion of three kinds of objects

At each attempt an unordered pair of distinct current objects is chosen uniformly.
A permitted reaction replaces its two inputs by one object. An incompatible pair
leaves the state unchanged. The requested terminal state has exactly the original
number of complete triples and no other objects.
Source: https://mathoverflow.net/questions/301340/
-/

namespace OMA.S_mo_301340

open Filter
open scoped Topology

/-- Counts of the three singletons, three intermediate pairs and finished triples. -/
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : ℕ
  bc : ℕ
  ca : ℕ
  abc : ℕ
  deriving DecidableEq

def initial (n : ℕ) : State := ⟨n, n, n, 0, 0, 0, 0⟩

def target (n : ℕ) : State := ⟨0, 0, 0, 0, 0, 0, n⟩

def success (n : ℕ) (s : State) : ℕ := if s = target n then 1 else 0

/-- All unordered pairs of distinct current objects, including incompatible ones. -/
def pairs (s : State) : ℕ :=
  (s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc).choose 2

/-- Multiplicities of the six reactions AB, BC, CA, AB+C, BC+A, CA+B in that order. -/
def weight (s : State) : Fin 6 → ℕ
  | 0 => s.a * s.b
  | 1 => s.b * s.c
  | 2 => s.c * s.a
  | 3 => s.ab * s.c
  | 4 => s.bc * s.a
  | 5 => s.ca * s.b

def react (s : State) : Fin 6 → State
  | 0 => {s with a := s.a - 1, b := s.b - 1, ab := s.ab + 1}
  | 1 => {s with b := s.b - 1, c := s.c - 1, bc := s.bc + 1}
  | 2 => {s with c := s.c - 1, a := s.a - 1, ca := s.ca + 1}
  | 3 => {s with ab := s.ab - 1, c := s.c - 1, abc := s.abc + 1}
  | 4 => {s with bc := s.bc - 1, a := s.a - 1, abc := s.abc + 1}
  | 5 => {s with ca := s.ca - 1, b := s.b - 1, abc := s.abc + 1}

def active (s : State) : ℕ := ∑ j, weight s j

/-- One uniform pair draw. With no compatible pair the state is absorbing. -/
noncomputable def oneDraw (f : State → ℝ) (s : State) : ℝ :=
  if active s = 0 then f s else
    (((pairs s - active s : ℕ) : ℝ) * f s +
      ∑ j, (weight s j : ℝ) * f (react s j)) / (pairs s : ℝ)

/-- Probability of being in the successful state after exactly the given number of
draws, with the process held at its final state after it stops. -/
noncomputable def afterDraws (n : ℕ) : ℕ → State → ℝ
  | 0, s => success n s
  | t + 1, s => oneDraw (afterDraws n t) s

/-- Finite rational sum over compatible reaction histories. At each branching,
the coefficient of a reaction is its multiplicity divided by the total number
of compatible pairs. A terminal state contributes its success indicator. -/
def reactionSum (n : ℕ) : ℕ → State → ℚ
  | 0, s => success n s
  | t + 1, s => if active s = 0 then success n s else
    (∑ j, if weight s j = 0 then 0 else
      (weight s j : ℚ) * reactionSum n t (react s j)) / (active s : ℚ)

/-- Contribution of one prescribed reaction word. Once no reaction is possible,
the unique all-zero suffix records absorption and carries the terminal reward. -/
def pathWeight (n : ℕ) : (k : ℕ) → State → (Fin k → Fin 6) → ℚ
  | 0, s, _ => success n s
  | k + 1, s, w =>
    if active s = 0 then (if w = 0 then success n s else 0)
    else ((weight s (w 0) : ℚ) / active s) * pathWeight n k (react s (w 0)) (Fin.tail w)

/-- A finite sum of products of rational numbers over all six-letter words of length 2n. -/
def conversionProbability (n : ℕ) : ℚ :=
  ∑ w : Fin (2 * n) → Fin 6, pathWeight n (2 * n) (initial n) w

/-- Exact conversion probability for every initial multiplicity, both as a finite
path sum and in the form of a recurrence that can be evaluated state by state. -/
theorem main : ∀ n : ℕ,
    Tendsto (fun t => afterDraws n t (initial n)) atTop (𝓝 (conversionProbability n : ℝ)) ∧
    conversionProbability n = reactionSum n (2 * n) (initial n) := by
  sorry

end OMA.S_mo_301340
