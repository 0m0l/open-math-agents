import Mathlib

/-!
# Extremal turning walks in real line arrangements
Source: Joseph O'Rourke, https://mathoverflow.net/questions/312375
Formalization: @seionwon. The crossing-order search and the small examples
computed by brownjasonlee on the project board motivate this all-n formulation.

Rotate coordinates so that no line is vertical. Slopes are distinct and no
three lines are concurrent. State (i,j) is the crossing with j, about to move
along line i. Each direction has probability 1/2. At the next crossing the
walk must switch lines; a missing neighbour escapes in that step. At the
initial crossing the two outgoing lines are equiprobable. Revisiting either
incidence of the starting crossing counts as a return.

The two requested extremal classes are given by a finite crossing-order test.
For each realizable table, rational matrix inversion supplies its scores. In
the definition of the competing geometric scores, successive first-step
iterations give the actual finite-horizon return probabilities and truncated
mean exit times. The theorem identifies their limits and all optimizers.
Realizability of a fixed table is a finite real polynomial feasibility test
after clearing the nonzero slope differences. Enumeration may be expensive.
-/

namespace OMA.S_mo_312375
open Filter
noncomputable section

abbrev Inc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}
abbrev Table (n : ℕ) := Inc n → Bool → Option (Inc n)

def flip {n} (s : Inc n) : Inc n := ⟨(s.1.2,s.1.1),Ne.symm s.2⟩

structure Lines (n : ℕ) where
  slope : Fin n → ℝ
  intercept : Fin n → ℝ

def abscissa {n} (a : Lines n) (s : Inc n) : ℝ :=
  (a.intercept s.1.2 - a.intercept s.1.1) / (a.slope s.1.1 - a.slope s.1.2)

def Simple {n} (a : Lines n) : Prop :=
  Function.Injective a.slope ∧ ∀ s t : Inc n, s.1.1 = t.1.1 →
    abscissa a s = abscissa a t → s = t

def candidates {n} (a : Lines n) (s : Inc n) (right : Bool) : Finset (Inc n) := by
  classical
  exact Finset.univ.filter fun t => t.1.2 = s.1.1 ∧
    (if right then abscissa a s < abscissa a t else abscissa a t < abscissa a s)

def table {n} (a : Lines n) : Table n := fun s right => by
  classical
  let S := candidates a s right
  exact if h : S.Nonempty then
    some (S.exists_min_image (fun t => if right then abscissa a t else -abscissa a t) h).choose
  else none

def possible (n : ℕ) : Finset (Table n) := by
  classical
  exact Finset.univ.filter fun t => ∃ a : Lines n, Simple a ∧ table a = t

def extend {S K : Type*} [Zero K] (f : S → K) : Option S → K
  | none => 0
  | some x => f x

def mean {S K : Type*} [DivisionRing K] (t : S → Bool → Option S) (f : S → K) (s : S) : K :=
  (extend f (t s false) + extend f (t s true)) / 2

def transitions {n} (t : Table n) : Matrix (Inc n) (Inc n) ℚ := fun s j =>
  mean t (fun u => if u = j then (1:ℚ) else 0) s

def solve {n} (t : Table n) (reward : Inc n → ℚ) : Inc n → ℚ :=
  (1 - transitions t)⁻¹.mulVec reward

def target {n} (v u : Inc n) : Bool := decide (u = v ∨ u = flip v)

def avoid {n} (t : Table n) (v : Inc n) : Table n := fun s b =>
  (t s b).bind fun u => if target v u then none else some u

def hitReward {n} (t : Table n) (v : Inc n) : Inc n → ℚ :=
  mean t (fun u => if target v u then 1 else 0)

def start {n K} [DivisionRing K] (v : Inc n) (f : Inc n → K) : K := (f v + f (flip v)) / 2

def exitQ {n} (t : Table n) (v : Inc n) : ℚ := start v (solve t (fun _ => 1))
def returnQ {n} (t : Table n) (v : Inc n) : ℚ := start v (solve (avoid t v) (hitReward t v))

def iterate {n} (t : Table n) (reward : Inc n → ℚ) : ℕ → Inc n → ℝ
  | 0 => fun _ => 0
  | k+1 => fun s => (reward s : ℝ) + mean t (iterate t reward k) s

def exitAt {n} (a : Lines n) (v : Inc n) (k : ℕ) : ℝ :=
  start v (iterate (table a) (fun _ => 1) k)

def returnAt {n} (a : Lines n) (v : Inc n) (k : ℕ) : ℝ :=
  start v (iterate (avoid (table a) v) (hitReward (table a) v) k)

def returnWinners (n : ℕ) : Finset (Table n × Inc n) := by
  classical
  exact ((possible n) ×ˢ Finset.univ).filter fun p =>
    ∀ t ∈ possible n, ∀ v : Inc n, returnQ t v ≤ returnQ p.1 p.2

def escapeWinners (n : ℕ) : Finset (Table n) := by
  classical
  exact (possible n).filter fun t =>
    ∀ u ∈ possible n, ∀ v : Inc n, ∃ w : Inc n, exitQ t v ≤ exitQ u w

theorem main : ∀ (n : ℕ), 2 ≤ n →
    (returnWinners n).Nonempty ∧ (escapeWinners n).Nonempty ∧
    ∀ a : Lines n, Simple a →
    (∀ v : Inc n,
      Tendsto (exitAt a v) atTop (nhds (exitQ (table a) v : ℝ)) ∧
      Tendsto (returnAt a v) atTop (nhds (returnQ (table a) v : ℝ))) ∧
    (∀ v : Inc n, (table a, v) ∈ returnWinners n ↔
      ∀ b : Lines n, Simple b → ∀ w : Inc n,
        (⨆ k, returnAt b w k) ≤ ⨆ k, returnAt a v k) ∧
    (table a ∈ escapeWinners n ↔
      ∀ b : Lines n, Simple b → ∀ v : Inc n, ∃ w : Inc n,
        (⨆ k, exitAt a v k) ≤ ⨆ k, exitAt b w k) := by
  sorry

end
end OMA.S_mo_312375
