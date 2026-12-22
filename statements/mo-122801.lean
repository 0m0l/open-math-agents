import Mathlib

/-!
# Untangling entwined rigid chains in 3-space

Source: https://mathoverflow.net/questions/122801
Question by Joseph O'Rourke (2013), MathOverflow, CC BY-SA.
Credit: @EHRobinson

Q1 asks for a bound depending only on the number of segments per chain.
Q2 asks for separable examples with a quadratic lower bound on the required
number of moves, in the usual worst-case asymptotic sense. Q3 asks both
questions again with translations as the only moves. The four conjuncts
of the statement are the respective affirmative answers.
-/

namespace OMA.S_mo_122801

abbrev Point := Fin 3 → ℝ

/-- Parameterize edge i between consecutive vertices, from t = 0 to t = 1. -/
noncomputable def edge {n : ℕ} (v : Fin (n + 1) → Point) (i : Fin n) (t : ℝ) : Point :=
  AffineMap.lineMap (v i.castSucc) (v i.succ) t

/-- A simple path of n segments. Equal points must have equal global path
parameters. The two descriptions of a joint both have parameter i + 1. -/
structure Chain (n : ℕ) where
  vertex : Fin (n + 1) → Point
  simple : ∀ (i j : Fin n) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    edge vertex i s = edge vertex j t → (i.val : ℝ) + s = (j.val : ℝ) + t

/-- All points on all the closed segments, including their endpoints. -/
def Chain.trace {n : ℕ} (a : Chain n) : Set Point :=
  {x | ∃ (i : Fin n) (t : ℝ), t ∈ Set.Icc 0 1 ∧ x = edge a.vertex i t}

/-- Rodrigues' rotation through angle α about the line through o with unit direction u. -/
noncomputable def rotate (o u : Point) (α : ℝ) (x : Point) : Point :=
  let v := x - o
  o + Real.cos α • v + Real.sin α • crossProduct u v +
    ((1 - Real.cos α) * dotProduct u v) • u

/-- A whole-body motion over the unit time interval. Its displacement vector
or its axis and total signed angle are fixed for the duration of the move. -/
def AllowedMotion (allowRotations : Bool) (f : ℝ → Point → Point) : Prop :=
  (∃ v : Point, ∀ t x, f t x = x + t • v) ∨
  (allowRotations = true ∧ ∃ (o u : Point) (θ : ℝ), dotProduct u u = 1 ∧
    ∀ t x, f t x = rotate o u (t * θ) x)

/-- Move a while b is stationary. Their traces must be disjoint at every instant. -/
def MovesOne (allowRotations : Bool) (a b a' : Set Point) : Prop :=
  ∃ f : ℝ → Point → Point, AllowedMotion allowRotations f ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Disjoint (f t '' a) b) ∧ a' = f 1 '' a

abbrev Configuration := Set Point × Set Point

/-- Either chain may be chosen at each step. -/
def Step (allowRotations : Bool) (p q : Configuration) : Prop :=
  (MovesOne allowRotations p.1 p.2 q.1 ∧ q.2 = p.2) ∨
  (MovesOne allowRotations p.2 p.1 q.2 ∧ q.1 = p.1)

/-- An oriented plane with the two chains in opposite open half-spaces. -/
def PlaneSeparated (p : Configuration) : Prop :=
  ∃ (w : Point) (b : ℝ), w ≠ 0 ∧
    (∀ x ∈ p.1, dotProduct w x < b) ∧ (∀ y ∈ p.2, b < dotProduct w y)

/-- A collision-free sequence of exactly k moves ending in plane separation.
Zero moves suffice when the starting configuration is already separated. -/
def SeparatesIn (allowRotations : Bool) : ℕ → Configuration → Prop
  | 0, p => PlaneSeparated p
  | k + 1, p => ∃ q, Step allowRotations p q ∧ SeparatesIn allowRotations k q

/-- Q1. Choose the bound before seeing the geometry of the two chains. -/
def UniformBound (allowRotations : Bool) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ bound : ℕ, ∀ a b : Chain n,
    let p : Configuration := (a.trace, b.trace)
    (∃ k, SeparatesIn allowRotations k p) → ∃ k ≤ bound, SeparatesIn allowRotations k p

/-- Q2. For each sufficiently large n, some separable pair forces at least
c n² moves in every successful sequence, for the same positive constant c. -/
def QuadraticExamples (allowRotations : Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∃ a b : Chain n,
    let p : Configuration := (a.trace, b.trace)
    (∃ k, SeparatesIn allowRotations k p) ∧
      ∀ k, SeparatesIn allowRotations k p → c * (n : ℝ) ^ 2 ≤ (k : ℝ)

/-- Q1 and Q2 with translations and rotations, followed by their translations-only forms (Q3). -/
theorem main :
    (UniformBound true ∧ QuadraticExamples true) ∧
    (UniformBound false ∧ QuadraticExamples false) := by
  sorry

end OMA.S_mo_122801
