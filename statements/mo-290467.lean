import Mathlib.Data.Rat.Encodable
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Rat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Encodable.Pi

/-!
# How many exponentials are required for a given special unitary matrix?

Source: https://mathoverflow.net/questions/290467 (Benjamin)
Credit: @samuelkahessay

The first question asks for the minimum length of an exact product.
For the displayed form use even lengths and alternate a, b starting with a.
For the number of individual factors allow every word. Zero times are allowed.

The formula tests only products at rational times. A single bound on the times
must work at all precisions, since approximating a target with unbounded times
need not give an exact representation. At a successful length the recursive
formula recovers coefficients with a geometric error bound. These are countable
tests, with no claim of a terminating decision procedure for arbitrary real inputs.
-/

open Filter Topology
open scoped Matrix.Norms.Operator

namespace OMA.S_mo_290467
noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Times (m : ℕ) := Fin m → ℝ

variable {n m : ℕ}

def product (a b : Mat n) (w : Fin m → Bool) (t : Times m) : Mat n :=
  ((List.finRange m).map fun i =>
    NormedSpace.exp (t i • (if w i then a else b))).prod

def probe (m j : ℕ) : Times m :=
  fun i => (((Encodable.decode j : Option (Fin m → ℚ)).getD 0) i : ℝ)

def hit (F : Times m → Mat n) (G : Mat n) (c : Times m) (r : ℝ) : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, dist (probe m j) c < r ∧ dist G (F (probe m j)) < 1 / (k + 1 : ℝ)

def radius (R k : ℕ) : ℝ := (R + 1 : ℝ) * (1/2 : ℝ)^k

def centres (F : Times m → Mat n) (G : Mat n) (R : ℕ) : ℕ → Times m
  | 0 => 0
  | k + 1 =>
    let c := centres F G R k
    probe m (sInf {j : ℕ | dist c (probe m j) < 2 * radius R k ∧
      hit F G (probe m j) (radius R (k + 1))})

abbrev Patterns := (l : ℕ) → Set (Fin l → Bool)

def paired : Patterns := fun l => {w | Even l ∧ ∀ i, w i = decide (Even i.val)}

def lengths (a b G : Mat n) (W : Patterns) : Set ℕ :=
  {l | ∃ w ∈ W l, ∃ R : ℕ, hit (product a b w) G 0 (radius R 0)}

def answer (a b G : Mat n) (W : Patterns) : Prop :=
  let S := {l | ∃ w ∈ W l, ∃ t : Times l, product a b w t = G}
  lengths a b G W = S ∧
  (S.Nonempty → IsLeast S (sInf (lengths a b G W))) ∧
  ∀ l, ∀ w ∈ W l, ∀ R : ℕ, hit (product a b w) G 0 (radius R 0) →
    ∃ t : Times l, product a b w t = G ∧
      Tendsto (centres (product a b w) G R) atTop (𝓝 t) ∧
      ∀ k, dist (centres (product a b w) G R k) t ≤ 4 * radius R k

def generates (a b : Mat n) : Prop :=
  letI : LieRing (Mat n) := LieRing.ofAssociativeRing
  (↑(LieSubalgebra.lieSpan ℝ (Mat n) {a,b}) : Set (Mat n)) =
      {x | x.conjTranspose = -x ∧ x.trace = 0}

theorem main : ∀ (n : ℕ) (a b G : Mat n), generates a b →
    G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ →
    answer a b G paired ∧ answer a b G (fun _ => Set.univ) := by
  sorry

end
end OMA.S_mo_290467
