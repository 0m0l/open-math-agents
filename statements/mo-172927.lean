import Mathlib

/-!
Source: https://mathoverflow.net/questions/172927

The question asks for an explicit, nonzero, finitely supported coefficient
sequence on any subsequence of the canonical basis of the Figiel–Johnson dual.
For every real C > 0 its dual norm must be at least C times the sup norm of
its coefficients. We use the indicator of an initial segment of the given
subsequence as the witness, so the coefficient sup norm is 1.

Indices in Lean start at 0. Thus an admissible family of j blocks has
j ≤ i + 1 at each coordinate i of the first block in Lean. By succession
this inequality holds at every coordinate of the family. Empty blocks can
be deleted, which only decreases the number of blocks.

The norming tests below are the finite iterations of the implicit norm
formula. A leaf takes the absolute value at one coordinate. A branch takes
half the sum of the tests on successive admissible blocks. Taking all such
tests gives the Figiel–Johnson norm on finitely supported sequences.

The dual norm of the indicator is the supremum of the absolute pairing on
the primal unit ball. Testing all sequences satisfying the finite norming
tests gives the same supremum as testing finitely supported sequences:
restrict a test sequence to the finite support of the indicator. This keeps
the pairing and only decreases each norming test. Finitely supported primal
vectors suffice by density in the completion.
-/

namespace OMA.S_mo_172927

/-- The union of a finite ordered family of coordinate sets. -/
def familyUnion {j : ℕ} (s : Fin j → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion s

/-- The blocks are successive in the natural order on coordinates. -/
def Successive {j : ℕ} (s : Fin j → Finset ℕ) : Prop :=
  ∀ t u, t < u → ∀ i ∈ s t, ∀ k ∈ s u, i < k

/-- The position bound for admissibility, with coordinates numbered from zero. -/
def Admissible {j : ℕ} (s : Fin j → Finset ℕ) : Prop :=
  ∀ t, ∀ i ∈ s t, j ≤ i + 1

/-- A finite norming test together with its coordinate set. -/
inductive Norming : Finset ℕ → ((ℕ → ℝ) → ℝ) → Prop
  | empty : Norming ∅ (fun _ => 0)
  | leaf (i : ℕ) : Norming {i} (fun x => x i)
  | branch {j : ℕ} (s : Fin j → Finset ℕ) (f : Fin j → (ℕ → ℝ) → ℝ)
      (hs : Successive s) (ha : Admissible s) (hf : ∀ t, Norming (s t) (f t)) :
      Norming (familyUnion s) (fun x => (∑ t, f t x) / 2)

/-- All finite norming tests on the coordinatewise absolute values are at most one. -/
def InUnitBall (x : ℕ → ℝ) : Prop :=
  ∀ s f, Norming s f → f (fun i => |x i|) ≤ 1

/-- The dual norm of the sum of the first N coordinate functionals of a subsequence. -/
noncomputable def dualIndicator (n : ℕ → ℕ) (N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ x : ℕ → ℝ, InUnitBall x ∧ r = |∑ k ∈ Finset.range N, x (n k)|}

theorem main :
    ∀ (C : ℝ), 0 < C → ∀ (n : ℕ → ℕ), StrictMono n →
    ∃ N : ℕ, 0 < N ∧ C ≤ dualIndicator n N := by
  sorry

end OMA.S_mo_172927
