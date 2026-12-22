import Mathlib

namespace OMA.S_mo_311350

open MeasureTheory

abbrev Entries (n : ℕ) := (Fin n × Fin n) → ℝ

def box (n : ℕ) (lo hi : ℝ) : Set (Entries n) :=
  Set.Icc (fun _ => lo) (fun _ => hi)

def tube (n : ℕ) (ε : ℝ) : Set (Entries n) :=
  {A | ∃ B ∈ box n 0 1,
    (Matrix.of (fun i j : Fin n => B (i, j))).det = 0 ∧
    Real.sqrt (∑ p : Fin n × Fin n, (A p - B p) ^ 2) < ε}

/--
MathOverflow 311350 asks how to compute or upper-bound the volume of the
open epsilon-neighborhood of singular matrices with entries in `[0,1]`.
The distance is the Frobenius distance, as specified by the asker.
Lebesgue volume is the product of the coordinate Lebesgue measures.

The ambient volume is at most `2 n² ε (1 + 2 ε)^(n² - 1)`,
and the volume inside the unit cube is at most `2 n² ε`.
For fixed positive n the ambient bound is linear to first order as
epsilon tends to zero. The exact volume and the sharp constant are
not determined.
The question has no posted answer. Martin de Borbon suggested linear
decay in a comment without giving an explicit bound.

https://mathoverflow.net/questions/311350
https://mathoverflow.net/questions/311350#comment776594_311350
-/
theorem main : ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε →
    volume (tube n ε) ≤
      ENNReal.ofReal (2 * (n : ℝ)^2 * ε * (1 + 2 * ε) ^ (n * n - 1)) ∧
    volume (tube n ε ∩ box n 0 1) ≤ ENNReal.ofReal (2 * (n : ℝ)^2 * ε) := by
  sorry

end OMA.S_mo_311350
