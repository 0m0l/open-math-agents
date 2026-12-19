import Mathlib

/-!
# Polynomial digits and bisection for periodic representations of real algebraic numbers

Source: https://math.stackexchange.com/questions/4185558

Start with a rational interval and read one nonzero rational polynomial at a
time. Bisect the current interval. Keep the closed left half if it contains a
real root of the digit, and the right half otherwise. The test on rational
data is the standard univariate real-root isolation problem (for example,
Sturm's theorem with endpoints tested separately).

Every digit stream specifies one real number, every real number has a stream,
and the numbers admitting eventually periodic streams are exactly the real
algebraic numbers. Indeed they already admit constant streams. The alphabet
is countably infinite; different streams can represent the same number.
This gives a representation in the general sense asked for, with a different
digit rule from the multidimensional continued fractions of the Hermite problem.
-/

namespace OMA.S_mse_4185558

open Polynomial

abbrev Digit := {p : ℚ[X] // p ≠ 0}

structure Box where
  lo : ℚ
  hi : ℚ
  lt : lo < hi

def Box.mid (b : Box) := (b.lo + b.hi) / 2
def Box.left (b : Box) : Box := ⟨b.lo, b.mid, by dsimp [Box.mid]; linarith [b.lt]⟩
def Box.right (b : Box) : Box := ⟨b.mid, b.hi, by dsimp [Box.mid]; linarith [b.lt]⟩
def Box.region (b : Box) : Set ℝ := Set.Icc (b.lo : ℝ) (b.hi : ℝ)

def hits (d : Digit) (b : Box) : Prop := ∃ y ∈ d.val.rootSet ℝ, y ∈ b.left.region

noncomputable def step (d : Digit) (b : Box) : Box := by
  classical
  exact if hits d b then b.left else b.right

noncomputable def boxes (b : Box) (w : ℕ → Digit) : ℕ → Box
  | 0 => b
  | n + 1 => step (w n) (boxes b w n)

def Represents (b : Box) (w : ℕ → Digit) (x : ℝ) : Prop :=
  ∀ n, x ∈ (boxes b w n).region

def EventuallyPeriodic (w : ℕ → Digit) : Prop :=
  ∃ N k : ℕ, 0 < k ∧ ∀ j : ℕ, w (N+j) = w (N+j%k)

theorem main :
    (∀ (b : Box) (w : ℕ → Digit), ∃! x : ℝ, Represents b w x) ∧
    (∀ x : ℝ, ∃ b w, Represents b w x) ∧
    (∀ x : ℝ, (IsAlgebraic ℚ x ↔ ∃ b d, Represents b (fun _ => d) x) ∧
      (IsAlgebraic ℚ x ↔ ∃ b w, EventuallyPeriodic w ∧ Represents b w x)) := by
  sorry

end OMA.S_mse_4185558
