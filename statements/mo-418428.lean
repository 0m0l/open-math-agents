import Mathlib

/-!
# When integer matrix multiplication supports a quantization codebook

Source: https://mathoverflow.net/questions/418428
Referenced application: https://github.com/google/gemmlowp/blob/master/doc/quantization.md
Formalization: thomasharvey94

Interpret "directly" for an integer matrix product as recovering the dot product
of the decoded entries using only its integer accumulator, the two code sums and
the length. These include the usual zero-point corrections. The output function
can be arbitrary. This concerns exact arithmetic on represented values before
rounding, clipping or saturating the output. The classification includes
the degenerate case where one lookup table is identically zero.
-/

namespace OMA.S_mo_418428

structure Stats where
  count : ℕ
  leftSum : ℕ
  rightSum : ℕ
  dot : ℕ
  deriving DecidableEq

def stats : List (ℕ × ℕ) → Stats
  | [] => ⟨0, 0, 0, 0⟩
  | (x,y) :: rest =>
    let s := stats rest
    ⟨s.count+1, s.leftSum+x, s.rightSum+y, s.dot+x*y⟩

noncomputable def decoded (f g : ℕ → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (x,y) :: rest => f x * g y + decoded f g rest

def allowed (m n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ l, p.1 ≤ m ∧ p.2 ≤ n

def affineOn (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ i ≤ m, f i = a * i + b

def zeroOn (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i ≤ m, f i = 0

def exactFromStats (m n : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∃ post : Stats → ℝ, ∀ l, allowed m n l → post (stats l) = decoded f g l

theorem main : ∀ (m n : ℕ) (f g : ℕ → ℝ),
    (exactFromStats m n f g ↔ zeroOn m f ∨ zeroOn n g ∨ affineOn m f ∧ affineOn n g) ∧
    ∀ (post : Stats → ℝ) (i j : ℕ), i+2 ≤ m → j ≤ n →
      let a := [(i,j), (i+2,j)]
      let b := [(i+1,j), (i+1,j)]
      stats a = stats b ∧
        |(f i - 2*f (i+1) + f (i+2))*g j| / 2 ≤
          max |post (stats a) - decoded f g a| |post (stats b) - decoded f g b| := by
  sorry

end OMA.S_mo_418428
