import Mathlib

/-!
# Evaluating a character polynomial on fixed points outside the partition range
Source: https://mathoverflow.net/questions/416906

The right-hand terms in the question are fixed-point evaluations of character
polynomials, including for tails obtained by removing a border strip. How can
they be evaluated when the proposed first row is too short or negative, and
when is the stated dimension upper bound valid?

The fixed-point polynomial is the dimension of the tail divided by its size
factorial, times one falling factorial and one linear factor for each tail row.
The formula is a polynomial and works at every number of fixed points, with
signed factors when the padded shape is invalid. In the valid partition range
it satisfies the proposed upper bound. At the tail (1,1) and zero fixed points
the actual value is 1 and the proposed upper bound is 0.

Partitions are decreasing lists of positive row lengths. `dimension` uses the
standard dimension formula in shifted row lengths. `IsFixedPointSpecialization`
encodes the defining identity for the Garsia–Goupil character polynomial at
identity permutations in the stable range. The later evaluation takes place
in the polynomial ring over the rationals, including at points outside that
range. Quantifying over all tail partitions covers every border-strip remainder.
The paper indicates straightening out-of-order rows; the post has no answer
giving the explicit evaluation and bound in the stated invalid ranges.
-/

namespace OMA.S_mo_416906

open Polynomial

def shifted : List ℕ → List ℕ
  | [] => []
  | a :: μ => (a + μ.length) :: shifted μ

def vandermonde : List ℕ → ℚ
  | [] => 1
  | a :: bs => (bs.map (fun b => (a : ℚ) - b)).prod * vandermonde bs

def dimension (μ : List ℕ) : ℚ :=
  (μ.sum.factorial : ℚ) * vandermonde (shifted μ) /
    ((shifted μ).map (fun a => (a.factorial : ℚ))).prod

noncomputable def fixedPointFormula (μ : List ℕ) : ℚ[X] :=
  C (dimension μ / (μ.sum.factorial : ℚ)) *
    descPochhammer ℚ (μ.sum - μ.length) *
    ((shifted μ).map (fun a => X - C ((μ.sum - μ.length : ℕ) + (a : ℚ)))).prod

def IsFixedPointSpecialization (μ : List ℕ) (p : ℚ[X]) : Prop :=
  ∀ m : ℕ, μ.sum + μ.headD 0 ≤ m →
    p.eval (m : ℚ) = dimension ((m - μ.sum) :: μ)

theorem main :
    (∀ (μ : List ℕ) (p : ℚ[X]), μ.Pairwise (fun a b => b ≤ a) →
      (∀ a ∈ μ, 0 < a) → IsFixedPointSpecialization μ p →
      p = fixedPointFormula μ ∧
        ∀ m : ℕ, μ.sum + μ.headD 0 ≤ m →
          |p.eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ) ∧
    IsFixedPointSpecialization [1, 1] (fixedPointFormula [1, 1]) ∧
    (fixedPointFormula [1, 1]).eval 0 = 1 ∧
    (0 : ℚ) = ((0 : ℕ).choose 2 : ℚ) * dimension [1, 1] := by
  sorry

end OMA.S_mo_416906
