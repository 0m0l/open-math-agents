import Mathlib

/-!
# Fractal subsets of lp spaces

Source: https://mathoverflow.net/questions/489404
Credit: @Andyi955

Let `lp` be the standard real Banach space of all real sequences `(a_n)` such that
`∑ |a_n|^p` converges. The question asks whether there exist `p, q ≥ 1` and a subset `A` of
`lp ∩ lq` such that `A` is a fractal set with respect to `lp` and is a non-fractal set with
respect to `lq`, where a fractal set is defined as a set whose topological dimension differs
from its Hausdorff dimension.

Conventions:
- For `1 ≤ p < ⊤`, the Banach space `ℓ^p` is `lp (fun _ : ℕ => ℝ) p` and membership of a
  sequence `a : ℕ → ℝ` is `Memℓp a p`.
- Since `lp (fun _ : ℕ => ℝ) p` is a separable metric space for `1 ≤ p < ⊤`, the classical
  notions of topological dimension (small inductive dimension, large inductive dimension, and
  Lebesgue covering dimension) coincide; we use Mathlib's `smallInductiveDimension`.
- Hausdorff dimension is Mathlib's `dimH`.
- Both dimensions are compared in `WithBot ENNReal` via `WithBot.map ENat.toENNReal`.
-/

namespace OMA.S_mo_489404

/-- View a set `A` of real sequences as a subset of `lp (fun _ : ℕ => ℝ) p` consisting of all
elements of `lp` whose underlying sequence lies in `A`. -/
def asSubsetOfLp (p : ENNReal) (A : Set (ℕ → ℝ)) : Set (lp (fun _ : ℕ => ℝ) p) :=
  {x | (x : ℕ → ℝ) ∈ A}

/-- A subset `s` of an extended metric space is a fractal if its topological (small inductive)
dimension differs from its Hausdorff dimension. -/
def IsFractal {X : Type*} [EMetricSpace X] (s : Set X) : Prop :=
  (smallInductiveDimension s).map ENat.toENNReal ≠ (dimH s : WithBot ENNReal)

/-- Whether a set `A` of real sequences is a fractal when viewed as a subset of `ℓ^p` (`1 ≤ p`). -/
def IsFractalInLp (p : ENNReal) (hp : 1 ≤ p) (A : Set (ℕ → ℝ)) : Prop :=
  haveI : Fact (1 ≤ p) := ⟨hp⟩
  IsFractal (asSubsetOfLp p A)

/-- MathOverflow 489404: There exist finite exponents `p, q ≥ 1` and a nonempty subset `A` of
`ℓ^p ∩ ℓ^q` that is fractal in `ℓ^p` and non-fractal in `ℓ^q`. -/
theorem main :
    ∃ (p q : ENNReal) (hp : 1 ≤ p) (_ : p ≠ ⊤) (hq : 1 ≤ q) (_ : q ≠ ⊤)
      (A : Set (ℕ → ℝ)),
      A.Nonempty ∧
      (∀ a ∈ A, Memℓp a p ∧ Memℓp a q) ∧
      IsFractalInLp p hp A ∧
      ¬ IsFractalInLp q hq A := by
  sorry

end OMA.S_mo_489404
