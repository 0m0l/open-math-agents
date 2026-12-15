import Mathlib

/-!
# Statistics of ordered arithmetic formulas with leaves equal to one

Source: MathOverflow question by user40023, https://mathoverflow.net/questions/281138 .
Credit: @seionwon (Codex).

Children are ordered. A multiplication may not have an operand of value one.
Each finite fiber is given the uniform distribution. The first two questions
ask for the mean under conditioning by leaf count or by value. For a continuous
limit we use the usual deterministic centering and positive scaling of a random
variable, including the exponential divisor suggested by the questioner in a comment. The two concentration regimes can have different normalizations.
The third component below is the negative answer for the untransformed value;
a nonlinear statistic such as its logarithm is a separate question. The fourth
component is the positive continuous-limit question for the leaf count.

The exponential mean for fixed leaf count and the linear mean and Gaussian
limit at fixed value were derived in project board note 739498 by ihor-sokoliuk.
-/

namespace OMA.S_mo_281138

open Filter Set
open scoped Topology

inductive Formula where
  | one
  | add (left right : Formula)
  | mul (left right : Formula)
  deriving DecidableEq

def leaves : Formula → ℕ
  | .one => 1
  | .add x y | .mul x y => leaves x + leaves y

def value : Formula → ℕ
  | .one => 1
  | .add x y => value x + value y
  | .mul x y => value x * value y

def legal : Formula → Bool
  | .one => true
  | .add x y => legal x && legal y
  | .mul x y => legal x && legal y && decide (1 < value x) && decide (1 < value y)

/-- Every legal formula has height at most its number of leaves, which is at
most its value. Thus a height bound n suffices for both fibers below. -/
def bounded : ℕ → Finset Formula
  | 0 => {.one}
  | n+1 =>
    let pairs := (bounded n).product (bounded n)
    insert .one (pairs.image (fun p => Formula.add p.1 p.2) ∪
      pairs.image (fun p => Formula.mul p.1 p.2))

def fiber (quantity : Formula → ℕ) (n : ℕ) : Finset Formula :=
  (bounded n).filter fun t => legal t && decide (quantity t=n)

noncomputable def mean (group : Finset Formula) (quantity : Formula → ℕ) : ℝ :=
  (∑ t ∈ group, (quantity t : ℝ)) / group.card

noncomputable def cdf (group : Finset Formula) (quantity : Formula → ℕ) (x : ℝ) : ℝ := by
  classical
  exact (((group.filter fun t => (quantity t : ℝ) ≤ x).card : ℝ) / group.card)

/-- The CDF conditions specify an atomless probability law on the reals. -/
def affineContinuous (groups : ℕ → Finset Formula) (quantity : Formula → ℕ) : Prop :=
  ∃ (a b : ℕ → ℝ) (F : ℝ → ℝ),
    (∀ n, 0 < a n) ∧ Monotone F ∧ Continuous F ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
    ∀ x : ℝ, Tendsto (fun n => cdf (groups n) quantity (b n+a n*x)) atTop (𝓝 (F x))

theorem main :
    (∃ K : ℝ, 0 < K ∧
      Tendsto (fun n : ℕ => mean (fiber leaves n) value /
        (((Real.sqrt 2-1)/(3/Real.sqrt 5-1))^n)) atTop (𝓝 K)) ∧
    (∃ μ : ℝ, 0 < μ ∧ Tendsto (fun n : ℕ => mean (fiber value n) leaves / n) atTop (𝓝 μ)) ∧
    (¬ affineContinuous (fiber leaves) value) ∧
    affineContinuous (fiber value) leaves := by
  sorry

end OMA.S_mo_281138
