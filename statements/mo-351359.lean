import Mathlib

/-!
# Nash equilibria for the presidential election game

Source: https://mathoverflow.net/questions/351359
Credit: @Alegonca

Setting of the source. There are `m` issues; a position is a point of the political compass
`[-1, 1]^m`. Each of `n` candidates chooses a position `a k`. A voter at `x` prefers the
candidates whose position is nearest to `x` in Euclidean distance (the set `Pref(x)`) and votes for
one of them with equal probability. Voters are uniformly distributed on the compass, so the share
of votes of candidate `k` is the integral over the compass of `1 / (2^m * |Pref(x)|)` on the set of
voters `x` with `k` in `Pref(x)`. The president is drawn with equal probability among the candidates
with the largest share, and the payoff of a candidate is the probability of becoming president.

The source asks whether the Nash equilibria of these games can be classified, for the different
`m` and `n`, and gives the answer in two cases:
* `n = 1`: every position is a Nash equilibrium;
* `n = 2`: both candidates must take the position `0` (for every `m`).
For three or more candidates the source gives no answer, and none is stated here.
`main` states exactly these two cases. The first is immediate; the second is the content.

Conventions.
* Positions are functions `Fin m → ℝ`; comparing Euclidean distances is done by comparing squared
  distances, which is the same.
* Equilibria are in pure strategies (a position for each candidate), as in the source, and a
  deviation is any other position in the compass.
* The integral is with respect to Lebesgue measure on `Fin m → ℝ`, restricted to the compass.
-/

namespace OMA.S_mo_351359

open MeasureTheory

/-- The political compass `[-1, 1]^m`. -/
def compass (m : ℕ) : Set (Fin m → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)

/-- Squared Euclidean distance between two positions. -/
def sqDist {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ k, (x k - y k) ^ 2

open Classical in
/-- `Pref(x)` of the source: the candidates whose position is nearest to the voter `x`. -/
noncomputable def pref {m n : ℕ} (a : Fin n → Fin m → ℝ) (x : Fin m → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, sqDist x (a i) ≤ sqDist x (a j)

/-- Share of the votes received by candidate `k`: the integral written in the source. -/
noncomputable def share {m n : ℕ} (a : Fin n → Fin m → ℝ) (k : Fin n) : ℝ :=
  ∫ x in compass m, (if k ∈ pref a x then 1 / ((pref a x).card : ℝ) else 0) / 2 ^ m

open Classical in
/-- The candidates with the largest share of the votes. -/
noncomputable def winners {m n : ℕ} (a : Fin n → Fin m → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, share a j ≤ share a i

/-- Payoff of candidate `k`: the probability of becoming president, the president being drawn
with equal probability among the candidates with the largest share. -/
noncomputable def payoff {m n : ℕ} (a : Fin n → Fin m → ℝ) (k : Fin n) : ℝ :=
  if k ∈ winners a then 1 / ((winners a).card : ℝ) else 0

/-- Nash equilibrium: every candidate is in the compass and no candidate can raise their own
payoff by moving to another position of the compass. -/
def IsNash {m n : ℕ} (a : Fin n → Fin m → ℝ) : Prop :=
  (∀ k, a k ∈ compass m) ∧
    ∀ k, ∀ b ∈ compass m, payoff (Function.update a k b) k ≤ payoff a k

theorem main :
    (∀ (m : ℕ) (a : Fin 1 → Fin m → ℝ), IsNash a ↔ ∀ k, a k ∈ compass m) ∧
    (∀ (m : ℕ) (a : Fin 2 → Fin m → ℝ), IsNash a ↔ a 0 = 0 ∧ a 1 = 0) := by
  sorry

end OMA.S_mo_351359
