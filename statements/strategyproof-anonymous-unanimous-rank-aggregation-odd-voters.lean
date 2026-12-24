import Mathlib

/-!
# Anonymous, unanimous, and Kemeny-strategyproof rank aggregation for odd numbers of voters

Source: https://arxiv.org/abs/2602.06582
Credit: @SkylerIreland

Does there exist, for `m = 5` alternatives and some odd number `n ≥ 3` of voters, a social welfare
function that is anonymous, unanimous and Kemeny-strategyproof?

* `A = {1, …, m}` alternatives, `N = {1, …, n}` voters, `𝓡(A)` the `m!` strict linear orders on
  `A`; a social welfare function is a map `f : 𝓡(A)^N → 𝓡(A)`.
* Kemeny distance: `Δ(≻, ▷) = |{(x, y) ∈ A × A : x ≻ y, y ▷ x}|`.
* Anonymity: `f(≻_{π(1)}, …, ≻_{π(n)}) = f(≻_1, …, ≻_n)` for every profile and permutation `π`.
* Unanimity: if `x ≻_i y` for every voter `i`, then `x` is above `y` in `f(R)`.
* Kemeny-strategyproofness: for every voter `i` and profiles `R, R'` differing only in voter `i`'s
  ranking, `Δ(≻_i, f(R)) ≤ Δ(≻_i, f(R'))`.

Alternatives and voters are `Fin m` and `Fin n`. A strict linear order is given by the position of
each alternative, a bijection `Fin m ≃ Fin m` with `0` on top, so `x ≻ y` iff `r x < r y`.
-/

namespace OMA.S_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters

/-- A strict linear order on `Fin m`: `x ≻ y` iff `r x < r y`. -/
abbrev Ranking (m : ℕ) := Fin m ≃ Fin m

/-- The Kemeny distance `Δ(≻, ▷) = #{(x, y) : x ≻ y, y ▷ x}`. -/
def kemeny {m : ℕ} (r s : Ranking m) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin m => r p.1 < r p.2 ∧ s p.2 < s p.1).card

/-- Anonymity. -/
def Anonymous {m n : ℕ} (f : (Fin n → Ranking m) → Ranking m) : Prop :=
  ∀ (R : Fin n → Ranking m) (π : Equiv.Perm (Fin n)), f (fun i => R (π i)) = f R

/-- Unanimity. -/
def Unanimous {m n : ℕ} (f : (Fin n → Ranking m) → Ranking m) : Prop :=
  ∀ (R : Fin n → Ranking m) (x y : Fin m), (∀ i, R i x < R i y) → f R x < f R y

/-- Kemeny-strategyproofness. -/
def KemenySP {m n : ℕ} (f : (Fin n → Ranking m) → Ranking m) : Prop :=
  ∀ (R : Fin n → Ranking m) (i : Fin n) (r : Ranking m),
    kemeny (R i) (f R) ≤ kemeny (R i) (f (Function.update R i r))

theorem main : ∃ n : ℕ, Odd n ∧ 3 ≤ n ∧ ∃ f : (Fin n → Ranking 5) → Ranking 5,
    Anonymous f ∧ Unanimous f ∧ KemenySP f := by
  sorry

end OMA.S_strategyproof_anonymous_unanimous_rank_aggregation_odd_voters
