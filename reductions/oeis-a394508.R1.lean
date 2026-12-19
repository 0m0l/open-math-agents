import OMAStatements.S_oeis_a394508

/-!
# Reduction of OEIS A394508

The target asserts two independent properties of the same sequence for every `n > 1`:

  `∀ n, 1 < n → 2 ≤ a n ∧ ¬ (a n).Prime`

* `2 ≤ a n` — the value is at least 2 (a size/lower-bound claim);
* `¬ (a n).Prime` — the value is **not** prime (a compositeness claim).

These are genuinely different: a lower bound does not imply compositeness (e.g. `3 ≥ 2` is prime), and
compositeness does not by itself give a size bound without extra information. So the conjunction splits into
two separate claims over the same range, and `main` pairs them pointwise.
-/

namespace OMA.R_oeis_a394508_R1

open OMA.S_oeis_a394508

/-- For every `n > 1`, `a n` is at least `2`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 2 ≤ a n

/-- For every `n > 1`, `a n` is not prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394508.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, h2 n hn⟩

end OMA.R_oeis_a394508_R1
