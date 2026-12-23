import OMAStatements.S_oeis_a060649

/-!
# Reduction of OEIS A060649

The target combines four statements of genuinely different character:

1. `∀ n ≥ 1, 0 < a n` — **positivity** of every term.
2. `Asymptotics.IsLittleO atTop (fun n => a n) (fun n => n^2)` — `a n = o(n²)`: a **sub-quadratic growth** rate.
3. `∀ n ≥ 1, Even n → 0 < a n → 0 < b (n/2) → a n < b (n/2)` — a **comparison** against `b` at half the index, guarded by
   positivity on both sides.
4. `∀ n ≥ 2, a n % 8 = 7` — a **congruence** condition modulo `8`.

These are independent: positivity says nothing about growth (a positive sequence need not be `o(n²)`); the little-o estimate
gives no pointwise comparison with `b`; and the mod-`8` condition is arithmetic, unrelated to either. Splitting gives four
separately attackable claims — a sign fact, an asymptotic estimate, a guarded comparison, and a residue computation — and
`main` regroups them.
-/

namespace OMA.R_oeis_a060649_R1

open Polynomial
open Asymptotics Filter

open OMA.S_oeis_a060649

/-- Every term is positive. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 0 < a n

/-- `a n` is little-o of `n²`. -/
def H2 : Prop :=
  Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ 2)

/-- A guarded comparison against `b` at half the index. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even n → 0 < a n → 0 < b (n / 2) → a n < b (n / 2)

/-- Every term beyond `1` is `7` modulo `8`. -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → a n % 8 = 7

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a060649.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a060649_R1
