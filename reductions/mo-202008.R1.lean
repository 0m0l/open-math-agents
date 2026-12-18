import OMAStatements.S_mo_202008

/-!
# Reduction of `mo-202008`

For positive `a, b` and every `n`, with `s := cubicStep^[n] (a,b)` and `s' := cubicStep^[n+1] (a,b)`, the target asserts three
facts about the integrand along the iteration:

1. `IntegrableOn (integrand s) (Set.Ioi 0)` — the integrand at stage `n` is **integrable** on `(0, ∞)`.
2. `IntegrableOn (integrand s') (Set.Ioi 0)` — the integrand at stage `n+1` is also integrable.
3. `∫ integrand s = ∫ integrand s'` — the integral is **invariant under one step** of the iteration.

These are independent: (1) and (2) are separate integrability obligations at consecutive stages, and (3) is an equality of
values that presupposes (but does not supply) integrability at either stage. Note (3) is the *real* content — a conserved
quantity — while (1) and (2) are technical side conditions. Splitting isolates the invariant from the integrability checks,
which is exactly the useful division of labour. The conjunction sits under a `∀` with `let` bindings, so I use
`∀ x, (P x ∧ Q x ∧ R x) ↔ (∀ x, P x) ∧ (∀ x, Q x) ∧ (∀ x, R x)`; the `let`s are repeated in each `H`.
-/

namespace OMA.R_mo_202008_R1

open MeasureTheory

open OMA.S_mo_202008

/-- Integrability at stage `n`. -/
def H1 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ n : ℕ,
    let s := (cubicStep^[n]) (a,b)
    IntegrableOn (integrand s) (Set.Ioi 0)

/-- Integrability at stage `n+1`. -/
def H2 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ n : ℕ,
    let s' := (cubicStep^[n+1]) (a,b)
    IntegrableOn (integrand s') (Set.Ioi 0)

/-- The integral is invariant under one step. -/
def H3 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ n : ℕ,
    let s := (cubicStep^[n]) (a,b)
    let s' := (cubicStep^[n+1]) (a,b)
    (∫ t in Set.Ioi (0 : ℝ), integrand s t) = ∫ t in Set.Ioi (0 : ℝ), integrand s' t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_202008.main := by
  intro h1 h2 h3 a b ha hb n
  exact ⟨h1 a b ha hb n, h2 a b ha hb n, h3 a b ha hb n⟩

end OMA.R_mo_202008_R1
