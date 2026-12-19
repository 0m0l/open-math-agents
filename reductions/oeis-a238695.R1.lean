import OMAStatements.S_oeis_a238695

/-!
# Reduction of OEIS A238695

The target says: **if** the infinite product `∏ (1 + 1/k!)` converges to `c`, **then** `c` has three distinguished
properties:

1. `Irrational c` — `c` is irrational.
2. `Transcendental ℚ c` — `c` is transcendental over `ℚ`.
3. `NormalBase10 c` — the decimal expansion of `c` is normal.

These three properties are logically independent of one another (each can hold or fail without forcing the others, and
they are established by entirely different methods — Diophantine approximation, algebraic independence, and equidistribution
respectively). Because the convergence hypothesis is shared, each conjunct becomes a conditional statement of the same
shape, and `main` applies all three to the same hypothesis. This is the same three-property pattern as A282529, but
conditional, which makes the splitting especially clean.
-/

namespace OMA.R_oeis_a238695_R1

open Filter

open OMA.S_oeis_a238695

/-- Convergence forces irrationality. -/
def H1 : Prop :=
  ∀ c : ℝ,
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
      Filter.atTop (nhds c) → Irrational c

/-- Convergence forces transcendence. -/
def H2 : Prop :=
  ∀ c : ℝ,
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
      Filter.atTop (nhds c) → Transcendental ℚ c

/-- Convergence forces decimal normality. -/
def H3 : Prop :=
  ∀ c : ℝ,
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
      Filter.atTop (nhds c) → NormalBase10 c

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238695.main := by
  intro h1 h2 h3 c hc
  exact ⟨h1 c hc, h2 c hc, h3 c hc⟩

end OMA.R_oeis_a238695_R1
