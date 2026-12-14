import OMAStatements.S_mo_317288

/-!
# Reduction of `mo-317288`

Given `n` and `d` with `IsLeast (degSet (9n+1)) d`, the target derives **three separate minimality statements** for three
different degrees:

1. `IsLeast (degSet (81n+1)) (d.map fun x => 9x - 11)`
2. `IsLeast (degSet (81n+10)) (d.map fun x => 9x + 7)`
3. `IsLeast (degSet (81n+28)) (d.map fun x => 9x + 16)`

Each concerns a **different set** (`degSet` at `81n+1`, `81n+10`, `81n+28`) and its own affine image of `d`. The three sets
are distinct, so minimality for one says nothing about another; the three images differ by their constants (`-11`, `+7`,
`+16`), matching the three different sets. Since the hypothesis is shared, each `H` stays conditional and `main` applies all
three to the same hypothesis — splitting `A → (B ∧ C ∧ D)` into `(A → B) ∧ (A → C) ∧ (A → D)` is a bijection.
-/

namespace OMA.R_mo_317288_R1

open Polynomial

open OMA.S_mo_317288

/-- Minimality for `81n+1`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : WithBot ℤ), IsLeast (degSet (9 * n + 1)) d →
    IsLeast (degSet (81 * n + 1)) (d.map fun x => 9 * x - 11)

/-- Minimality for `81n+10`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (d : WithBot ℤ), IsLeast (degSet (9 * n + 1)) d →
    IsLeast (degSet (81 * n + 10)) (d.map fun x => 9 * x + 7)

/-- Minimality for `81n+28`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (d : WithBot ℤ), IsLeast (degSet (9 * n + 1)) d →
    IsLeast (degSet (81 * n + 28)) (d.map fun x => 9 * x + 16)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_317288.main := by
  intro h1 h2 h3 n d hd
  exact ⟨h1 n d hd, h2 n d hd, h3 n d hd⟩

end OMA.R_mo_317288_R1
