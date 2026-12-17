import OMAStatements.S_mo_458525

/-!
# Reduction of `mo-458525`

The target asserts three **graph injections** from families of Dyck words into small graphs:

1. `∀ n ≥ 4, HasGraphInjection {p | p.semilength = n - 3} n (fun _ => True)` — Dyck paths of semilength `n-3` inject into
   `n`-vertex graphs, with **no** further constraint (all `n`-vertex graphs allowed).
2. `∀ n ≥ 1, HasGraphInjection {p | p.semilength = n ∧ returnCount p = m} (n+3) (fun e => e = 2n+3+m)` — those with a fixed
   return count inject into `(n+3)`-vertex graphs having exactly `2n+3+m` edges.
3. `∀ n ≥ 4, HasGraphInjection {p | p.semilength = n - 4} n (fun e => e = 3n-6)` — Dyck paths of semilength `n-4` inject
   into `n`-vertex graphs with exactly `3n-6` edges.

The three quantify over **different families of Dyck words** (different semilengths, with or without the `returnCount`
constraint) and land in **different graph classes** (all graphs, a fixed edge count depending on `n, m`, and `3n-6` edges).
An injection for one family says nothing about another, since the encoded objects and target graphs differ. Splitting gives
three separately attackable combinatorial embeddings; `main` regroups them.
-/

namespace OMA.R_mo_458525_R1

open OMA.S_mo_458525

/-- Semilength `n-3` paths embed in `n`-vertex graphs. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    HasGraphInjection {p : DyckWord // p.semilength = n - 3} n (fun _ => True)

/-- Fixed-return-count paths embed in graphs with the prescribed edge count. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n →
    HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
      (n + 3) (fun e => e = 2*n + 3 + m)

/-- Semilength `n-4` paths embed in graphs with `3n-6` edges. -/
def H3 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    HasGraphInjection {p : DyckWord // p.semilength = n - 4}
      n (fun e => e = 3*n - 6)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_458525.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_458525_R1
