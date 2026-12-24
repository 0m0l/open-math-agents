import OMAStatements.S_oeis_a213894

/-!
Split the OEIS A213894 set-equality conjecture into the two inclusions:
every fixed point n ≥ 2 of h divides some term of every 5-Fibonacci sequence,
and every prime dividing all such sequences is a fixed point of h.
-/

namespace OMA.R_oeis_a213894_R1

def H1 : Prop :=
  {n : ℕ | 2 ≤ n ∧ OMA.S_oeis_a213894.h n = n} ⊆ {p : ℕ | OMA.S_oeis_a213894.DividesAll p}

def H2 : Prop :=
  {p : ℕ | OMA.S_oeis_a213894.DividesAll p} ⊆ {n : ℕ | 2 ≤ n ∧ OMA.S_oeis_a213894.h n = n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213894.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_oeis_a213894_R1
