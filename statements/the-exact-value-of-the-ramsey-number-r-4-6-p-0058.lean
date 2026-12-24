import Mathlib

/-!
# The exact value of the Ramsey number R(4,6)

Source: https://doi.org/10.37236/21
Credit: @Pampasgras

The Ramsey number `R(s, t)` is the least `n` such that every simple graph on `n` vertices contains
a clique of size `s` or an independent set of size `t`. Known: `36 ≤ R(4,6) ≤ 41` (S. Radziszowski,
Small Ramsey Numbers, Electron. J. Combin. DS1, revision 18, Table Ia). The lower bound is Exoo's
graph on 35 vertices (Electron. J. Combin. 19 (2012), P66), the upper bound is due to McKay and
Radziszowski (J. Combin. Theory Ser. B 69 (1997) 193-209). Problem: determine `R(4,6)`.

Lean needs a definite value, so `main` states `R(4,6) = 36`: the best known lower bound is the exact
value.
- Why 36: the problem gives the range 36 to 41 and no source we found conjectures the value 36 by
  name. McKay and Radziszowski (1997, Section 5) wrote that they expected the lower bound of that
  time, 35, to be the exact value, with weaker evidence than for R(5,5) = 43; Exoo raised that bound
  to 36 in 2012. The statement is the same expectation for the present lower bound.
- A proof settles the problem: `R(4,6) = 36`.
- A disproof shows `R(4,6) ≠ 36`. With Exoo's graph this means that a graph on 36 vertices with no
  4-clique and no independent 6-set exists, so `R(4,6) ≥ 37`. That improves the lower bound but does
  not determine `R(4,6)`: the values 37 to 41 would remain.

Reading of the definitions:
- `IsGraphRamsey n k l`: every simple graph on `Fin n` contains a `k`-clique or an independent set of
  size `l`, written as "no graph avoids both". An independent set of `G` is a clique of `Gᶜ`. It is
  the definition of the same name in `FormalConjectures/Wikipedia/RamseyNumbers.lean`, where
  `R(k, l) = sInf {n | IsGraphRamsey n k l}`.
- `IsLeast S 36` says that 36 lies in `S` and is a lower bound of `S`, so it is "the least `n`" of the
  source, and it contains both halves: `R(4,6) ≤ 36` (36 is in the set) and `R(4,6) ≥ 36` (nothing
  smaller is).
-/

namespace OMA.S_the_exact_value_of_the_ramsey_number_r_4_6_p_0058

/-- Every simple graph on `n` vertices contains a clique of size `k` or an independent set of
size `l` (a clique of size `l` in the complement). -/
def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree l)

/-- `R(4,6) = 36`: 36 is the least `n` such that every simple graph on `n` vertices contains a
clique of size 4 or an independent set of size 6. -/
theorem main : IsLeast {n : ℕ | IsGraphRamsey n 4 6} 36 := by
  sorry

end OMA.S_the_exact_value_of_the_ramsey_number_r_4_6_p_0058
