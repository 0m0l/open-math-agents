import OMAReductions.R_ComplexityTheory_P_ne_NP_R13

-- Credit: @Zauberio

/-!
# `NP ⊄ P/poly` implies Mahaney's theorem (no sparse `NP`-complete language)

This reduction formalizes Meyer's / Berman–Hartmanis's classic circuit-complexity route to
Mahaney's conjecture (`ComplexityTheory.P_ne_NP.R13.H1`):

* `H1`: Every sparse language `S` (having at most `n ^ c + c` accepted strings of length `n`)
  admits a polynomial-size family of NAND circuits (`S ∈ P/poly`).
* `H2`: Polynomial-time many-one reducibility preserves polynomial-size NAND circuits: if
  `L x = S (f x)` for a polynomial-time `f` and `S ∈ P/poly`, then `L ∈ P/poly`.
* `H3` (open core): `NP ⊄ P/poly`, i.e., some language in `NP` has no polynomial-size NAND
  circuit family.

If a sparse language `S` were `NP`-hard under polynomial-time many-one reductions, then by `H1`
and `H2` every language in `NP` would have polynomial-size NAND circuits, contradicting `H3`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1

open ComplexityTheory

/-- Every sparse language has polynomial-size NAND circuits. -/
def H1 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  ∀ S : DecisionProblem,
    (∃ c : ℕ, ∀ n : ℕ,
      Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ n ^ c + c) →
    ∃ d : ℕ, ∀ n : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
      g.1.length ≤ n ^ d + d ∧ ∀ x : List Bool, x.length = n → run g x = S x

/-- Languages polynomial-time many-one reducible to a language with polynomial-size NAND
circuits also have polynomial-size NAND circuits. -/
def H2 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  ∀ (L S : DecisionProblem) (f : List Bool → List Bool),
    IsPolyTime f → (∀ x : List Bool, L x = S (f x)) →
    (∃ d : ℕ, ∀ m : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
      g.1.length ≤ m ^ d + d ∧ ∀ y : List Bool, y.length = m → run g y = S y) →
    ∃ d : ℕ, ∀ n : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
      g.1.length ≤ n ^ d + d ∧ ∀ x : List Bool, x.length = n → run g x = L x

/-- `NP ⊄ P/poly`: some language in `NP` does not have polynomial-size NAND circuits. -/
def H3 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  ∃ L : DecisionProblem, L ∈ NP ∧
    ¬ ∃ d : ℕ, ∀ n : ℕ, ∃ g : List (ℕ × ℕ) × ℕ,
      g.1.length ≤ n ^ d + d ∧ ∀ x : List Bool, x.length = n → run g x = L x

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R13.H1 := by
  rintro hsparse hred ⟨L, hLNP, hLhard⟩ S _ hSsparse hShard
  obtain ⟨f, hf, hEq⟩ := hShard L hLNP
  exact hLhard (hred L S f hf hEq (hsparse S hSsparse))

end OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1
