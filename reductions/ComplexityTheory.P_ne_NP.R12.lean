import FormalConjectures.Millennium.PvsNP

/-!
# Total search: `TFNP ⊄ FP` implies `P ≠ NP`

This reduction proves the observation of Megiddo and Papadimitriou that, if `P = NP`, every
total `NP` search problem can be solved in polynomial time. A total search problem is a
polynomial-time relation `R` such that every input `x` has a solution `w` with
`|w| ≤ |x| ^ k + k`. Such problems form `TFNP`. Factoring, finding a collision of a
length-compressing map, and finding an approximate Nash equilibrium are all of this kind.
Contrapositively, one total search problem that no polynomial-time function solves gives the
target. That statement, `TFNP ⊄ FP`, is `H1`. It is the open core.

The proof of `main`. Assume `P = NP`. Then every `NP` language is decided in polynomial time,
and the bounded witness search `H2` (the statement proved for
`ComplexityTheory.P_ne_NP.R2.H1`) gives a polynomial-time `find` with the following property.
`find (x, budget)` is `[]` exactly when no witness of length at most `|budget|` exists, and
otherwise it is `true :: w` for such a witness `w`. Run `find` with the unary budget
`0 ^ (|x| ^ k + k)` and drop the tag bit. This is a polynomial-time function (`H3`). By
totality, every `x` has a witness within the budget, so the output is always a solution of `R`.
That contradicts `H1`.

* `H1` (open core): some total polynomial-time search problem has no polynomial-time solver.
* `H2` (true, already proved as `ComplexityTheory.P_ne_NP.R2.H1`): under polynomial-time
  decision for `NP`, bounded witness search is polynomial-time.
* `H3` (true, Turing-machine closure): appending a unary budget of length `|x| ^ k + k`,
  running a polynomial-time function and dropping the first output bit is polynomial-time.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R12

open ComplexityTheory

/-- `TFNP ⊄ FP`: some polynomial-time relation `R` is total with solutions of length at most
`|x| ^ k + k`, yet every polynomial-time function `f` fails on some input. -/
def H1 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧ R (x, w) = true) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool, R (x, f x) = false

/-- Under polynomial-time decision for NP, uniform bounded witness search has
polynomial running time. The second input supplies the witness budget in unary.
An empty output signals failure and a leading true tags an actual witness.
This is verbatim the statement `ComplexityTheory.P_ne_NP.R2.H1`. -/
def H2 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
  ∀ R : (List Bool × List Bool) → Bool, IsPolyTime R →
      ∃ find : (List Bool × List Bool) → List Bool, IsPolyTime find ∧
        ∀ x budget : List Bool,
          (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
          (find (x, budget) ≠ [] → ∃ w : List Bool,
            w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)

/-- Supplying the unary budget `0 ^ (|x| ^ k + k)` to a polynomial-time function of two
arguments and dropping the first output bit is polynomial-time. -/
def H3 : Prop :=
  ∀ (k : ℕ) (g : List Bool × List Bool → List Bool), IsPolyTime g →
    IsPolyTime (fun x : List Bool => (g (x, List.replicate (x.length ^ k + k) false)).tail)

/-- With a correct bounded search routine `find`, the tagged output on a budget that admits a
witness is `true :: w` for a solution `w`, so its tail is a solution. -/
theorem tail_solves (R : List Bool × List Bool → Bool) (find : List Bool × List Bool → List Bool)
    (hfind : ∀ x budget : List Bool,
      (find (x, budget) = [] ↔ ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
      (find (x, budget) ≠ [] → ∃ w : List Bool,
        w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w))
    (x budget : List Bool)
    (hex : ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) :
    R (x, (find (x, budget)).tail) = true := by
  have hne : find (x, budget) ≠ [] := fun h => ((hfind x budget).1.1 h) hex
  obtain ⟨w, -, hw, heq⟩ := (hfind x budget).2 hne
  rw [heq, List.tail_cons]
  exact hw

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro ⟨k, R, hR, total, hard⟩ search closure same
  have hp (L : DecisionProblem) (inNP : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rw [same]
    exact inNP
  obtain ⟨find, hfindTime, hfind⟩ := search hp R hR
  obtain ⟨x, hx⟩ := hard _ (closure k find hfindTime)
  have hsol : R (x, (find (x, List.replicate (x.length ^ k + k) false)).tail) = true := by
    refine tail_solves R find hfind x _ ?_
    obtain ⟨w, hw, hRw⟩ := total x
    exact ⟨w, by rw [List.length_replicate]; exact hw, hRw⟩
  rw [hsol] at hx
  exact Bool.noConfusion hx

end OMA.R_ComplexityTheory_P_ne_NP_R12
