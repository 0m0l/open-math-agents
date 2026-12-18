import FormalConjectures.Millennium.PvsNP

/-!
# No sparse `NP`-complete language (Mahaney) implies `P ≠ NP`

A language `S` is *sparse* if, for some `c`, at most `n ^ c + c` strings of length `n` lie in
`S`. Mahaney's theorem says that if `P ≠ NP`, then no sparse language in `NP` is `NP`-hard under
polynomial-time many-one reductions. `H1` is that conclusion. This reduction proves the
converse direction, so `H1` is equivalent to the target.

The proof of `main`, assuming `P = NP`:
* The language `S = {[]}` is sparse (at most one string of each length) and lies in `NP`. Its
  verifier ignores the witness and tests whether the input is empty (`H2`).
* Every `L ∈ NP` is then in `P`. So the map `x ↦ if L x then [] else [true]` is polynomial-time
  (`H3`), and it many-one reduces `L` to `S`.
* Hence `S` is a sparse `NP`-complete language, contradicting `H1`.

`H2` and `H3` are closure properties of polynomial time for the encoding used by
`ComplexityTheory.IsPolyTime`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R13

open ComplexityTheory

/-- Mahaney: no sparse language in `NP` is `NP`-hard under polynomial-time many-one
reductions. -/
def H1 : Prop :=
  ∀ S : DecisionProblem, S ∈ NP →
    (∃ c : ℕ, ∀ n : ℕ,
      Fintype.card {v : List.Vector Bool n // S v.toList = true} ≤ n ^ c + c) →
    ¬ ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool, L x = S (f x)

/-- The verifier that ignores its witness and tests whether the input is empty is
polynomial-time. -/
def H2 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool => xw.1.isEmpty)

/-- Mapping the accepted inputs of a polynomial-time decider to `[]` and the rejected inputs to
`[true]` is polynomial-time. -/
def H3 : Prop :=
  ∀ D : DecisionProblem, IsPolyTime D →
    IsPolyTime (fun x : List Bool => if D x = true then ([] : List Bool) else [true])

/-- The language `{[]}` is in `NP`. -/
lemma empty_mem_NP (h2 : H2) : (fun x : List Bool => x.isEmpty) ∈ NP := by
  refine ⟨0, fun xw : List Bool × List Bool => xw.1.isEmpty, h2, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hw⟩
    exact hw

/-- The language `{[]}` has at most one string of each length. -/
lemma empty_sparse (n : ℕ) :
    Fintype.card {v : List.Vector Bool n // v.toList.isEmpty = true} ≤ n ^ 0 + 0 := by
  rw [pow_zero, add_zero, Fintype.card_le_one_iff]
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  apply Subtype.ext
  apply List.Vector.toList_injective
  rw [List.isEmpty_iff.mp hv, List.isEmpty_iff.mp hw]

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  intro h1 h2 h3 same
  apply h1 (fun x : List Bool => x.isEmpty) (empty_mem_NP h2) ⟨0, empty_sparse⟩
  intro L hL
  have hP : L ∈ P := by rwa [same]
  refine ⟨fun x => if L x = true then [] else [true], h3 L hP, fun x => ?_⟩
  cases hx : L x <;> simp [hx]

end OMA.R_ComplexityTheory_P_ne_NP_R13
