import FormalConjectures.Millennium.PvsNP

/-!
# NP ≠ coNP from the absence of NP-hard total search problems

A total `NP` search problem (the class `TFNP`) is a polynomial-time relation `R` such that every
input `x` has a solution `w` of polynomial length. Megiddo and Papadimitriou showed that if a
total search problem is `NP`-hard, then `NP = coNP`. Here `NP`-hard means that every `NP`
language `L` is decided by one polynomial-time query: there are polynomial-time maps `f` and `g`
with `g (x, w) = L x` whenever `w` solves `R` at `f x`. So "no total search problem is
`NP`-hard" (`H1`) follows from `NP ≠ coNP`. This file proves the converse. It is the classical
equivalence between `NP ≠ coNP` and the `NP`-hardness barrier for `TFNP`. The barrier explains
why factoring, `PPAD` and `PLS` problems are not expected to be `NP`-hard.

The proof of `main`. Assume `NP = coNP`.
* Take an `NP`-complete language `K` (`H2`) with a verifier `V` and certificate bound `p`.
  Since `K ∈ coNP`, the complement `Kᶜ` has a verifier `V'` with certificate bound `p'`.
* Let `R (x, true :: w)` check `|w| ≤ p |x|` and `V (x, w)`. Let `R (x, false :: w)` check
  `|w| ≤ p' |x|` and `V' (x, w)`. `R` is polynomial-time (`H3`).
* `R` is total. If `K x` holds, a `V`-certificate tagged `true` solves `R` at `x`. Otherwise a
  `V'`-certificate tagged `false` does. Its length is at most `p |x| + p' |x| + 1`.
* `R` is `NP`-hard. For `L ∈ NP`, let `f` reduce `L` to `K`, and let `g` read the tag bit of the
  solution (`H4`). A solution tagged `true` certifies `K (f x)`, and a solution tagged `false`
  certifies `Kᶜ (f x)`. In both cases the tag equals `K (f x) = L x`.

This contradicts `H1`.

* `H1` (open core, equivalent to the target): no total `NP` search problem is `NP`-hard.
* `H2` (true, Cook–Levin type): some `NP` language is `NP`-complete under polynomial-time
  many-one reductions. It is verbatim `ComplexityTheory.NP_ne_coNP.R6.H2`.
* `H3` (true, Turing-machine closure): dispatching on the tag bit of the certificate between two
  bounded polynomial-time verifiers is polynomial-time.
* `H4` (true, Turing-machine closure): reading the first bit of the second component is
  polynomial-time.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R11

open ComplexityTheory

/-- No total `NP` search problem is `NP`-hard. Total: every input has a solution of polynomial
length. `NP`-hard: every `NP` language `L` is decided by a polynomial-time `g` applied to the
input and any solution at a polynomial-time image `f x`. -/
def H1 : Prop :=
  ¬∃ (q : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R (x, w) = true) ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ (f : List Bool → List Bool) (g : List Bool × List Bool → Bool),
        IsPolyTime f ∧ IsPolyTime g ∧ ∀ x w : List Bool, R (f x, w) = true → g (x, w) = L x

/-- Some language in `NP` is NP-complete under polynomial-time many-one reductions. -/
def H2 : Prop :=
  ∃ K : DecisionProblem, K ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP →
      ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, L x = K (f x)

/-- Dispatching on the tag bit of the certificate between two length-bounded polynomial-time
verifiers is polynomial-time. -/
def H3 : Prop :=
  ∀ (V V' : List Bool × List Bool → Bool) (p p' : Polynomial ℕ), IsPolyTime V → IsPolyTime V' →
    IsPolyTime (fun xw : List Bool × List Bool =>
      match xw.2 with
      | [] => false
      | true :: w => decide (w.length ≤ p.eval xw.1.length) && V (xw.1, w)
      | false :: w => decide (w.length ≤ p'.eval xw.1.length) && V' (xw.1, w))

/-- Reading the first bit of the second component (default `false`) is polynomial-time. -/
def H4 : Prop :=
  IsPolyTime (fun xw : List Bool × List Bool => xw.2.headD false)

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.NP_ne_coNP := by
  rintro h1 ⟨K, hK, hcomplete⟩ dispatch headBit same
  have hKco : K ∈ coNP := same ▸ hK
  obtain ⟨p, V, hV, hVspec⟩ := hK
  obtain ⟨p', V', hV', hV'spec⟩ := hKco
  refine h1 ⟨p + p' + 1, fun xw : List Bool × List Bool =>
      match xw.2 with
      | [] => false
      | true :: w => decide (w.length ≤ p.eval xw.1.length) && V (xw.1, w)
      | false :: w => decide (w.length ≤ p'.eval xw.1.length) && V' (xw.1, w),
    dispatch V V' p p' hV hV', ?_, ?_⟩
  · intro x
    cases hKx : K x with
    | true =>
      obtain ⟨w, hw, hVw⟩ := (hVspec x).1 hKx
      refine ⟨true :: w, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simp only [hw, decide_true, hVw, Bool.and_self]
    | false =>
      have hc : Kᶜ x = true := by
        show (!K x) = true
        rw [hKx]
        rfl
      obtain ⟨w, hw, hVw⟩ := (hV'spec x).1 hc
      refine ⟨false :: w, ?_, ?_⟩
      · simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · simp only [hw, decide_true, hVw, Bool.and_self]
  · intro L hL
    obtain ⟨f, hf, hred⟩ := hcomplete L hL
    refine ⟨f, fun xw : List Bool × List Bool => xw.2.headD false, hf, headBit, ?_⟩
    intro x w hR
    rw [hred x]
    match w, hR with
    | true :: w, hR =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
      exact ((hVspec (f x)).2 ⟨w, hR.1, hR.2⟩).symm
    | false :: w, hR =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hR
      have hc : Kᶜ (f x) = true := (hV'spec (f x)).2 ⟨w, hR.1, hR.2⟩
      have hc' : (!K (f x)) = true := hc
      cases hk : K (f x) with
      | false => rfl
      | true => rw [hk] at hc'; exact absurd hc' Bool.false_ne_true

end OMA.R_ComplexityTheory_NP_ne_coNP_R11
