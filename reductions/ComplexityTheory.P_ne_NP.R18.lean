import FormalConjectures.Millennium.PvsNP

/-!
# Total search at the second level: `TFΣ₂ ⊄ FP` implies `P ≠ NP`

A total `Σ₂` search problem asks, for every input `x`, for a string `w` of length at most
`|x| ^ k + k` that no short challenge refutes. A refutation is a string `y` with
`|y| ≤ |delimit x ++ w| ^ k + k` and `R (delimit x ++ w, y) = true`, for a polynomial-time `R`.
Totality says that every input has an unrefutable answer. These problems form the class
`TFΣ₂`. Two examples:

* Exact `NP` optimization. A solution `w` is refuted by a feasible `y` of strictly larger
  value, so the unrefutable answers are exactly the feasible optimal solutions (when
  infeasible strings are also refuted, by the empty challenge, say).
* Range avoidance. Given a circuit `C` from `n` to `n + 1` bits, find a string outside its
  range. An answer `w` is refuted by a preimage `y` with `C y = w`, and totality is the
  pigeonhole principle.

Every total `NP` search problem is such a problem with challenges ignored. So the core `H4`
below, `TFΣ₂ ⊄ FP`, is implied by `TFNP ⊄ FP` (the core of `ComplexityTheory.P_ne_NP.R12`),
and it is weaker.

The proof of `main`. Assume `P = NP`.
* The refutable language `V z ↔ ∃ y, |y| ≤ |z| ^ k + k ∧ R (z, y) = true` is in `NP` with the
  verifier `R` itself, so it is a polynomial-time decider.
* The answer check `S (x, w) = decide (|w| ≤ |x| ^ k + k) && !V (delimit x ++ w)` is then
  polynomial-time (`H1`, the statement `ComplexityTheory.P_ne_NP.R9.H2`).
* The bounded witness search `H2` (the statement `ComplexityTheory.P_ne_NP.R2.H1`, which has
  a merged proof) gives a polynomial-time `find` for `S`. It is run on the unary budget
  `0 ^ (|x| ^ k + k)`, and the tag bit is dropped. That map is polynomial-time (`H3`, the
  statement `ComplexityTheory.P_ne_NP.R12.H3`).
* By totality, a witness of `S` exists within the budget. So the output is always an
  unrefutable answer, which contradicts `H4`.

* `H1` (true, TM closure): a witness-bound check followed by a negated polynomial-time
  decider on `delimit x ++ w` is polynomial-time.
* `H2` (true, proved upstream as `ComplexityTheory.P_ne_NP.R2.H1`): under polynomial-time
  decision for `NP`, bounded witness search is polynomial-time.
* `H3` (true, TM closure): appending a unary budget and dropping the first output bit is
  polynomial-time.
* `H4` (open core): some total `Σ₂` search problem has no polynomial-time solver.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R18

open ComplexityTheory BitstringEncoding

/-- A witness-bound check followed by a negated polynomial-time decider on the delimited pair
`delimit x ++ w` is a polynomial-time verifier. This is verbatim the statement
`ComplexityTheory.P_ne_NP.R9.H2`. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    IsPolyTime (fun xw : List Bool × List Bool =>
      decide (xw.2.length ≤ p.eval xw.1.length) && !D (delimit xw.1 ++ xw.2))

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
arguments and dropping the first output bit is polynomial-time. This is verbatim the statement
`ComplexityTheory.P_ne_NP.R12.H3`. -/
def H3 : Prop :=
  ∀ (k : ℕ) (g : List Bool × List Bool → List Bool), IsPolyTime g →
    IsPolyTime (fun x : List Bool => (g (x, List.replicate (x.length ^ k + k) false)).tail)

/-- `TFΣ₂ ⊄ FP`: for some polynomial-time refutation relation `R`, every input `x` has an
answer `w` with `|w| ≤ |x| ^ k + k` that no challenge `y` with
`|y| ≤ |delimit x ++ w| ^ k + k` refutes, yet every polynomial-time function `f` outputs, on
some input, a string that is too long or refuted. -/
def H4 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (delimit x ++ w).length ^ k + k →
        R (delimit x ++ w, y) = false) ∧
    ∀ f : List Bool → List Bool, IsPolyTime f → ∃ x : List Bool,
      ¬ ((f x).length ≤ x.length ^ k + k ∧
        ∀ y : List Bool, y.length ≤ (delimit x ++ f x).length ^ k + k →
          R (delimit x ++ f x, y) = false)

/-- With a correct bounded search routine `find`, the tagged output on a budget that allows a
witness is `true :: w` for a witness `w`, so its tail is a witness. -/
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

/-- The polynomial `X ^ k + k` evaluates to `n ^ k + k`. -/
theorem eval_pk (k n : ℕ) :
    (Polynomial.X ^ k + Polynomial.C k : Polynomial ℕ).eval n = n ^ k + k := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- If `P = NP`, every total `Σ₂` search problem with refutation relation `R` has a
polynomial-time solver. -/
theorem solver (pair : H1) (search : H2) (budget : H3) (same : P = NP) (k : ℕ)
    (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (total : ∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (delimit x ++ w).length ^ k + k →
        R (delimit x ++ w, y) = false) :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x : List Bool,
      (f x).length ≤ x.length ^ k + k ∧
        ∀ y : List Bool, y.length ≤ (delimit x ++ f x).length ^ k + k →
          R (delimit x ++ f x, y) = false := by
  classical
  have hp (L : DecisionProblem) (inNP : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rw [same]
    exact inNP
  let pk : Polynomial ℕ := Polynomial.X ^ k + Polynomial.C k
  let V : DecisionProblem := fun z =>
    decide (∃ y : List Bool, y.length ≤ z.length ^ k + k ∧ R (z, y) = true)
  have keyV : ∀ z, V z = false ↔
      ∀ y : List Bool, y.length ≤ z.length ^ k + k → R (z, y) = false := by
    intro z
    simp only [V, decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
  have hV : V ∈ NP := by
    refine ⟨pk, R, hR, fun z => ?_⟩
    simp only [V, pk, eval_pk, decide_eq_true_eq]
  let S : List Bool × List Bool → Bool := fun xw =>
    decide (xw.2.length ≤ pk.eval xw.1.length) && !V (delimit xw.1 ++ xw.2)
  have hS : IsPolyTime S := pair pk V (hp V hV)
  have keyS : ∀ x w, S (x, w) = true ↔ w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (delimit x ++ w).length ^ k + k →
        R (delimit x ++ w, y) = false := by
    intro x w
    simp only [S, pk, eval_pk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true]
    rw [keyV]
  obtain ⟨find, hfindTime, hfind⟩ := search hp S hS
  refine ⟨_, budget k find hfindTime, fun x => ?_⟩
  refine (keyS x _).1 (tail_solves S find hfind x _ ?_)
  obtain ⟨w, hw, hall⟩ := total x
  exact ⟨w, by rw [List.length_replicate]; exact hw, (keyS x w).2 ⟨hw, hall⟩⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro pair search budget ⟨k, R, hR, total, hard⟩ same
  obtain ⟨f, hf, hsolves⟩ := solver pair search budget same k R hR total
  obtain ⟨x, hx⟩ := hard f hf
  exact hx (hsolves x)

end OMA.R_ComplexityTheory_P_ne_NP_R18
