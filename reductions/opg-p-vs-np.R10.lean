import OMAStatements.S_opg_p_vs_np

/-!
# Total search at the second level: `TFΣ₂ ⊄ FP` implies `P ≠ NP`

A total `Σ₂` search problem asks, for every input `x`, for a string `w` of length at most
`|x| ^ k + k` that no short challenge refutes. A refutation is a string `y` with
`|y| ≤ |encodeBitPair (x, w)| ^ k + k` and `R (encodeBitPair (x, w), y) = true`, for a
polynomial-time verifier `R`. Totality says that every input has an unrefutable answer. These
problems form the class `TFΣ₂`. Two examples:

* Exact `NP` optimization. A solution `w` is refuted by a feasible `y` of strictly larger
  value, so the unrefutable answers are exactly the feasible optimal solutions (when
  infeasible strings are also refuted, by the empty challenge, say).
* Range avoidance. Given a circuit `C` from `n` to `n + 1` bits, find a string outside its
  range. An answer `w` is refuted by a preimage `y` with `C y = w`, and totality is the
  pigeonhole principle.

Every total `NP` search problem is such a problem with challenges ignored. So the core `H4`
below, `TFΣ₂ ⊄ FP`, is implied by `TFNP ⊄ FP` (the core of `opg-p-vs-np.R5`), and it is
weaker.

Functions are computed by multi-stack Turing machines in polynomial time, with the statement's
conventions: identity encoding on bitstrings and `encodeBitPair` on pairs of bitstrings.

The proof of `main`. Assume `PClass = NPClass`.
* The refutable language `V z ↔ ∃ y, |y| ≤ |z| ^ k + k ∧ R (z, y) = true` is in `NPClass`
  with the verifier `R` itself, so it is in `PClass`.
* Its complement is in `PClass` (`H1`). Run on `encodeBitPair (x, w)`, the same machine is a
  polynomial-time verifier `S (x, w) = !V (encodeBitPair (x, w))`, because the verifier input
  encoding is exactly `encodeBitPair`.
* Bounded witness search `H2` gives a polynomial-time `find` for `S`. It is run on the unary
  budget `0 ^ (|x| ^ k + k)`, and the tag bit is dropped. That map is polynomial-time (`H3`).
  The budget also enforces the length bound on the answer.
* By totality, a witness of `S` exists within the budget. So the output is always an
  unrefutable answer, which contradicts `H4`.

* `H1` (true, TM closure): negation preserves polynomial-time decidability. This is verbatim
  `opg-p-vs-np.R2.H1`.
* `H2` (true, search to decision): verbatim `opg-p-vs-np.R5.H2`.
* `H3` (true, TM closure): verbatim `opg-p-vs-np.R5.H3`.
* `H4` (open core): some total `Σ₂` search problem has no polynomial-time solver.
-/

namespace OMA.R_opg_p_vs_np_R10

open Computability Turing OMA.S_opg_p_vs_np

/-- Polynomial-time decision problems are closed under Boolean negation. -/
def H1 : Prop :=
  ∀ L : List Bool → Bool, IsPolyTimeDecision L → IsPolyTimeDecision (fun x => !L x)

/-- If every `NPClass` language is decidable in polynomial time, then bounded witness search
for a polynomial-time verifier is computable in polynomial time. The second input supplies the
certificate budget in unary. An empty output signals failure and a leading `true` tags an
actual certificate. -/
def H2 : Prop :=
  (∀ L : List Bool → Bool, L ∈ NPClass → IsPolyTimeDecision L) →
  ∀ R : List Bool × List Bool → Bool, IsPolyTimeVerifier R →
    ∃ find : List Bool × List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime encodeBitPair id find) ∧
      ∀ x budget : List Bool,
        (find (x, budget) = [] ↔
          ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
        (find (x, budget) ≠ [] → ∃ w : List Bool,
          w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w)

/-- Supplying the unary budget `0 ^ (|x| ^ k + k)` to a polynomial-time function of two
arguments and dropping the first output bit is computable in polynomial time. -/
def H3 : Prop :=
  ∀ (k : ℕ) (g : List Bool × List Bool → List Bool),
    Nonempty (TM2ComputableInPolyTime encodeBitPair id g) →
    Nonempty (TM2ComputableInPolyTime id id
      (fun x : List Bool => (g (x, List.replicate (x.length ^ k + k) false)).tail))

/-- `TFΣ₂ ⊄ FP`: for some polynomial-time refutation verifier `R`, every input `x` has an
answer `w` with `|w| ≤ |x| ^ k + k` that no challenge `y` with
`|y| ≤ |encodeBitPair (x, w)| ^ k + k` refutes, yet every polynomial-time function `f`
outputs, on some input, a string that is too long or refuted. -/
def H4 : Prop :=
  ∃ (k : ℕ) (R : List Bool × List Bool → Bool), IsPolyTimeVerifier R ∧
    (∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (encodeBitPair (x, w)).length ^ k + k →
        R (encodeBitPair (x, w), y) = false) ∧
    ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
      ∃ x : List Bool, ¬ ((f x).length ≤ x.length ^ k + k ∧
        ∀ y : List Bool, y.length ≤ (encodeBitPair (x, f x)).length ^ k + k →
          R (encodeBitPair (x, f x), y) = false)

/-- A polynomial-time decider, run on an encoded pair, is a polynomial-time verifier: the
verifier input encoding is exactly `encodeBitPair`. -/
theorem verifier_of_decision (D : List Bool → Bool) (hD : IsPolyTimeDecision D) :
    IsPolyTimeVerifier (fun q => D (encodeBitPair q)) := by
  obtain ⟨M⟩ := hD
  exact ⟨⟨M.toTM2ComputableAux, M.time, fun q => M.outputsFun (encodeBitPair q)⟩⟩

/-- With a correct bounded search routine `find`, the tagged output on a budget that allows a
certificate is `true :: w` for a certificate `w` within the budget, so its tail is one. -/
theorem tail_solves (R : List Bool × List Bool → Bool) (find : List Bool × List Bool → List Bool)
    (hfind : ∀ x budget : List Bool,
      (find (x, budget) = [] ↔
        ¬ ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) ∧
      (find (x, budget) ≠ [] → ∃ w : List Bool,
        w.length ≤ budget.length ∧ R (x, w) = true ∧ find (x, budget) = true :: w))
    (x budget : List Bool)
    (hex : ∃ w : List Bool, w.length ≤ budget.length ∧ R (x, w) = true) :
    (find (x, budget)).tail.length ≤ budget.length ∧ R (x, (find (x, budget)).tail) = true := by
  have hne : find (x, budget) ≠ [] := fun h => ((hfind x budget).1.1 h) hex
  obtain ⟨w, hlen, hw, heq⟩ := (hfind x budget).2 hne
  rw [heq, List.tail_cons]
  exact ⟨hlen, hw⟩

/-- If `PClass = NPClass`, every total `Σ₂` search problem with refutation verifier `R` has a
polynomial-time solver. -/
theorem solver (neg : H1) (search : H2) (budget : H3) (same : PClass = NPClass) (k : ℕ)
    (R : List Bool × List Bool → Bool) (hR : IsPolyTimeVerifier R)
    (total : ∀ x : List Bool, ∃ w : List Bool, w.length ≤ x.length ^ k + k ∧
      ∀ y : List Bool, y.length ≤ (encodeBitPair (x, w)).length ^ k + k →
        R (encodeBitPair (x, w), y) = false) :
    ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ x : List Bool, (f x).length ≤ x.length ^ k + k ∧
        ∀ y : List Bool, y.length ≤ (encodeBitPair (x, f x)).length ^ k + k →
          R (encodeBitPair (x, f x), y) = false := by
  classical
  have hp (L : List Bool → Bool) (inNP : L ∈ NPClass) : IsPolyTimeDecision L := by
    change L ∈ PClass
    rw [same]
    exact inNP
  let V : List Bool → Bool := fun z =>
    decide (∃ y : List Bool, y.length ≤ z.length ^ k + k ∧ R (z, y) = true)
  have hV : V ∈ NPClass := by
    refine ⟨Polynomial.X ^ k + Polynomial.C k, R, hR, fun z => ?_⟩
    simp only [V, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, decide_eq_true_eq]
  let S : List Bool × List Bool → Bool := fun q => !V (encodeBitPair q)
  have hS : IsPolyTimeVerifier S := verifier_of_decision _ (neg V (hp V hV))
  have keyS : ∀ x w, S (x, w) = true ↔
      ∀ y : List Bool, y.length ≤ (encodeBitPair (x, w)).length ^ k + k →
        R (encodeBitPair (x, w), y) = false := by
    intro x w
    simp only [S, V, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_exists, not_and, Bool.not_eq_true]
  obtain ⟨find, hfindTime, hfind⟩ := search hp S hS
  refine ⟨_, budget k find hfindTime, fun x => ?_⟩
  obtain ⟨w, hw, hall⟩ := total x
  obtain ⟨hlen, hsol⟩ := tail_solves S find hfind x (List.replicate (x.length ^ k + k) false)
    ⟨w, by rw [List.length_replicate]; exact hw, (keyS x w).2 hall⟩
  rw [List.length_replicate] at hlen
  exact ⟨hlen, (keyS x _).1 hsol⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_p_vs_np.main := by
  rintro neg search budget ⟨k, R, hR, total, hard⟩ same
  obtain ⟨f, hf, hsolves⟩ := solver neg search budget same k R hR total
  obtain ⟨x, hx⟩ := hard f hf
  exact hx (hsolves x)

end OMA.R_opg_p_vs_np_R10
