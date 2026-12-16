import FormalConjectures.Millennium.PvsNP

/-!
# The padding argument: `EXP ≠ NEXP` implies `P ≠ NP`

This reduction proves the classical upward translation by padding: if `P = NP`, then every
language in nondeterministic exponential time is in deterministic exponential time.
Contrapositively, a language in `NEXP` outside `EXP` gives the target. That separation is `H1`.

The classes are the standard ones, over the bitstring encoding used by
`ComplexityTheory.IsPolyTime`:
* `EXP` is the class of languages decided by a multi-stack Turing machine
  (`Turing.TM2ComputableInTime`) whose running time on inputs of length `n` is at most `2 ^ q(n)`
  for a polynomial `q`;
* `L ∈ NEXP` iff there are a polynomial `p` and a polynomial-time verifier `R` such that `L x`
  holds iff some certificate `w` with `|w| ≤ 2 ^ p(|x|)` has `R (x, w)`. This is the certificate
  characterization of `⋃ₖ NTIME(2 ^ (n ^ k))`, the verbatim analogue of the definition of `NP`
  with exponentially long certificates.

The proof of `main`. Let `L ∈ NEXP` via `p` and `R`, and assume `P = NP`. Consider the padded
language `L' = {delimit x ++ 1^(2^p(|x|)) | x ∈ L}`. Its input already has length at least the
certificate bound `2^p(|x|)`, so `L'` has an ordinary `NP` verifier with certificate bound `|y|`:
the verifier `R'` parses `y`, checks the padding and the certificate length, and runs `R`.
`R'` is polynomial-time (`H2`). Under `P = NP`, `L'` is in `P`. Deciding `L` then means writing
down the padded input `delimit x ++ 1^(2^p(|x|))`, which takes exponential time, and running the
polynomial-time decider of `L'` on it. That takes time polynomial in `2^p(|x|)`, which is `H3`.
So `L ∈ EXP`, which contradicts `H1`.

`H2` and `H3` are closure properties of the Turing-machine model: a parse-and-check wrapper
around a polynomial-time verifier, and exponential-time padding followed by a polynomial-time
decider. `H1` is the open separation `EXP ≠ NEXP`. It implies the target by this proof.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R11

open ComplexityTheory BitstringEncoding

/-- Some language in nondeterministic exponential time (polynomial-time verifier, certificates
of length at most `2 ^ p(|x|)`) is not decided by any Turing machine running in time
`2 ^ q(n)` for a polynomial `q`. This is `NEXP ⊄ EXP`. -/
def H1 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    L ∉ {L : DecisionProblem | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime
        (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
        (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
      ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- The padded verifier is polynomial-time: parse `y` as `delimit x ++ pad`, check that `pad`
is the all-ones string of length `2 ^ p(|x|)` and that the certificate is no longer than
`pad`, then run the polynomial-time verifier `R` on `(x, w)`. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
    IsPolyTime (fun yw : List Bool × List Bool =>
      match undelimit yw.1 with
      | none => false
      | some xs =>
        decide (xs.2 = List.replicate (2 ^ p.eval xs.1.length) true) &&
          decide (yw.2.length ≤ xs.2.length) && R (xs.1, yw.2))

/-- Padding an input `x` to `delimit x ++ 1^(2^p(|x|))` and running a polynomial-time decider
on the result takes time `2 ^ q(n)` for some polynomial `q`. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTime D →
    (fun x : List Bool => D (delimit x ++ List.replicate (2 ^ p.eval x.length) true)) ∈
      {L : DecisionProblem | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
        ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- The padded verifier, characterized on padded inputs. -/
theorem padded_verifier (h2 : H2) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : IsPolyTime R) :
    ∃ F : List Bool × List Bool → Bool, IsPolyTime F ∧
      ∀ x pad w : List Bool, F (delimit x ++ pad, w) =
        (decide (pad = List.replicate (2 ^ p.eval x.length) true) &&
          decide (w.length ≤ pad.length) && R (x, w)) :=
  ⟨_, h2 p R hR, fun x pad w => by simp only [undelimit_delimit]⟩

/-- Under `P = NP`, every `NEXP` language is decided by padding its input with
`1^(2^p(|x|))` and running a polynomial-time decider. -/
theorem padded_decider (h2 : H2) (eq : P = NP) (L : DecisionProblem) (p : Polynomial ℕ)
    (R : List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (hL : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) :
    ∃ D : List Bool → Bool, IsPolyTime D ∧
      L = fun x => D (delimit x ++ List.replicate (2 ^ p.eval x.length) true) := by
  classical
  obtain ⟨F, hF, hFeq⟩ := padded_verifier h2 p R hR
  let L' : DecisionProblem := fun y =>
    decide (∃ w : List Bool, w.length ≤ y.length ∧ F (y, w) = true)
  have hNP : L' ∈ NP := by
    refine ⟨Polynomial.X, F, hF, fun y => ?_⟩
    simp only [L', decide_eq_true_eq, Polynomial.eval_X]
  have hP : L' ∈ P := by
    rw [eq]
    exact hNP
  refine ⟨L', hP, ?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [hL x]
  simp only [L', decide_eq_true_eq, hFeq, Bool.and_eq_true, decide_true, true_and,
    List.length_append, List.length_replicate]
  constructor
  · rintro ⟨w, hw, hR⟩
    exact ⟨w, le_trans hw (Nat.le_add_left _ _), hw, hR⟩
  · rintro ⟨w, -, hw, hR⟩
    exact ⟨w, hw, hR⟩

theorem main : H1 → H2 → H3 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro ⟨L, p, R, hR, hL, hnot⟩ h2 h3 eq
  obtain ⟨D, hD, rfl⟩ := padded_decider h2 eq L p R hR hL
  exact hnot (h3 p D hD)

end OMA.R_ComplexityTheory_P_ne_NP_R11
