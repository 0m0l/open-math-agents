import OMAReductions.R_ComplexityTheory_P_ne_NP_R11

/-!
# Complement closure of `EXP`: `NEXP ≠ coNEXP` implies `NEXP ⊄ EXP`

This reduction reduces the open separation `NEXP ⊄ EXP` (`OMA.R_ComplexityTheory_P_ne_NP_R11.H1`)
to the stronger separation `NEXP ≠ coNEXP` (`H1`) together with the inclusion `EXP ⊆ NEXP` (`H2`),
proving directly inside the reduction that `EXP` is closed under complement (`EXP = coEXP`).

* **`H1` (`NEXP ≠ coNEXP`)**: there exists a language `L ∈ NEXP` whose complement `Lᶜ` is not
  in `NEXP` (with the same certificate-based definition of `NEXP` used in `R11` and in
  `ComplexityTheory.NP_ne_coNP.R9`).
* **`H2` (`EXP ⊆ NEXP`)**: every decision problem decided by a deterministic multi-stack Turing
  machine (`Turing.TM2ComputableInTime`) in time at most `2 ^ q(n)` admits a polynomial-time
  verifier with certificates of length at most `2 ^ p(|x|)`.

## Proof of `main`

Given `L ∈ NEXP` with `Lᶜ ∉ NEXP` from `H1`, assume for contradiction that `L ∈ EXP` via a
`FinTM2` machine `c` running in time `c.time n ≤ 2 ^ q(n)`. Because `BitstringEncoding Bool`
encodes `b : Bool` as the singleton list `[b]`, composing `c.outputAlphabet` with the Boolean
negation equivalence `Bool.not : Bool ≃ Bool` yields a `TM2ComputableInTime` decider for `Lᶜ`
with the exact same machine `c.tm` and exact same time bound `c.time`. Hence `Lᶜ ∈ EXP`.
Applying `H2` (`EXP ⊆ NEXP`) gives `Lᶜ ∈ NEXP`, contradicting `H1`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1

open ComplexityTheory BitstringEncoding

/-- Some language in `NEXP` (polynomial-time verifier, certificates of length at most
`2 ^ p(|x|)`) has a complement that is not in `NEXP`. This is `NEXP ≠ coNEXP`. -/
def H1 : Prop :=
  ∃ (L : DecisionProblem) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    Lᶜ ∉ {M : DecisionProblem | ∃ (p' : Polynomial ℕ) (R' : List Bool × List Bool → Bool),
      IsPolyTime R' ∧ ∀ x : List Bool, M x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ p'.eval x.length ∧ R' (x, w) = true}

/-- Deterministic exponential time is contained in nondeterministic exponential time
(`EXP ⊆ NEXP`): every decision problem decided by a multi-stack Turing machine in time
at most `2 ^ q(n)` admits a polynomial-time verifier with certificates of length at most
`2 ^ p(|x|)`. -/
def H2 : Prop :=
  ∀ (L : DecisionProblem) (q : Polynomial ℕ)
    (c : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode L),
    (∀ n : ℕ, c.time n ≤ 2 ^ q.eval n) →
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      IsPolyTime R ∧
      ∀ x : List Bool, L x = true ↔
        ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R11.H1 := by
  rintro ⟨L, p, R, hR, hL, hnot⟩ hExpSub
  refine ⟨L, p, R, hR, hL, ?_⟩
  rintro ⟨q, c, htime⟩
  let eNot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let c' : Turing.TM2ComputableInTime
      (BitstringEncoding.toEncoding : Computability.Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode Lᶜ :=
    { tm := c.tm
      inputAlphabet := c.inputAlphabet
      outputAlphabet := c.outputAlphabet.trans eNot
      time := c.time
      outputsFun := fun x => by
        have h := c.outputsFun x
        have hout :
            List.map (c.outputAlphabet.trans eNot).invFun
              ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (Lᶜ x)) =
            List.map c.outputAlphabet.invFun
              ((BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode (L x)) := by
          change [(c.outputAlphabet.trans eNot).invFun (!L x)] = [c.outputAlphabet.invFun (L x)]
          simp [eNot]
        rw [hout]
        exact h }
  exact hnot (hExpSub Lᶜ q c' htime)

end OMA.R_ComplexityTheory_P_ne_NP_R11_H1_R1
