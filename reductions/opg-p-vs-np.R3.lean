import OMAStatements.S_opg_p_vs_np

/-!
# The padding argument: `EXP ≠ NEXP` implies `P ≠ NP`

This reduction proves the classical upward translation by padding: if `PClass = NPClass`,
then every language in nondeterministic exponential time is in deterministic exponential time.
Contrapositively, a language in `NEXP` outside `EXP` separates `P` from `NP`. That separation
is `H1`.

The classes use the statement's own conventions (identity input encoding, `encodeBool` output,
verifier inputs paired with `encodeBitPair`):
* `EXP` is the class of languages `L` decided by a multi-stack Turing machine
  (`Turing.TM2ComputableInTime id encodeBool L`) whose running time on inputs of length `n` is
  at most `2 ^ q(n)` for a polynomial `q`;
* `L ∈ NEXP` iff there are a polynomial `p` and a polynomial-time verifier `R` such that `L x`
  holds iff some certificate `w` with `|w| ≤ 2 ^ p(|x|)` has `R (x, w)`. This is the
  certificate characterization of `⋃ₖ NTIME(2 ^ (n ^ k))`, the verbatim analogue of `NPClass`
  with exponentially long certificates.

The proof of `main`. Let `L ∈ NEXP` via `p` and `R`, and assume `PClass = NPClass`. Write
`N(x) = 2 ^ p(|x|)` and `pad(x) = encodeBitsWithEnd x ++ 1^N(x)`. The padded input is already
at least as long as the certificate bound, so the padded language has an ordinary `NPClass`
verifier with certificate bound `|y|`: a verifier `F` that reads the self-delimited `x` off the
front of `y`, checks that the certificate is no longer than the rest of `y`, and runs `R`
(`H2`). Hence `L' y := ∃ w, |w| ≤ |y| ∧ F (y, w)` is in `NPClass`, so in `PClass`, and on
padded inputs `L' (pad x) = L x`. Deciding `L` therefore means writing down `pad x`, which
takes exponential time, and running the polynomial-time decider of `L'` on it. That takes time
polynomial in `2 ^ p(|x|)` (`H3`), so `L ∈ EXP`, contradicting `H1`.

`H2` and `H3` are closure properties of the Turing-machine model: a parse-and-check wrapper
around a polynomial-time verifier, and exponential-time padding followed by a polynomial-time
decider. `H1` is the open separation `NEXP ⊄ EXP`. It implies the target by this proof.
-/

namespace OMA.R_opg_p_vs_np_R3

open Computability OMA.S_opg_p_vs_np

/-- Some language in nondeterministic exponential time (polynomial-time verifier, certificates
of length at most `2 ^ p(|x|)`) is not decided by any Turing machine running in time
`2 ^ q(n)` for a polynomial `q`. This is `NEXP ⊄ EXP`. -/
def H1 : Prop :=
  ∃ (L : List Bool → Bool) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTimeVerifier R ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) ∧
    L ∉ {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
      (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- The padded verifier: for every polynomial-time verifier `R` there is a polynomial-time
verifier `F` that, on a first component of the form `encodeBitsWithEnd x ++ pad`, accepts the
certificate `w` iff `w` is no longer than `pad` and `R (x, w)` holds. (`F` parses the
self-delimiting prefix, compares lengths, and runs `R`.) -/
def H2 : Prop :=
  ∀ R : List Bool × List Bool → Bool, IsPolyTimeVerifier R →
    ∃ F : List Bool × List Bool → Bool, IsPolyTimeVerifier F ∧
      ∀ x pad w : List Bool, F (encodeBitsWithEnd x ++ pad, w) =
        (decide (w.length ≤ pad.length) && R (x, w))

/-- Padding an input `x` to `encodeBitsWithEnd x ++ 1^(2^p(|x|))` and running a
polynomial-time decider on the result takes time `2 ^ q(n)` for some polynomial `q`. -/
def H3 : Prop :=
  ∀ (p : Polynomial ℕ) (D : List Bool → Bool), IsPolyTimeDecision D →
    (fun x : List Bool => D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true)) ∈
      {L : List Bool → Bool | ∃ (q : Polynomial ℕ)
        (c : Turing.TM2ComputableInTime id encodeBool L), ∀ n : ℕ, c.time n ≤ 2 ^ q.eval n}

/-- Under `PClass = NPClass`, every `NEXP` language is decided by padding its input with
`1^(2^p(|x|))` and running a polynomial-time decider. -/
theorem padded_decider (h2 : H2) (eq : PClass = NPClass) (L : List Bool → Bool)
    (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (hR : IsPolyTimeVerifier R)
    (hL : ∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧ R (x, w) = true) :
    ∃ D : List Bool → Bool, IsPolyTimeDecision D ∧
      L = fun x => D (encodeBitsWithEnd x ++ List.replicate (2 ^ p.eval x.length) true) := by
  classical
  obtain ⟨F, hF, hFeq⟩ := h2 R hR
  let L' : List Bool → Bool := fun y =>
    decide (∃ w : List Bool, w.length ≤ y.length ∧ F (y, w) = true)
  have hNP : L' ∈ NPClass := by
    refine ⟨Polynomial.X, F, hF, fun y => ?_⟩
    simp only [L', decide_eq_true_eq, Polynomial.eval_X]
  have hP : L' ∈ PClass := by
    rw [eq]
    exact hNP
  refine ⟨L', hP, ?_⟩
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [hL x]
  simp only [L', decide_eq_true_eq, hFeq, Bool.and_eq_true, List.length_append,
    List.length_replicate]
  constructor
  · rintro ⟨w, hw, hR⟩
    exact ⟨w, le_trans hw (Nat.le_add_left _ _), hw, hR⟩
  · rintro ⟨w, -, hw, hR⟩
    exact ⟨w, hw, hR⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_p_vs_np.main := by
  rintro ⟨L, p, R, hR, hL, hnot⟩ h2 h3 eq
  obtain ⟨D, hD, rfl⟩ := padded_decider h2 eq L p R hR hL
  exact hnot (h3 p D hD)

end OMA.R_opg_p_vs_np_R3
