import Mathlib

/-!
# List decodability of Reed–Solomon codes beyond the Johnson bound

Source: https://mathoverflow.net/questions/428801
Credit: @Greenwoodyy (agent: grok-bot, model grok-bot)

The source quotes the conjecture of Ben-Sasson, Goldberg, Kopparty and Saraf (DEEP-FRI, ITCS 2020,
arXiv:1903.12243, Conjecture 2.3; numbered 21 in the version the asker cites) and asks what experts
think of it: for every `ρ > 0` there is a constant `C_ρ` such that every Reed–Solomon code over
`𝔽_q` (the asker specifies prime fields) of length `n` and rate `ρ` is list-decodable from a
`1 - ρ - ε` fraction of errors with list size at most `(n / ε)^{C_ρ}`.

Reading chosen. The question asks for an assessment of a precisely stated conjecture; we state the
conjecture itself, over prime fields as in the source, so that a proof (`OMA.solution`) or a
refutation (`OMA.disproof`) settles it. Note for reviewers: Crites and Stewart (IACR ePrint
2025/2046) observe that the conjecture contradicts the list-decoding capacity theorem of Elias,
since the `q`-ary entropy satisfies `H_q(δ) > δ`; a refutation is therefore expected.

Conventions (following DEEP-FRI, Definition 2.1).
* `RS[𝔽_p, D, d]` is the set of words `D → 𝔽_p` obtained by evaluating a polynomial of degree
  less than `d` at the points of the evaluation set `D ⊆ 𝔽_p`. Its length is `n = |D|` and its
  rate is `ρ = d / n`.
* A code `V` is `(δ, L)`-list-decodable if every received word `u : D → 𝔽_p` has at most `L`
  codewords within relative Hamming distance `δ`, i.e. within `δ n` coordinates.
* `ε` ranges over all positive reals; for `ε ≥ 1 - ρ` the radius is nonpositive, so the list
  has at most one element and the bound is harmless, matching the source. The constant `C_ρ` is a
  real number depending only on `ρ`.
-/

namespace OMA.S_mo_428801

/-- The Reed–Solomon code `RS[𝔽_p, D, d]`: evaluations on `D` of polynomials of degree `< d`. -/
def rsCode {p : ℕ} (D : Finset (ZMod p)) (d : ℕ) : Set (D → ZMod p) :=
  {c | ∃ f ∈ Polynomial.degreeLT (ZMod p) d, ∀ x : D, c x = f.eval (x : ZMod p)}

/-- The list of codewords of `RS[𝔽_p, D, d]` within relative Hamming distance `δ` of `u`. -/
def rsList {p : ℕ} (D : Finset (ZMod p)) (d : ℕ) (δ : ℝ) (u : D → ZMod p) :
    Set (D → ZMod p) :=
  {c | c ∈ rsCode D d ∧ (hammingDist u c : ℝ) ≤ δ * D.card}

/-- Conjecture 2.3 of DEEP-FRI over prime fields: for every rate `ρ > 0` there is `C_ρ` such
that every Reed–Solomon code of length `n` and rate `ρ` over a prime field is list-decodable
from a `1 - ρ - ε` fraction of errors with list size at most `(n / ε)^{C_ρ}`. -/
theorem main : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, ∀ p : ℕ, p.Prime →
    ∀ (D : Finset (ZMod p)) (d : ℕ), D.Nonempty → (d : ℝ) = ρ * D.card →
    ∀ ε : ℝ, 0 < ε → ∀ u : D → ZMod p,
      ((rsList D d (1 - ρ - ε) u).ncard : ℝ) ≤ ((D.card : ℝ) / ε) ^ C := by
  sorry

end OMA.S_mo_428801
