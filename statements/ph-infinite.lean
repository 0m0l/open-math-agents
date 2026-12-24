import Mathlib.Computability.TuringMachine.Computable

/-!
# Is the polynomial hierarchy infinite?

Source: https://vaclavrozhon.github.io/TCS500/catalog.csv
Credit: @592pmp4wyd-dot

For every `k`, is there a language in `Σ_{k+1}^p` that is not in `Σ_k^p`
(the polynomial hierarchy does not collapse to any finite level)?

`Σ_k^p` is stated here by its alternating-quantifier characterization,
following the published TCS500 formal version (TCS6532): a language is in
`Σ_k^p` when some deterministic polynomial-time verifier decides membership
after `k` alternating quantifier blocks over witness strings, starting with
an existential block.  Each witness has length exactly
`(a + 1) * (|x| + 1) ^ b` for fixed constants `a` and `b`, so every witness
is polynomially bounded in the input length (the usual `≤` form gives the
same classes by padding witnesses).  The tuple `(x, y₁, …, y_k)` is fed to
the verifier under the unambiguous encoding `pack` of each part
(unary length, a `false` separator, then the bits), concatenated; this
encoding has length polynomial in `|x|` for fixed `k`, so polynomial time
in the encoded length is polynomial time in `|x|`.

In particular `Σ_0^p` is `P` (no quantifier blocks: the verifier alone
decides the language, on the encoding of `x`) and `Σ_1^p` is `NP`, so the
case `k = 0` of the statement is `P ≠ NP`.
-/

namespace OMA.S_ph_infinite

/-- Unambiguous encoding of one part of a tuple: the length in unary
(`true` repeated), a `false` separator, then the bits themselves. -/
def pack (x : List Bool) : List Bool :=
  List.replicate x.length true ++ false :: x

/-- `k` alternating quantifier blocks over witness strings of length
exactly `bound`, starting with an existential block when `existential`
is `true` and a universal block otherwise.  Each chosen witness is
appended, under the `pack` encoding, to the accumulated tuple encoding
`acc`; after all `k` blocks the verifier `V` must accept the full
encoding. -/
def Alt (V : List Bool → Bool) (bound : ℕ) : ℕ → Bool → List Bool → Prop
  | 0, _, acc => V acc = true
  | k + 1, true, acc =>
      ∃ y : List Bool, y.length = bound ∧ Alt V bound k false (acc ++ pack y)
  | k + 1, false, acc =>
      ∀ y : List Bool, y.length = bound → Alt V bound k true (acc ++ pack y)

/-- Membership in `Σ_k^p`: there is a deterministic polynomial-time
verifier `V` (a finite Turing machine in Mathlib's `TM2` model, reading
the input bits directly and outputting one bit) and constants `a`, `b`
such that `x` is in the language exactly when `k` alternating quantifier
blocks over witnesses of length `(a + 1) * (|x| + 1) ^ b`, starting with
an existential block, make `V` accept the encoding of `(x, y₁, …, y_k)`. -/
def InSigma (k : ℕ) (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (a b : ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime id Computability.encodeBool V) ∧
      ∀ x : List Bool,
        L x ↔ Alt V ((a + 1) * (x.length + 1) ^ b) k true (pack x)

/-- The polynomial hierarchy is infinite: for every `k` there is a
language in `Σ_{k+1}^p` that is not in `Σ_k^p`. -/
theorem main :
    ∀ k : ℕ, ∃ L : List Bool → Prop, InSigma (k + 1) L ∧ ¬ InSigma k L := by
  sorry

end OMA.S_ph_infinite
