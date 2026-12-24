import OMAReductions.R_oeis_a177356_R1_H2_R2

/-!
# Finite higher-base rumor sequences, extended to n <= 384

Reduction of the leaf `OMA.R_oeis_a177356_R1_H2_R2.H1` at the cutoff 384.

* `H1` is the finite range `257 <= n <= 384` for `3 <= b <= 256`.
* `H2` is the remaining tail `384 < n` for `3 <= b <= 256`.

The two ranges are exhaustive. The finite certificate is proved separately in
`proofs/oeis-a177356.R1.H2.R2.H1.R4.H1.lean`.
-/

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R4

open OMA.S_oeis_a177356

/-- The newly certified window for the finite higher-base leaf. -/
def H1 : Prop :=
  ∀ (b n s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ n → n ≤ 384 → 0 < s → s ≤ n →
    ∃ m : ℕ, rumorSeq b n s m = 0

/-- The remaining larger offsets when the base is within the finite base range. -/
def H2 : Prop :=
  ∀ (b n s : ℕ), 3 ≤ b → b ≤ 256 → 384 < n → 0 < s → s ≤ n →
    ∃ m : ℕ, rumorSeq b n s m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2.H1 := by
  intro h1 h2 b n s hb hb256 hn hs hsn
  by_cases hle : n ≤ 384
  · exact h1 b n s hb hb256 hn hle hs hsn
  · exact h2 b n s hb hb256 (by omega) hs hsn

end OMA.R_oeis_a177356_R1_H2_R2_H1_R4
