-- Credit: @MBimrose
import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1

/-!
# Reduction of the `r = 3` middle band of the Erdős Matching Conjecture at `n = 4k`

-- Builds on reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R2.lean (lefttosolve main) and on
-- reductions/Erdos1020.erdos_1020.R1.H2.R1.H2.R2.H2.R1.lean (lefttosolve main): that trace reduction keeps
-- the weighted shifted-trace endpoints, this one keeps the two range endpoints of the same middle band.
-- The statements differ: R2.H2.R1 works with weighted trace families on rk-1 vertices, this file with `f` itself.

Step `Erdos1020.erdos_1020.R1.H2.R1.H2.R1.H1` asks for the band `3k < n < 5k - 2`:

`f n 3 k ≤ max (C(3k-1,3)) (C(n,3) - C(n-k+1,3))`.

The band splits at the classical threshold `n = 4k` (the second term of the maximum dominates for
`n ≥ 4k`, so above the threshold the bound is the STAR bound):

* `H1` (published): Frankl–Rödl–Ruciński 2012 give the star bound for `r = 3` and `n ≥ 4k`
  (erdosproblems.com/1020: "Frankl, Rödl, and Ruciński [FRR12] when r=3 and n≥4k").
  For `n ≥ 5k - 2` this is already implied by the merged step
  `Erdos1020.erdos_1020.R1.H2.R1.H1`, so restricted to the band it is the range
  `4k ≤ n < 5k - 2`, a proper sub-range of the step.
* `H2` (open): `3k < n < 4k`, with the clique term `C(3k-1,3)` dominant on the lower part of that
  short band. This is the piece Łuczak–Mieczkowska (JCTA 127 (2014) 178–194) settle for `r = 3`.

Neither hypothesis restates the step: `H2` is a strictly narrower range (`n < 4k` instead of
`n < 5k - 2`), and `H1` is the star form on `n ≥ 4k`, a proper sub-range of the band once the
merged step above `5k - 2` is used.

Credit: the two published inputs are [FRR12] Frankl–Rödl–Ruciński 2012 and [LuMi14]
Łuczak–Mieczkowska 2014.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- Frankl–Rödl–Ruciński 2012, `r = 3`, `n ≥ 4k`, in the (weaker) star form. -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 4 * k ≤ n →
    Erdos1020.f n 3 k ≤ n.choose 3 - (n - k + 1).choose 3

/-- The bottom band `3k < n < 4k` of the `r = 3` middle range. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 3 * k < n → n < 4 * k →
    Erdos1020.f n 3 k ≤ max ((3 * k - 1).choose 3) (n.choose 3 - (n - k + 1).choose 3)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1.H1 := by
  intro hF hB n k hk hlo hhi
  rcases Nat.lt_or_ge n (4 * k) with h | h
  · exact hB n k hk hlo h
  · exact (hF n k hk h).trans (le_max_right _ _)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H1_R1
