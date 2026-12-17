-- Credit: @MBimrose
import OMAReductions.R_oeis_a327969_R1

/-!
# Reduction `oeis-a327969.R1.H1.R1` of step `oeis-a327969.R1.H1`

`H1` says that no reachable number congruent to `2` modulo `4` is a primorial
`k# = p_0 ⋯ p_{k-1}` (`k ≥ 1`).  Such a number is either the seed `128`
(`128 % 4 = 0`, excluded) or one last move away from a reachable `y`:

* last move `ad`: `ad y = k#` — the `H3` residual here;
* last move `expf`: `expf y = k#`, and `expf` is the primorial-base encoding, so
  digit recovery (`H1` here, proof in `proofs/a327969_digit_recovery.lean`)
  forces `y` to be the all-ones primorial-base number `Σ_{i<k} i#` — the `H2`
  residual here.

The parity side is already settled: every primorial `k#` with `k ≥ 1` is
`2` modulo `4` (`proofs/oeis-a327969.R1.H1.lemmas.lean`), so the hypothesis
`x % 4 = 2` of the target is automatic at either exit and no third last move
can produce it.  Hence the split below is exact, with no slack.

The three hypotheses are the open steps of the `H1` lane:

* `H1`: primorial-base digit recovery (proved outside the reduction, sorry-free);
* `H2`: the orbit of `128` avoids every all-ones primorial-base number `A k`;
* `H3`: no reachable number has a primorial as its arithmetic derivative.
-/

namespace OMA.R_oeis_a327969_R1_H1_R1

open OMA.S_oeis_a327969

/-- **Primorial-base digit recovery**: if the primorial-base exponential of `u`
is the primorial `k#` (`k ≥ 1`), then `u` is the all-ones primorial-base number
`1 + 2 + 6 + ⋯ + (k-1)#` (digits all `1`). -/
def H1 : Prop :=
  ∀ u k : ℕ, 0 < k → expf u = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i →
    u = ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

/-- **No reachable all-ones number**: the orbit of the seed never meets an
all-ones primorial-base number `A k` (`k ≥ 1`).  This is the digit-recovered
form of "no reachable `expf`-image is a primorial". -/
def H2 : Prop :=
  ∀ u : ℕ, Relation.ReflTransGen Move 128 u → ∀ k : ℕ, 0 < k →
    u ≠ ∑ i ∈ Finset.range k, ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j

/-- **No reachable derivative is a primorial**: no number reachable from `128`
has a primorial `k#` (`k ≥ 1`) as its arithmetic derivative. -/
def H3 : Prop :=
  ∀ y : ℕ, Relation.ReflTransGen Move 128 y → ∀ k : ℕ, 0 < k →
    ad y ≠ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a327969_R1.H1 := by
  intro recover noAllOnes noPrimeAd x hx hmod k hk hpx
  rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨y, hy, hyx⟩
  · norm_num at hmod
  · rcases hyx with rfl | rfl
    · exact noPrimeAd y hy k hk hpx
    · exact noAllOnes y hy k hk (recover y k hk hpx)

end OMA.R_oeis_a327969_R1_H1_R1
