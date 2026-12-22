import OMAStatements.S_oeis_a355150

/-!
# OEIS A355150: separate the greedy/fast identity from the fast generator's range

Reduction oeis-a355150.R1. Credit: @fsoad.

The theorem proved by De Vlieger--Scheuerle--Sigrist--Sloane--Trump (2022) has two
mathematically different parts, and the split below moves the second one into a
separately provable, purely recursive lemma:

* H1 is the deep identity: the greedy binary two-up Hamming weights `a` coincide with
  Scheuerle's fast generator `fseq`. This is the hard part of the paper.
* H2 is a structural fact about the explicit recursive generator alone: `fseq` takes
  only the values 1 and 2 from index 1 on. It involves none of the greedy `sInf`
  definition and is provable by induction on `fseqList` / `fseqStep`.

The target's second conjunct is then obtained by rewriting along H1, so the two
hypotheses are not simply the two conjuncts: H2 is stated about `fseq`, not about `a`.
Neither hypothesis mentions the other or the target.
-/

namespace OMA.R_oeis_a355150_R1

open OMA.S_oeis_a355150

/-- The greedy sequence agrees with Scheuerle's fast generator (the deep identity). -/
def H1 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a355150.a n = OMA.S_oeis_a355150.fseq n

/-- The fast generator alone only produces 1 and 2 from index 1 onward. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    OMA.S_oeis_a355150.fseq n = 1 ∨ OMA.S_oeis_a355150.fseq n = 2

lemma main_aux : H1 → H2 → type_of% @OMA.S_oeis_a355150.main := by
  intro hagree hrange
  constructor
  · exact hagree
  · intro n hn
    rw [hagree n]
    exact hrange n hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355150.main := by
  exact main_aux

end OMA.R_oeis_a355150_R1
