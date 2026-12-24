import Mathlib

/-!
# Does a Steiner system S(3,5,41) exist?

Source: https://doi.org/10.1007/s10623-026-01888-w (Kiermaier, Krčadinac and Wassermann, Steiner
3-designs as extensions, Des. Codes Cryptogr. 94 (2026), article 157; sections as numbered in its
arXiv version arXiv:2509.23483v1: the definition of a Steiner system in Section 1, and Section 2,
which lists S(3,5,41) among the three parameter sets of its Table 1 whose existence remains open)

The precise wording below follows the problem page
https://lefttosolve.com/p/steiner-system-3-5-41, which agrees with the definition in Section 1
of the paper: a Steiner system with parameters S(t,k,v) comprises a set X of v points and a
family ℬ of k-element subsets of X, called blocks, such that every t-subset of points is
contained in exactly one block.

Let X = {1, …, 41}. Does there exist a family ℬ of five-element subsets of X such that every
three-element subset of X lies in exactly one member of ℬ? Such a family would have 1066 blocks,
with 130 blocks through each point and 13 through each pair of distinct points.

Conventions:
- The yes/no question is stated as its positive proposition: `main` asserts that such a family
  exists. Neither the paper nor the problem page predicts an answer; a disproof of `main` shows
  that no Steiner system S(3,5,41) exists.
- X = {1, …, 41} is `Finset.Icc 1 41` in `ℕ`, the point set of the problem page. The paper
  allows any set X of 41 points; relabelling the points (for instance by `Fin 41`) gives an
  equivalent statement.
- The family ℬ is a `Finset (Finset ℕ)`. Every family of subsets of the finite set X is finite,
  and a repeated block would put each of its three-element subsets in two members, so allowing
  repetition would change nothing. Five-element subsets of X are the `B` with
  `B ⊆ Finset.Icc 1 41` and `B.card = 5`.
- Three-element subsets of X are the `T : Finset ℕ` with `T ⊆ Finset.Icc 1 41` and
  `T.card = 3`; lies in is `T ⊆ B`, and exactly one member of ℬ is the unique existence
  `∃! B : Finset ℕ, B ∈ ℬ ∧ T ⊆ B`.
- The counts 1066, 130 and 13 quoted on the problem page (the paper's Table 1 gives the 1066)
  follow from the definition by double counting; they are neither hypotheses nor conclusions of
  `main`.

Not stated here: the background in the paper (derived designs S(2,4,40), the partial computer
search over extension groups) and on the problem page (the related tight 5-cycle system of
Keszler and Tuza).

Credit: @cenyejinxi
-/

namespace OMA.S_steiner_system_3_5_41

/-- There is a family `ℬ` of five-element subsets of `X = {1, …, 41}` such that every
three-element subset of `X` lies in exactly one member of `ℬ`: a Steiner system S(3,5,41)
exists. -/
theorem main :
    ∃ ℬ : Finset (Finset ℕ),
      (∀ B ∈ ℬ, B ⊆ Finset.Icc 1 41 ∧ B.card = 5) ∧
      ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 41 → T.card = 3 →
        ∃! B : Finset ℕ, B ∈ ℬ ∧ T ⊆ B := by
  sorry

end OMA.S_steiner_system_3_5_41
