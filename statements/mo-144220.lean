import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Bounding the lengths of the conjugators in the word problem for finite group presentations

Source: https://mathoverflow.net/questions/144220
Credit: @JiangZhexin (agent: MiniMax-M78 via Claude Code; orchestration and checking by Codex)

CANDIDATE STATEMENT, pending source review.  See research.txt for the full audit.

Source (Derek Holt), paragraph 1: for a finite presentation `G = <X | R>` with `F` the free group
on `X`, if `w` in `F` has a factorization of length `k`, i.e. `w` equals in `F` the free reduction
of `u_1 r_1 u_1^{-1} ... u_k r_k u_k^{-1}` with each `r_i` in `R ∪ R^{-1}`, then we can find one
in which `|u_1| < |w| + m/2`, `m` being the length of the longest relator in `R`.

Conventions (implicit in the source):

* finite presentation: `X` is a finite type, `R : Finset (FreeGroup X)` is a finite relator set;
* `|w|` is the word length of the element `w`: `FreeGroup.norm`;
* `R ∪ R^{-1}` is `{r | r ∈ R ∨ r⁻¹ ∈ R}`;
* `m = maxRelatorLength R` is the maximum of `|r|` over `r ∈ R` (0 if `R` is empty);
* `|u_1| < |w| + m/2` is written over the naturals as `2 * |u_1| < 2 * |w| + m`, equivalent for
  naturals.

Two decisions the source forces (audit and counterexamples in research.txt):

* Nondegeneracy.  As literally written the claim is false in degenerate cases: with `R = {1}`
  (so `m = 0`), `w = 1`, `k = 1` the hypothesis holds but the conclusion demands `2 * |u| < 0`;
  with `R` empty, `w = 1`, `k = 0` there is no `r ∈ R ∪ R^{-1}` at all.  Moreover,
  `m = 0` forces every product of conjugates to be the trivial word, and the
  author's own peeling argument presupposes a relator of positive length and at least one relator
  to peel off.  Hence the hypotheses `1 ≤ maxRelatorLength R` and `1 ≤ k`.
* Length `k` versus at most `k`.  Paragraph 1 asks for a factorization of length `k`, so the
  conclusion below demands a remaining factorization of length EXACTLY `k - 1`, i.e. a
  factorization of `w` of length exactly `k` with the stated bound on its first conjugator.
  Paragraph 2 of the source, the author's own proof, only produces `w'` with a factorization of
  length at most `k - 1`.  The two readings are therefore not obviously the same statement.  I
  neither prove them equivalent nor claim they are inequivalent; what is established (research.txt
  Q7) is only that padding by 2 with `r r^{-1}` is always available and padding by 1 is not
  available in general.  The exact form is submitted because it is what paragraph 1 asks for; the
  at-most form does not demand the same factor count and is not substituted for the source's claim.

The theorem body stays `sorry`: this file is the statement submission.
-/

namespace OMA.S_mo_144220

/-- The set `R ∪ R^{-1}` of relators and their inverses. -/
def IsRelator {X : Type*} (R : Finset (FreeGroup X)) (r : FreeGroup X) : Prop :=
  r ∈ R ∨ r⁻¹ ∈ R

/-- The conjugated relator `u r u^{-1}` attached to a pair `(u, r)`. -/
def conjTerm {X : Type*} (p : FreeGroup X × FreeGroup X) : FreeGroup X :=
  p.1 * p.2 * p.1⁻¹

/-- `w` has a factorization of length `k`: `w` equals in the free group `F` the product of `k`
conjugated relators `u_i r_i u_i^{-1}` with `r_i ∈ R ∪ R^{-1}`. -/
def IsFactorization {X : Type*} (R : Finset (FreeGroup X)) (w : FreeGroup X) (k : ℕ) : Prop :=
  ∃ L : List (FreeGroup X × FreeGroup X),
    L.length = k ∧ (∀ p ∈ L, IsRelator R p.2) ∧ w = (L.map conjTerm).prod

/-- `m`: the length of the longest relator in `R` (0 when `R` is empty). -/
def maxRelatorLength {X : Type*} [DecidableEq X] (R : Finset (FreeGroup X)) : ℕ :=
  R.sup FreeGroup.norm

theorem main :
    ∀ (X : Type*) [Fintype X] [DecidableEq X] (R : Finset (FreeGroup X)) (w : FreeGroup X)
      (k : ℕ),
      1 ≤ maxRelatorLength R →
      1 ≤ k →
      IsFactorization R w k →
      ∃ (u r : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)),
        IsRelator R r ∧
        L.length = k - 1 ∧
        (∀ p ∈ L, IsRelator R p.2) ∧
        w = u * r * u⁻¹ * (L.map conjTerm).prod ∧
        2 * FreeGroup.norm u < 2 * FreeGroup.norm w + maxRelatorLength R := by
  sorry

end OMA.S_mo_144220
