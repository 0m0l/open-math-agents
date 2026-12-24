import OMAStatements.S_arxiv_2608_17771
import Mathlib

/-!
# Reduction for the affine largest-intersection conjecture

In degree one the lexicographic formula is the size of an affine space
of codimension r, with the inconsistent full-rank endpoint counted as
zero. The remaining upper bound requires degree and codimension at
least two, with the number of equations exceeding the codimension.
-/

namespace OMA.R_arxiv_2608_17771_R1

open OMA.S_arxiv_2608_17771

private def linearMaximum (m r q : ℕ) : ℕ :=
  if r ≤ m then q ^ (m - r) else 0

/-- The lexicographic formula specialized to degree one. -/
def H1 : Prop :=
  ∀ m k r q : ℕ, k < m → m - k ≤ r → r ≤ m + 1 →
    predictedMaximum 1 m k r q = linearMaximum m r q

/-- The sharp point count for affine-linear equations. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (m k r : ℕ), k < m → m - k ≤ r → r ≤ m + 1 →
    (∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible 1 k f → rationalPointCount f ≤ linearMaximum m r (Fintype.card K)) ∧
    (∃ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible 1 k f ∧ rationalPointCount f = linearMaximum m r (Fintype.card K))

/-- The published attainment theorem and the complete intersection and unrestricted upper bounds. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k < m → m - k ≤ r → r ≤ Nat.choose (m + d) d → d + 1 ≤ Fintype.card K →
    (∃ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f ∧ rationalPointCount f = predictedMaximum d m k r (Fintype.card K)) ∧
    ((r = m - k ∨ k + 1 = m) →
      ∀ f : Fin r → MvPolynomial (Fin m) K,
        IsAdmissible d k f → rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K))

/-- The remaining upper bound in degree and codimension at least two. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (d m k r : ℕ),
    2 ≤ d → k + 1 < m → m - k < r → r ≤ Nat.choose (m + d) d → d + 1 ≤ Fintype.card K →
    ∀ f : Fin r → MvPolynomial (Fin m) K,
      IsAdmissible d k f → rationalPointCount f ≤ predictedMaximum d m k r (Fintype.card K)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2608_17771.main := by
  intro formula linear known remaining K field fintype d m k r hd _ hkm hkr hr hq
  by_cases h : d = 1
  · subst d
    have hr' : r ≤ m + 1 := by simpa using hr
    rw [formula m k r (Fintype.card K) hkm hkr hr']
    exact linear K m k r hkm hkr hr'
  have hd' : 2 ≤ d := by omega
  obtain ⟨attain, upper⟩ := known K d m k r hd' hkm hkr hr hq
  refine ⟨?_, attain⟩
  by_cases hbase : r = m - k ∨ k + 1 = m
  · exact upper hbase
  · exact remaining K d m k r hd' (by omega) (by omega) hr hq

end OMA.R_arxiv_2608_17771_R1
