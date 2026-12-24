import Mathlib

/-!
# Lower bound of the refined Bessis-Moussa-Villani conjecture

Source: https://oqp.iqoqi.oeaw.ac.at/refinement-of-the-bessis-moussa-villani-conjecture
Credit: @cgaray

Let `d, n, m` be positive integers and `H, K ∈ M_d(ℂ)` Hermitian, `A = e^H`, `B = e^K`. Let
`W_{n,m}(A, B)` be the set of formal words with exactly `n` copies of `A` and `m` copies of `B`,
each distinct ordering counted once, and
  `𝒜_{n,m}(A, B) = (1 / C(n+m, n)) ∑_{W ∈ W_{n,m}(A,B)} Re Tr(W)`.
Hägele's refined BMV conjecture (lower inequality): `𝒜_{n,m}(e^H, e^K) ≥ Tr(e^{nH + mK})`. The
source asks to prove or disprove it; it is stated as the affirmative claim. Only the lower
bound is stated (the upper inequality was disproved by Cha and Lee, arXiv:2603.19927).

Conventions:
* A word of length `n + m` with `n` letters `A` is determined by the set `S ⊆ {0, …, n+m-1}`
  of positions holding `A` (`|S| = n`); distinct orderings correspond to distinct `S`, so the
  sum runs over `Finset.powersetCard n univ`, which has `C(n+m, n)` elements. The word's matrix
  is the ordered product, position `0` first.
* `e^X` is Mathlib's `NormedSpace.exp` on `Matrix (Fin d) (Fin d) ℂ` (the matrix exponential).
* `Tr(e^{nH+mK})` is real for Hermitian `H, K`; it is compared through its real part.
-/

namespace OMA.S_refined_bmv_general_lower_bound

open Matrix

/-- The matrix of the word with `A` at the positions in `S` and `B` elsewhere. -/
def word {d : ℕ} (n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin (n + m))) :
    Matrix (Fin d) (Fin d) ℂ :=
  (List.ofFn fun i : Fin (n + m) => if i ∈ S then A else B).prod

/-- `𝒜_{n,m}(A, B)`: the average of `Re Tr(W)` over the distinct words with `n` letters `A` and
`m` letters `B`. -/
noncomputable def avgTrace {d : ℕ} (n m : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / ((n + m).choose n : ℝ)) *
    ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n, (word n m A B S).trace.re

/-- The lower inequality of the refined BMV conjecture. -/
theorem main :
    ∀ (d n m : ℕ), 0 < d → 0 < n → 0 < m →
      ∀ H K : Matrix (Fin d) (Fin d) ℂ, H.IsHermitian → K.IsHermitian →
        (NormedSpace.exp ((n : ℂ) • H + (m : ℂ) • K)).trace.re ≤
          avgTrace n m (NormedSpace.exp H) (NormedSpace.exp K) := by
  sorry

end OMA.S_refined_bmv_general_lower_bound
