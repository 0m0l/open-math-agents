import Mathlib

/-!
# Sorting preserves pointwise order, and the trimmed mean operation is monotone

Source: https://arxiv.org/abs/1810.03178, Lemma 4.1 and Claim 4.2 (Miroslav Olšák,
Maltsev conditions for general congruence meet-semidistributive algebras)

Lemma 4.1: let x_1, ..., x_n and y_1, ..., y_n be rationals with x_i ≤ y_i for all i, and let
sx and sy be the two sequences sorted in increasing order. Then sx_i ≤ sy_i for all i, and
the set of i with sx_i < sy_i is at least as large as the set of i with x_i < y_i.

Claim 4.2: for n ≥ 5 let t_n^A be the symmetric n-ary operation on the rationals that sorts its
input and returns the mean of all entries except the smallest and the largest. If x_i ≤ y_i for
all i then t_n^A(x) ≤ t_n^A(y), and the inequality is strict if x_i < y_i for at least three i.

Modelling notes: sequences are functions `Fin n → ℚ`; the sorted sequence is `x ∘ Tuple.sort x`,
which is the unique nondecreasing rearrangement of `x`. The lemma is stated for every `n`; the
claim is stated under the standing assumption `5 ≤ n` of the paper. These are auxiliary results
of Section 4 of the paper (used for its counterexample for (2+m)-terms); the main theorems and
open questions of the paper are not what is stated here.
-/

namespace OMA.S_arxiv_1810_03178

/-- The sequence `x` rearranged in nondecreasing order. -/
def sorted {n : ℕ} (x : Fin n → ℚ) : Fin n → ℚ := x ∘ Tuple.sort x

/-- The operation t_n^A of the paper: sort the input and take the mean of the entries in
positions 2, ..., n - 1 (that is, all but the first and the last position). -/
def tA {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val + 1 < n), sorted x i) /
    ((n : ℚ) - 2)

theorem main : ∀ (n : ℕ) (x y : Fin n → ℚ), (∀ i, x i ≤ y i) →
    (∀ i, sorted x i ≤ sorted y i) ∧
    (Finset.univ.filter (fun i => x i < y i)).card ≤
      (Finset.univ.filter (fun i => sorted x i < sorted y i)).card ∧
    (5 ≤ n → tA x ≤ tA y ∧
      (3 ≤ (Finset.univ.filter (fun i => x i < y i)).card → tA x < tA y)) := by
  sorry

end OMA.S_arxiv_1810_03178
