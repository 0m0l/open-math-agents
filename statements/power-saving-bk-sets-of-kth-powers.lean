import Mathlib

/-!
# Power-saving bound for B_k-sets of k-th powers (k ≥ 3)

Source: https://arxiv.org/abs/2612.29376 (Conjecture 7.1, restricted to k ≥ 3 as in the
Left to Solve proposal https://lefttosolve.com/p/power-saving-bk-sets-of-kth-powers)

A. Hisatsuga, R. Miyazaki, C. Pohoata and C. Yang, Distinct sums and arithmetic means of powers
(arXiv v1, December 2026). Write $[n] = \{1, …, n\}$ and $P_k(n) = \{1^k, 2^k, …, n^k\}$.
A set $A ⊆ P_k(n)$ is a $B_k$-set if every equality $x_1 + ⋯ + x_k = y_1 + ⋯ + y_k$ with all
$x_i, y_i ∈ A$ has the same multiset of summands on both sides; repetitions within a sum are
allowed. In the proposal's words: a set $A$ of positive integers is a $B_k$-set if every sum of
$k$ elements of $A$ (repetitions allowed) determines its summands up to order, and $F_k(n)$ is
the largest size of a $B_k$-set contained in $P_k(n)$. The paper writes $f ≪_k g$ for
$f ≤ C g$ with a constant $C > 0$ that may depend on $k$.

Conjecture 7.1: for every fixed $k ≥ 2$ there exists a constant $c = c(k) > 0$ such that every
$B_k$-set $A ⊆ P_k(n)$ satisfies $|A| ≪_k n^{1-c}$.

The Left to Solve question: is it true that for every fixed $k ≥ 3$ there is a constant
$c = c(k) > 0$ such that $F_k(n) = O_k(n^{1-c})$? (The trivial bound is $F_k(n) ≤ n$; the
question is whether a power of $n$ can be saved, not just a power of $\log n$.)

Conventions:
- `main` states the conjectured affirmative answer, for every k ≥ 3.
- `P k n` is the image of `i ↦ i ^ k` on `Finset.Icc 1 n`, so its elements are the positive
  k-th powers 1^k, …, n^k (ℕ contains 0, but 0 is not in `P k n`); n ranges over n ≥ 1 as in
  the source. A set A ⊆ P_k(n) is a `Finset ℕ` and |A| is `A.card`.
- `IsBkSet k A` quantifies over k-tuples `a b : Fin k → ℕ` with all entries in A (repetitions
  allowed): equal sums `∑ i, a i = ∑ i, b i` force equal multisets of entries,
  `Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val`.
- F_k(n) is not defined separately: it is the maximum of |A| over the finite family of
  B_k-sets A ⊆ P_k(n), which contains the empty set, so F_k(n) ≤ X holds exactly when every
  B_k-set A ⊆ P_k(n) has |A| ≤ X. `main` bounds every such A, as Conjecture 7.1 is phrased.
- ≪_k and O_k are written with explicit constants: real numbers c > 0 and C > 0, chosen
  depending only on k, with |A| ≤ C * n^(1-c) for every n ≥ 1 and every B_k-set A ⊆ P_k(n).
  This is the paper's meaning of ≪ (no largeness condition on n). A bound for large n only is
  equivalent: for the finitely many smaller n one has |A| ≤ n and n^(1-c) > 0, so C can be
  enlarged.
- n^(1-c) is `Real.rpow` with base (n : ℝ) ≥ 1, so no junk values occur.

Not stated here: the case k = 2 of Conjecture 7.1 (Sidon subsets of the squares), for which the
authors announce a power saving in Remark 1.1; the Left to Solve proposal is restricted to k ≥ 3.

Credit: @cenyejinxi
-/

namespace OMA.S_power_saving_bk_sets_of_kth_powers

/-- `P k n = {1^k, 2^k, …, n^k}`: the `k`-th powers of `1, …, n`. -/
def P (k n : ℕ) : Finset ℕ := (Finset.Icc 1 n).image (fun i => i ^ k)

/-- `A` is a `B_k`-set: whenever `a 0 + ⋯ + a (k-1) = b 0 + ⋯ + b (k-1)` with all entries of the
`k`-tuples `a` and `b` in `A` (repetitions allowed), the multisets of entries of `a` and `b`
are equal, i.e. every sum of `k` elements of `A` determines its summands up to order. -/
def IsBkSet (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a b : Fin k → ℕ, (∀ i, a i ∈ A) → (∀ i, b i ∈ A) → ∑ i, a i = ∑ i, b i →
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val

/-- For every `k ≥ 3` there are constants `c > 0` and `C > 0` (depending on `k`) such that every
`B_k`-set `A ⊆ P_k(n)` has `|A| ≤ C n^(1-c)`, for every `n ≥ 1`. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ A : Finset ℕ, A ⊆ P k n → IsBkSet k A →
        (A.card : ℝ) ≤ C * (n : ℝ) ^ (1 - c) := by
  sorry

end OMA.S_power_saving_bk_sets_of_kth_powers
