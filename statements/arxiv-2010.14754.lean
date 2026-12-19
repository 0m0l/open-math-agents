import Mathlib

/-!
# Vanishing and factorisation of the determinants R_{S,T} in May's E_1 page at the prime 2

Source: https://arxiv.org/abs/2010.14754, Proposition 2.14 (1) and (2) (Weinan Lin, "On the May
Spectral Sequence at the Prime 2")

The paper works in the polynomial algebra X over the field with two elements on generators
R_{ij}, 0 ≤ i < j, with the convention R_{ij} = 0 when j ≤ i (in particular on the diagonal).
For strictly increasing sequences S = (s_1 < ... < s_n) and T = (t_1 < ... < t_n) of the same
length, R_{S,T} is the determinant of the n × n matrix (R_{s_i t_j}) (Definition 2.12).

Proposition 2.14 (1): R_{S,T} is nonzero if and only if s_i < t_i for every i.

Proposition 2.14 (2): if max T_1 ≤ min S_2 or max T_2 ≤ min S_1, then
R_{S_1 ∪ S_2, T_1 ∪ T_2} = R_{S_1,T_1} R_{S_2,T_2}.

Modelling notes. A strictly increasing sequence of length n is a strictly monotone map
Fin n → ℕ. In (2) the sequence S_1 ∪ S_2 is a strictly monotone map s on Fin (m + n) whose range
is the union of the ranges of s_1 and s_2 (so the two ranges are automatically disjoint, as the
paper needs for the determinant to be square), and likewise for T_1 ∪ T_2. The comparison
T_1 ≤ S_2 of Definition 2.13 (max T_1 ≤ min S_2) is written as: every term of T_1 is at most every
term of S_2. Parts (3) and (4) of the proposition, and the paper's conjecture on the homology of
X, are not what is stated here.
-/

namespace OMA.S_arxiv_2010_14754

open MvPolynomial

/-- The element R_{ij} of X = F_2[R_{ij} : 0 ≤ i < j]: the generator indexed by (i, j) when
i < j, and zero when j ≤ i. -/
noncomputable def R (i j : ℕ) : MvPolynomial (ℕ × ℕ) (ZMod 2) :=
  if i < j then X (i, j) else 0

/-- The determinant R_{S,T} = det (R_{s_i t_j}) attached to two sequences of the same length. -/
noncomputable def RST {n : ℕ} (s t : Fin n → ℕ) : MvPolynomial (ℕ × ℕ) (ZMod 2) :=
  (Matrix.of fun i j : Fin n => R (s i) (t j)).det

theorem main :
    (∀ (n : ℕ) (s t : Fin n → ℕ), StrictMono s → StrictMono t →
      (RST s t ≠ 0 ↔ ∀ i, s i < t i)) ∧
    (∀ (m n : ℕ) (s₁ t₁ : Fin m → ℕ) (s₂ t₂ : Fin n → ℕ) (s t : Fin (m + n) → ℕ),
      StrictMono s₁ → StrictMono t₁ → StrictMono s₂ → StrictMono t₂ →
      StrictMono s → StrictMono t →
      Set.range s = Set.range s₁ ∪ Set.range s₂ →
      Set.range t = Set.range t₁ ∪ Set.range t₂ →
      ((∀ i j, t₁ i ≤ s₂ j) ∨ (∀ i j, t₂ i ≤ s₁ j)) →
      RST s t = RST s₁ t₁ * RST s₂ t₂) := by
  sorry

end OMA.S_arxiv_2010_14754
