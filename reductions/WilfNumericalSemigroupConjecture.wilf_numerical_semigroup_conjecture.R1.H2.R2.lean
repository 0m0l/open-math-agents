import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1

/-!
# Wilf's conjecture above `3 m`: split by multiplicity against embedding dimension

Write `m` for the multiplicity `sInf {x | 0 < x ∧ x ∈ S}`, `e` for the embedding dimension and
`c` for the conductor. The step `R1.H2` is Wilf's inequality `c ≤ e · n` for `3 m < c`.
Three published results cover every semigroup with `m ≤ 3 e` or `e ≤ 3`, whatever its conductor:

* `H1` (`m ≤ 2 e`): A. Sammartano, *Numerical semigroups with large embedding dimension satisfy
  Wilf's conjecture*, Semigroup Forum 85 (2012), arXiv:1111.1863 (Wilf holds when `2 e ≥ m`).
* `H2` (`2 e < m ≤ 3 e`): S. Eliahou, *A graph-theoretic approach to Wilf's conjecture*,
  arXiv:1909.03699 (Wilf holds when `e ≥ m / 3`).
* `H3` (`3 e < m`, `e ≤ 3`): R. Fröberg, C. Gottlieb, R. Häggkvist, *On numerical semigroups*,
  Semigroup Forum 35 (1987), Theorem 20 (Wilf holds when `e ≤ 3`). It is already formalized as the
  merged proof of `WilfNumericalSemigroupConjecture.wilf_conjecture_embedding_dim_le_three`
  (by @irwincollin).

`H1` and `H2` are separate so that the shorter argument of Sammartano can be formalized on its
own. `H4` (`3 e < m`, `4 ≤ e`) is the open core.
-/

-- Reduction WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2.R2 of step WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture.R1.H2
-- Credit: @ASamSam

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Large embedding dimension, `m ≤ 2 e` (Sammartano 2012). -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 2 * S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Embedding dimension at least a third of the multiplicity, `2 e < m ≤ 3 e` (Eliahou). -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    2 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ 3 * S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- Small embedding dimension, `3 e < m` and `e ≤ 3` (Fröberg–Gottlieb–Häggkvist 1987). -/
def H3 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.embeddingDim ≤ 3 →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- The open core: `3 e < m` and `4 ≤ e`. -/
def H4 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    3 * sInf {x : ℕ | 0 < x ∧ x ∈ S} < S.conductor →
    3 * S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    4 ≤ S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 S hS hc
  rcases le_or_gt (sInf {x : ℕ | 0 < x ∧ x ∈ S}) (2 * S.embeddingDim) with h | h
  · exact h1 S hS hc h
  · rcases le_or_gt (sInf {x : ℕ | 0 < x ∧ x ∈ S}) (3 * S.embeddingDim) with h' | h'
    · exact h2 S hS hc h h'
    · rcases le_or_gt S.embeddingDim 3 with h'' | h''
      · exact h3 S hS hc h' h''
      · exact h4 S hS hc h' h''

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R1_H2_R2
