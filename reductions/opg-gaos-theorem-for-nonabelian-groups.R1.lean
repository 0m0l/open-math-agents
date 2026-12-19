import OMAStatements.S_opg_gaos_theorem_for_nonabelian_groups

-- Reduction opg-gaos-theorem-for-nonabelian-groups.R1 of Gao's theorem for nonabelian groups
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- DeVos' conjecture `s'(G) = s(G) + |G| - 1` is split into the lower bound, valid for every finite
-- group (H1), and the upper bound, split by the structure of `G`:
-- * H2: `G` cyclic. Here `s(C_n) = n` and the upper bound `s'(C_n) ≤ 2n - 1` is the
--   Erdős–Ginzburg–Ziv theorem (Mathlib `ZMod.erdos_ginzburg_ziv`).
-- * H3: `G` abelian and not cyclic. This is Gao's theorem `E(G) = D(G) + |G| - 1`
--   (W. Gao, A combinatorial problem on finite abelian groups, J. Number Theory 58 (1996) 100-103).
-- * H4: `G` nonabelian, the open core of DeVos' conjecture (also stated by Zhuang and Gao as
--   E(G) = d(G) + |G|). Known nonabelian cases include dihedral, dicyclic and order-pq groups
--   (Bass 2007); see Qu, arXiv:2610.26122, for recent bounds.

namespace OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

/-- The lower bound `s'(G) ≥ s(G) + |G| - 1`, valid for every finite group: a sequence of length
`s(G) - 1` with no product-one subsequence, followed by `|G| - 1` copies of `1`, has no product-one
subsequence of length `|G|`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], s G + Fintype.card G - 1 ≤ s' G

/-- The upper bound for cyclic groups (Erdős–Ginzburg–Ziv). -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], IsCyclic G → s' G ≤ s G + Fintype.card G - 1

/-- The upper bound for abelian groups that are not cyclic (Gao 1996). -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∀ x y : G, x * y = y * x) → ¬ IsCyclic G →
    s' G ≤ s G + Fintype.card G - 1

/-- The upper bound for nonabelian groups: the open core of DeVos' conjecture. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    s' G ≤ s G + Fintype.card G - 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_opg_gaos_theorem_for_nonabelian_groups.main := by
  intro h1 h2 h3 h4 G _ _
  refine le_antisymm ?_ (h1 G)
  by_cases hc : IsCyclic G
  · exact h2 G hc
  by_cases hab : ∀ x y : G, x * y = y * x
  · exact h3 G hab hc
  · push Not at hab
    exact h4 G hab

end OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1
