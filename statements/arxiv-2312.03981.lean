import Mathlib

/-!
# Fundamental groups of log Calabi-Yau surfaces: residual finiteness and finite-index subgroups

Source: https://arxiv.org/abs/2312.03981
Credit: @pankajarm

Cecile Gachet, Zhining Liu and Joaquin Moraga, Fundamental groups of log Calabi-Yau surfaces,
Section 2 (preliminaries on residually finite groups), Lemma lem:resfinsubgroup.

What is stated: for every group G, (1) if G is residually finite then every subgroup of finite
index in G is residually finite, and (2) if G has a subgroup of finite index that is
residually finite, then G itself is residually finite. Both parts of the lemma, in that order.
Reading choices: residually finite is Mathlib Group.ResiduallyFinite, i.e. the intersection of
all normal subgroups of finite index is trivial, which is the paper's definition (a family of
finite-index normal subgroups with trivial intersection). A subgroup H is regarded as a group
in its own right (the coercion of H to a type).
Asks left out: none.
How it is settled: proved in the proof file; part (1) is Mathlib's instance for subgroups,
part (2) separates g from 1 either by H itself (g not in H) or by the image in G of a
finite-index subgroup of H avoiding g, whose index in G is the product of the two indices.
-/

namespace OMA.S_arxiv_2312_03981

theorem main : ∀ (G : Type*) [Group G],
    (Group.ResiduallyFinite G → ∀ H : Subgroup G, H.FiniteIndex → Group.ResiduallyFinite H) ∧
    (∀ H : Subgroup G, H.FiniteIndex → Group.ResiduallyFinite H → Group.ResiduallyFinite G) := by
  sorry

end OMA.S_arxiv_2312_03981
