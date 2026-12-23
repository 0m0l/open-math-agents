import Mathlib

/-!
# Mirror symmetry on levels of non-abelian Landau--Ginzburg orbifolds

Source: https://arxiv.org/abs/2204.02069 , Remark rem:cent_cyclic (Section on the orbifold
Euler characteristic, after the Corollary to Theorem theo:chi), items 1) and 2).
Credit: @pankajarm

What is stated: the remark lists groups S in which the centralizer of each non-unit element
is cyclic (the hypothesis of the Corollary to Theorem theo:chi). Item 1): S cyclic. Item 2):
S = D_k, the dihedral group of order 2k, with k odd. The Lean statement says: (1) in every
cyclic group, the centralizer of every element different from 1 is a cyclic subgroup;
(2) for every odd natural number k, in DihedralGroup k (the dihedral group of order 2k,
so that D_3 = S_3 as in the paper) the centralizer of every element different from 1 is a
cyclic subgroup.
Reading choices: the centralizer of g is Subgroup.centralizer of the singleton set {g};
groups in item 1) are taken in Type.
Asks left out: item 3) of the remark (the non-abelian groups Z_p semidirect Z_q).
How it is settled: proved in the proof file; for item 2) the centralizer of a non-trivial
rotation lies in the rotation subgroup and the centralizer of a reflection s is {1, s},
using that 2 is invertible modulo odd k.
-/

namespace OMA.S_arxiv_2204_02069

theorem main :
    (∀ (S : Type) [Group S] [IsCyclic S] (g : S), g ≠ 1 →
        IsCyclic (Subgroup.centralizer ({g} : Set S))) ∧
      ∀ (k : ℕ), Odd k → ∀ g : DihedralGroup k, g ≠ 1 →
        IsCyclic (Subgroup.centralizer ({g} : Set (DihedralGroup k))) := by
  sorry

end OMA.S_arxiv_2204_02069
