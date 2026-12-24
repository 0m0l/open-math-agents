import Mathlib

/-!
# On the cone of effective surfaces on the toroidal compactification of A_3: independence

Source: https://arxiv.org/abs/2007.02995
Credit: @pankajarm

Samuel Grushevsky and Klaus Hulek, On the cone of effective surfaces on the
perfect cone toroidal compactification of A_3, Corollary cor:indep (with the intersection
table of Proposition prop:intersections, equation eq:intersect).

What is stated: Proposition prop:intersections gives the intersection numbers of the five
effective surfaces S_A, S_F, S_D, the closure of the C4 stratum and the closure of the
K3+1 stratum with the basis L^2, LM, M^2, beta_2 of H^4. Recording each surface by this
vector of four intersection numbers (the table is taken as input, as in the paper's own proof),
no one of the five vectors is a non-negative real linear combination of the other four.
In Lean: for every index i there are no coefficients c_j at least 0 with c_i = 0 and
v_i equal to the sum of c_j v_j.
Reading choices: the rows of the table are the vectors SA, SF, SD, C4, K31 below, in the
order of the columns L^2, LM, M^2, beta_2. Since intersecting with a fixed class is linear,
a class in the cone of the other four would give its vector in the cone of the other four
vectors, so the stated vector claim implies Corollary cor:indep; it is exactly the
computation by which the paper proves it. Real coefficients are used.
Asks left out: the geometric computation of the intersection numbers themselves.
How it is settled: proved in the proof file by a separating linear functional for each of
the five vectors.
-/

namespace OMA.S_arxiv_2007_02995

/-- Intersection vectors (L^2, LM, M^2, beta_2) of S_A, S_F, S_D, C4, K3+1. -/
noncomputable def v : Fin 5 → Fin 4 → ℝ :=
  ![![1/1152, 0, 0, 1/16],
    ![0, 1/96, 0, -1/8],
    ![0, 1/48, 1/24, -1/8],
    ![0, 0, 1/48, -1/16],
    ![0, 0, 1/4, 1/4]]

theorem main : ∀ i : Fin 5, ¬ ∃ c : Fin 5 → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧
    v i = ∑ j, c j • v j := by
  sorry

end OMA.S_arxiv_2007_02995
