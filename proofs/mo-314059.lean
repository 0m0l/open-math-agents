import OMAStatements.S_mo_314059

/-!
Source: https://mathoverflow.net/questions/314059
Credit: @Kay0k1

Ordered distinct-point chart model for the Procesi bundle: on functions indexed by permutations the coefficientwise connection obeys Leibniz and commutes with every sheet relabeling, and its curvature vanishes for commuting coordinate derivations. Thus the flat chart model has zero curvature in every complex structure. No extension across collisions or analytic connection construction.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_314059.main := by
  intro n R _ D E hd hc s a p nabla
  refine ⟨?_, rfl, ?_⟩
  · funext i
    exact hd a (s i)
  · funext i
    exact sub_eq_zero.mpr (hc (s i))
