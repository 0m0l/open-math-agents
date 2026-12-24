import OMAStatements.S_mo_371070

/-!
# Genus one: a family over the j-line away from 0 and 1728

Source: https://mathoverflow.net/questions/371070
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: genus one only, on the open part of the coarse space (the j-line) where j is neither 0 nor 1728, over an algebraically closed field. The explicit Weierstrass family y^2 + (j-1728)xy = x^3 - 36(j-1728)^3 x - (j-1728)^5 is smooth there, and every elliptic curve with j-invariant j is isomorphic (by a Weierstrass change of variables) to the fibre over j. So on this locus the fibre over [C] is C itself, not C/Aut(C). Nothing is claimed at j = 0, 1728 or for genus at least two.
-/

open OMA.S_mo_371070

theorem OMA.solution : type_of% @OMA.S_mo_371070.main := by
  intro k _ _ j h0 h1
  have e : fam j = WeierstrassCurve.ofJNe0Or1728 j := rfl
  have : Fact (IsUnit j) := ⟨isUnit_iff_ne_zero.mpr h0⟩
  have : Fact (IsUnit (j - 1728)) := ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h1)⟩
  have : (WeierstrassCurve.ofJNe0Or1728 j).IsElliptic := inferInstance
  refine ⟨?_, ?_⟩
  · rw [e, WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (sub_ne_zero.mpr h1))
  · intro E _ hE
    rw [e]
    exact WeierstrassCurve.exists_variableChange_of_j_eq _ _
      ((WeierstrassCurve.ofJNe0Or1728_j j).trans hE.symm)
