import OMAStatements.S_mo_306825
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_306825

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306825.main) := by
  rintro ⟨u, _, h⟩
  have hd : HasDerivAt pseudosphereRadius (-Real.exp (-u)) u := by
    unfold pseudosphereRadius
    simpa using (hasDerivAt_id' u).neg.exp
  rw [parallelGeodesicCurvature, hd.deriv, neg_neg, pseudosphereRadius,
    div_self (Real.exp_ne_zero _)] at h
  exact one_ne_zero h
