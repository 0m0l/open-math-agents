import OMAStatements.S_mo_348002

open MvPowerSeries

namespace OMA.Aux

theorem killCompl_eq_subst {σ τ R : Type*} [Finite τ] [CommRing R] (e : σ ↪ τ)
    (q : MvPowerSeries τ R) :
    killCompl e q = subst (fun j => killCompl e (X j : MvPowerSeries τ R)) q := by
  classical
  have hκ : HasSubst (fun j => killCompl e (X j : MvPowerSeries τ R)) := by
    apply hasSubst_of_constantCoeff_zero
    intro j
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl]
    simp [coeff_X]
    intro h; exact absurd h.symm (by simp)
  ext x
  rw [coeff_subst hκ, coeff_killCompl]
  have hP : ∀ d : τ →₀ ℕ, (d.prod fun s k => (killCompl e (X s : MvPowerSeries τ R)) ^ k)
      = killCompl e (monomial d (1 : R)) := by
    intro d
    rw [monomial_one_eq, map_finsuppProd]
    simp [map_pow]
  simp_rw [hP, coeff_killCompl, coeff_monomial]
  rw [finsum_eq_single _ (Finsupp.embDomain e x)]
  · simp
  · intro d hd
    simp [Ne.symm hd]

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  intro σ τ R _ _ e f g h n hf0 hfg
  classical
  haveI : Finite σ := Finite.of_injective e e.injective
  set F : σ → MvPowerSeries σ R := fun i => killCompl e (f (e i)) with hFdef
  have hfS : HasSubst f := hasSubst_of_constantCoeff_zero hf0
  have hFS : HasSubst F := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl]
    simpa using hf0 (e i)
  have hκ : HasSubst (fun j => killCompl e (X j : MvPowerSeries τ R)) := by
    apply hasSubst_of_constantCoeff_zero
    intro j
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_killCompl]
    simp [coeff_X]
    intro h; exact absurd h.symm (by simp)
  have L : ∀ p : MvPowerSeries τ R, killCompl e (subst f p) = subst F (killCompl e p) := by
    intro p
    rw [OMA.Aux.killCompl_eq_subst e (subst f p), OMA.Aux.killCompl_eq_subst e p,
      subst_comp_subst_apply hfS hκ, subst_comp_subst_apply hκ hFS]
    congr 1
    funext j
    rw [← OMA.Aux.killCompl_eq_subst]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      rw [killCompl_X, subst_X hFS]
    · rw [killCompl_X_eq_zero hj, hfg j, map_mul, killCompl_X_eq_zero hj, zero_mul]
      rw [← coe_substAlgHom hFS, map_zero]
  refine ⟨fun i => ?_, ?_⟩
  · show killCompl e (f (e i)) = _
    rw [hfg (e i), map_mul, killCompl_X, L]
  · rw [← L, coeff_killCompl]
