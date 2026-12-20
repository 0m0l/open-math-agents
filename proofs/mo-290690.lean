import OMAStatements.S_mo_290690
namespace OMA.P_mo_290690
open OMA.S_mo_290690

lemma bad (t : ℂ) (ht : t ≠ 0) : (![t, 0, 1] : OMA.S_mo_290690.Coordinates) ∉ goodCycles := by
  intro hg
  apply hg
  refine ⟨![![0, t⁻¹, 0], ![0, t⁻¹, 1]], affineIndependent_of_ne ℂ ?_, ?_⟩
  · intro h
    have := congrFun h 2
    simp at this
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [support, divisor, ht]

lemma good : (![0, 0, 1] : Coordinates) ∈ goodCycles := by
  rintro ⟨p, -, hp⟩
  obtain ⟨h1, h2⟩ := hp ⟨0, rfl⟩
  simp only [support, divisor, Set.mem_setOf_eq] at h1 h2
  rw [h2] at h1
  simp at h1

end OMA.P_mo_290690

/-- The good locus is {b = c = 0, d ≠ 0}; any polynomial vanishing on (t,0,1) for t ≠ 0 vanishes at (0,0,1) by continuity, so it is not Zariski open. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290690.main) := by
  rintro ⟨eqs, h⟩
  have hmem : (![0, 0, 1] : OMA.S_mo_290690.Coordinates) ∈ OMA.S_mo_290690.goodCyclesᶜ := by
    rw [h]
    intro f hf
    have hc : Continuous (fun t : ℂ => MvPolynomial.eval (![t, 0, 1] : OMA.S_mo_290690.Coordinates) f) :=
      (MvPolynomial.continuous_eval f).comp (by fun_prop)
    have hz : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (![t, 0, 1] : OMA.S_mo_290690.Coordinates) f = 0 := by
      intro t ht
      have h' : (![t, 0, 1] : OMA.S_mo_290690.Coordinates) ∈ OMA.S_mo_290690.goodCyclesᶜ := OMA.P_mo_290690.bad t ht
      rw [h] at h'
      exact h' f hf
    have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
    have hev : (fun t : ℂ => MvPolynomial.eval (![t, 0, 1] : OMA.S_mo_290690.Coordinates) f)
        =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ => 0 :=
      eventually_nhdsWithin_of_forall fun t ht => hz t ht
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  exact hmem OMA.P_mo_290690.good
