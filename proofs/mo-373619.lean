import OMAStatements.S_mo_373619
import Mathlib

-- Problem: mo-373619
-- Upstream: https://mathoverflow.net/questions/373619
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_373619 in
theorem OMA.conic_monic {R : Type} [CommRing R] (s : Fin 8 → R) : (conic s).Monic := by
  unfold conic
  rw [add_assoc]
  apply Polynomial.monic_X_pow_add
  exact lt_of_le_of_lt Polynomial.degree_linear_le (by decide)

open OMA.S_mo_373619 in
theorem OMA.solution : type_of% @OMA.S_mo_373619.main := by
  intro K _ _ δ F _ _ A _ f s
  set ψ : Params K →+* A := MvPolynomial.eval₂Hom f s with hψ
  set Φ : MvPolynomial (Fin 2) (Params K) →+* MvPolynomial (Fin 2) A := MvPolynomial.map ψ
  have h1 : (planeSection MvPolynomial.C MvPolynomial.X F).map Φ = planeSection f s F := by
    unfold planeSection
    change (Polynomial.mapRingHom Φ).comp (MvPolynomial.eval₂Hom _ _) F = _
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [scalar, Φ, ψ]
    · intro i
      fin_cases i <;> simp [planeCoords, u, v, scalar, Φ, ψ]
  have h2 : (conic (MvPolynomial.X : Fin 8 → Params K)).map Φ = conic s := by
    simp [conic, Φ, ψ]
  have hm := OMA.conic_monic (MvPolynomial.X : Fin 8 → Params K)
  have hdeg : (chartRemainder F).natDegree < 2 := by
    have := Polynomial.degree_modByMonic_lt (planeSection MvPolynomial.C MvPolynomial.X F) hm
    have hd : (conic (MvPolynomial.X : Fin 8 → Params K)).degree ≤ 2 := by
      unfold conic
      rw [add_assoc]
      refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.degree_X_pow_le 2
      · exact Polynomial.degree_linear_le.trans (by decide)
    by_cases hr : chartRemainder F = 0
    · rw [hr]; simp
    · exact (Polynomial.natDegree_lt_iff_degree_lt hr).mpr (lt_of_lt_of_le this hd)
  have hL : conic s ∣ planeSection f s F ↔ (chartRemainder F).map Φ = 0 := by
    rw [← h1, ← h2, ← Polynomial.modByMonic_eq_zero_iff_dvd (hm.map Φ),
      ← Polynomial.map_modByMonic Φ hm]
    rfl
  have hL2 : (chartRemainder F).map Φ = 0 ↔ chartIdeal F ≤ RingHom.ker ψ := by
    rw [chartIdeal, Ideal.span_le]
    constructor
    · intro h x hx
      obtain ⟨⟨i, m⟩, rfl⟩ := hx
      have := congrArg (fun p => MvPolynomial.coeff m (Polynomial.coeff p i.val)) h
      simpa [Φ, MvPolynomial.coeff_map] using this
    · intro h
      ext n m
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, MvPolynomial.coeff_zero, Φ,
        MvPolynomial.coeff_map]
      by_cases hn : n < 2
      · exact h ⟨(⟨n, hn⟩, m), rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
  rw [hL, hL2]
  constructor
  · intro h
    refine ⟨Ideal.Quotient.lift _ ψ h, ?_, ?_⟩
    · exact RingHom.ext fun x => Ideal.Quotient.lift_mk (chartIdeal F) ψ h
    · intro g hg
      apply Ideal.Quotient.ringHom_ext
      rw [hg]; exact (RingHom.ext fun x => Ideal.Quotient.lift_mk (chartIdeal F) ψ h).symm
  · rintro ⟨g, hg, -⟩ x hx
    rw [RingHom.mem_ker, ← hg]
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
