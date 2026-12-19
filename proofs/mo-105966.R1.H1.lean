import OMAReductions.R_mo_105966_R1

open OMA.R_mo_105966_R1
open OMA.S_mo_105966 (AlgDegLE IsRationalDiagonal red)

private theorem mapPolynomialCoe {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = (P.map φ : PowerSeries S) := by
  ext n
  simp [PowerSeries.coeff_map]

theorem OMA.solution : OMA.R_mo_105966_R1.H1 := by
  intro f P Q hQ hf
  have hU : IsUnit (Q : PowerSeries ℤ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [Polynomial.constantCoeff_coe, hQ]
    exact isUnit_one
  obtain ⟨v, hv⟩ := hU.exists_right_inv
  let g : PowerSeries ℤ := v * (P : PowerSeries ℤ)
  have hg : (Q : PowerSeries ℤ) * g = (P : PowerSeries ℤ) := by
    change (Q : PowerSeries ℤ) * (v * (P : PowerSeries ℤ)) = (P : PowerSeries ℤ)
    rw [← mul_assoc, hv, one_mul]
  have liftEquation {K : Type} [CommRing K] (φ : ℤ →+* K) :
      (Q.map φ : PowerSeries K) * PowerSeries.map φ g = (P.map φ : PowerSeries K) := by
    simpa only [map_mul, mapPolynomialCoe] using congrArg (PowerSeries.map φ) hg
  have mappedNonzero {K : Type} [CommRing K] [Nontrivial K] (φ : ℤ →+* K) :
      Q.map φ ≠ 0 := by
    intro hz
    have hc := congrArg (fun A : Polynomial K => A.coeff 0) hz
    simp [Polynomial.coeff_map, hQ] at hc
  have hqRat := mappedNonzero (Int.castRingHom ℚ)
  have hqSeries : (Q.map (Int.castRingHom ℚ) : PowerSeries ℚ) ≠ 0 := by
    intro hz
    have hc := congrArg (PowerSeries.coeff 0) hz
    simp [Polynomial.coeff_map, hQ] at hc
  have hRat : f = PowerSeries.map (Int.castRingHom ℚ) g :=
    mul_left_cancel₀ hqSeries (hf.trans (liftEquation (Int.castRingHom ℚ)).symm)
  refine ⟨linearRelation f _ _ hqRat hf, ?_, ?_⟩
  · intro n
    rw [hRat, PowerSeries.coeff_map]
    simp
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    have hred : red p f = PowerSeries.map (Int.castRingHom (ZMod p)) g := by
      ext n
      rw [red, PowerSeries.coeff_mk, hRat, PowerSeries.coeff_map, PowerSeries.coeff_map]
      simp
    rw [hred]
    exact linearRelation _ _ _ (mappedNonzero (Int.castRingHom (ZMod p)))
      (liftEquation (Int.castRingHom (ZMod p)))

