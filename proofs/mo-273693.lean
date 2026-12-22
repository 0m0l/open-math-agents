import OMAStatements.S_mo_273693
import Mathlib

noncomputable def phiA : PowerSeries ℚ →+* PowerSeries (PowerSeries ℚ) :=
  (PowerSeries.rescale (PowerSeries.X : PowerSeries ℚ)).comp
    (PowerSeries.map (PowerSeries.C (R := ℚ)))

noncomputable def gV : Fin 2 → PowerSeries (PowerSeries ℚ) :=
  ![PowerSeries.C (PowerSeries.X : PowerSeries ℚ), PowerSeries.X]

noncomputable def bigPhi : MvPolynomial (Fin 2) (PowerSeries ℚ) →+* PowerSeries (PowerSeries ℚ) :=
  MvPolynomial.eval₂Hom phiA gV

lemma phiA_X : phiA PowerSeries.X =
    PowerSeries.C (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X := by
  simp [phiA, PowerSeries.rescale_X]

noncomputable def chi0 : PowerSeries (PowerSeries ℚ) →+* PowerSeries ℚ :=
  PowerSeries.constantCoeff (R := PowerSeries ℚ)

noncomputable def chi1 : PowerSeries (PowerSeries ℚ) →+* PowerSeries ℚ :=
  PowerSeries.map (PowerSeries.constantCoeff (R := ℚ))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  obtain ⟨N, hN, hirr⟩ := h ℚ 2 (RingHom.ker bigPhi) (RingHom.ker_isPrime bigPhi)
  set S := {p : PrimeSpectrum (MvPolynomial (Fin 2) (PowerSeries ℚ)) |
          RingHom.ker bigPhi ≤ p.asIdeal ∧
            (MvPolynomial.C (PowerSeries.X : PowerSeries ℚ)) ^ N ∈ p.asIdeal} with hS
  have key : ∀ p ∈ S, MvPolynomial.X 0 * MvPolynomial.X 1 ∈ p.asIdeal := by
    intro p hp
    have h1 : MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C PowerSeries.X ∈
        RingHom.ker bigPhi := by
      rw [RingHom.mem_ker]
      simp [bigPhi, gV, phiA_X]
    have h2 : (MvPolynomial.C (PowerSeries.X : PowerSeries ℚ)) ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem N hp.2
    have := p.asIdeal.add_mem (hp.1 h1) h2
    simpa using this
  let P0 : PrimeSpectrum (MvPolynomial (Fin 2) (PowerSeries ℚ)) :=
    ⟨RingHom.ker (chi0.comp bigPhi), RingHom.ker_isPrime _⟩
  let P1 : PrimeSpectrum (MvPolynomial (Fin 2) (PowerSeries ℚ)) :=
    ⟨RingHom.ker (chi1.comp bigPhi), RingHom.ker_isPrime _⟩
  have hX : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  have hP0 : P0 ∈ S := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [P0, RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
      rw [hx, map_zero]
    · simp only [P0, RingHom.mem_ker, RingHom.comp_apply, map_pow]
      simp [bigPhi, phiA_X, chi0, zero_pow hN.ne']
  have hP1 : P1 ∈ S := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [P1, RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
      rw [hx, map_zero]
    · simp only [P1, RingHom.mem_ker, RingHom.comp_apply, map_pow]
      simp [bigPhi, phiA_X, chi1, zero_pow hN.ne']
  have n0 : MvPolynomial.X 0 ∉ P0.asIdeal := by
    simp [P0, bigPhi, gV, chi0, hX]
  have n1 : MvPolynomial.X 1 ∉ P1.asIdeal := by
    simp [P1, bigPhi, gV, chi1, hX]
  obtain ⟨q, hqS, hq0, hq1⟩ := hirr.2 _ _
    (PrimeSpectrum.isOpen_basicOpen (a := MvPolynomial.X 0))
    (PrimeSpectrum.isOpen_basicOpen (a := MvPolynomial.X 1)) ⟨P0, hP0, n0⟩ ⟨P1, hP1, n1⟩
  rcases q.isPrime.mem_or_mem (key q hqS) with h | h
  · exact hq0 h
  · exact hq1 h
