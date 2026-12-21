import OMAStatements.S_mo_105966

/- Credit: @bigdegenenergy.
Separate the case of an integral polynomial presentation with denominator of constant
coefficient 1. Its linear equation survives at every prime, with no exceptional primes.
-/

namespace OMA.R_mo_105966_R1

open OMA.S_mo_105966 (AlgDegLE IsRationalDiagonal red)

/-- An integral rational presentation with `Q(0) = 1` gives degree at most one over
`ℚ(X)` and over every `𝔽_p(X)`, and every coefficient is an integer. -/
def H1 : Prop :=
  ∀ (f : PowerSeries ℚ) (P Q : Polynomial ℤ), Q.coeff 0 = 1 →
    ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) * f =
      ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) →
    AlgDegLE ℚ f 1 ∧ (∀ n : ℕ, (PowerSeries.coeff n f).den = 1) ∧
      ∀ p : ℕ, p.Prime → AlgDegLE (ZMod p) (red p f) 1

/-- The remaining diagonals have no integral rational presentation with `Q(0) = 1`. -/
def H2 : Prop :=
  ∀ f : PowerSeries ℚ, IsRationalDiagonal f →
    (¬ ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) * f =
        ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) →
    ((∃ d : ℕ, AlgDegLE ℚ f d) ↔
      ∃ d N : ℕ, ∀ p : ℕ, p.Prime → N < p →
        (∀ n : ℕ, ¬ p ∣ (PowerSeries.coeff n f).den) ∧ AlgDegLE (ZMod p) (red p f) d)

lemma linearRelation {K : Type} [CommRing K] (g : PowerSeries K)
    (P Q : Polynomial K) (hQ : Q ≠ 0) (h : (Q : PowerSeries K) * g = P) :
    AlgDegLE K g 1 := by
  refine ⟨Polynomial.monomial 1 Q - Polynomial.C P, ?_, ?_, ?_⟩
  · intro hz
    exact hQ (by simpa using congrArg (fun F : Polynomial (Polynomial K) => F.coeff 1) hz)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    have h1 : n ≠ 1 := ne_of_gt hn
    have h0 : n ≠ 0 := by omega
    simp [h0, Ne.symm h1, Polynomial.coeff_monomial, Polynomial.coeff_C]
  · simp [Polynomial.eval_monomial, h]

private theorem mapPolynomialCoe {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = (P.map φ : PowerSeries S) := by
  ext n
  simp [PowerSeries.coeff_map]

private theorem integralRationalCase : H1 := by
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

theorem main : H1 → H2 → type_of% @OMA.S_mo_105966.main := by
  intro h1 h2 f hf
  classical
  by_cases h : ∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
      ((Q.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) * f =
        ((P.map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)
  · obtain ⟨P, Q, hQ, hPQ⟩ := h
    obtain ⟨hAlg, hDen, hRed⟩ := h1 f P Q hQ hPQ
    constructor
    · intro _
      refine ⟨1, 0, fun p hp _ => ⟨?_, hRed p hp⟩⟩
      intro n
      rw [hDen n]
      exact fun hd => hp.ne_one (Nat.dvd_one.mp hd)
    · intro _
      exact ⟨1, hAlg⟩
  · exact h2 f hf h

end OMA.R_mo_105966_R1
