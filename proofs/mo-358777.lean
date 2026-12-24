import OMAStatements.S_mo_358777

namespace OMA.S_mo_358777

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

/-- The polynomial `X^2 + 1` over `ℤ`. -/
abbrev d295q : Polynomial ℤ := X ^ 2 + C 1

theorem d295q_monic : d295q.Monic := monic_X_pow_add_C 1 two_ne_zero

/-- The standard étale pair `(X^2 + 1, 2)`: `2 = 2 (X^2+1) - X * (2X)`. -/
abbrev d295P : StandardEtalePair ℤ where
  f := d295q
  monic_f := d295q_monic
  g := C 2
  cond := ⟨-X, C 2, 1, by
    rw [derivative_add, derivative_X_sq, derivative_C]
    show (C 2 * X + 0) * -X + ((X : Polynomial ℤ) ^ 2 + C 1) * C 2 = C 2 ^ 1
    rw [map_one]
    ring⟩

abbrev d295Ri := AdjoinRoot d295q

abbrev d295L := Localization.Away (AdjoinRoot.mk d295q (C 2))

/-- `X = Spec ℤ[i]`, `Y = Spec ℤ`. -/
abbrev d295X : Scheme := Spec (CommRingCat.of d295Ri)
abbrev d295Y : Scheme := Spec (CommRingCat.of ℤ)

def d295f : d295X ⟶ d295Y := Spec.map (CommRingCat.ofHom (algebraMap ℤ d295Ri))

def d295i : Spec (CommRingCat.of d295L) ⟶ d295X :=
  Spec.map (CommRingCat.ofHom (algebraMap d295Ri d295L))

theorem d295sepX : SchemeSeparated d295X := by
  unfold SchemeSeparated
  infer_instance

theorem d295sepY : SchemeSeparated d295Y := by
  unfold SchemeSeparated
  infer_instance

theorem d295smY : Smooth (Limits.terminal.from d295Y) := by
  have h : Limits.terminal.from d295Y =
      (specZIsTerminal.uniqueUpToIso Limits.terminalIsTerminal).hom :=
    Limits.terminal.hom_ext _ _
  rw [h]
  infer_instance

theorem d295two_pow_smul (k : ℕ) (x : d295Ri) (hx : (AdjoinRoot.mk d295q (C 2)) ^ k * x = 0) :
    x = 0 := by
  haveI : Module.Free ℤ d295Ri := Module.Free.of_basis (AdjoinRoot.powerBasis' d295q_monic).basis
  have h2 : AdjoinRoot.mk d295q (C 2) = algebraMap ℤ d295Ri 2 := by
    show AdjoinRoot.mk d295q (C 2) = algebraMap ℤ d295Ri 2
    rw [AdjoinRoot.algebraMap_eq]
    rfl
  rw [h2, ← map_pow, ← Algebra.smul_def] at hx
  rcases smul_eq_zero.1 hx with h | h
  · exact absurd h (pow_ne_zero _ two_ne_zero)
  · exact h

theorem d295dense : DenseRange (⇑d295i) := by
  show DenseRange (PrimeSpectrum.comap (algebraMap d295Ri d295L))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  intro x hx
  rw [RingHom.mem_ker] at hx
  obtain ⟨⟨m, hm'⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (AdjoinRoot.mk d295q (C 2))) d295L x).1 hx
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm'
  rw [d295two_pow_smul k x hm]
  exact Ideal.zero_mem _

theorem d295etale : Etale (d295i ≫ d295f) := by
  have hcomp : d295i ≫ d295f = Spec.map (CommRingCat.ofHom (algebraMap ℤ d295L)) := by
    unfold d295i d295f
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_int _ _))
  rw [hcomp]
  have hE : Algebra.Etale ℤ d295L := Algebra.Etale.of_equiv (d295P.equivAwayAdjoinRoot :
    d295P.Ring ≃ₐ[ℤ] d295L)
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.2 hE

theorem d295gen : GenEtale d295f :=
  ⟨Spec (CommRingCat.of d295L), d295i,
    by unfold d295i; infer_instance, d295dense, d295etale⟩

theorem d295lci : LCIOver d295f := by
  refine ⟨Spec (CommRingCat.of (Polynomial ℤ)),
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))), ?_,
    Spec.map (CommRingCat.ofHom (AdjoinRoot.mk d295q)), ?_, ?_⟩
  · have hS : Algebra.Smooth ℤ (Polynomial ℤ) := {}
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.2 hS
  · exact IsClosedImmersion.spec_of_surjective _ (AdjoinRoot.mk_surjective)
  · unfold d295f
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_int _ _))

/-- The point `i ↦ 1 + t` of `ℤ[i]` with values in `𝔽₂[t]/(t²)`. -/
def d295phi : d295Ri →+* jetRing (ZMod 2) 1 :=
  AdjoinRoot.lift (algebraMap ℤ (jetRing (ZMod 2) 1))
    (Ideal.Quotient.mk _ (1 + X)) (by
      have h2 : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
      have hq : ((1 + X) ^ 2 + 1 : Polynomial (ZMod 2)) = X ^ (1 + 1) := by
        linear_combination (X + 1) * h2
      show eval₂ _ _ ((X : Polynomial ℤ) ^ 2 + C 1) = 0
      rw [eval₂_add, eval₂_X_pow, eval₂_C, map_one, ← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_add, hq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)

theorem d295_coeff_contra (p : Polynomial (ZMod 2))
    (h1 : X ^ (1 + 1) ∣ p - (1 + X)) (h3 : X ^ (2 * 1 + 1 + 1) ∣ p ^ 2 + 1) : False := by
  obtain ⟨s, hs⟩ := h1
  have h2 : ((2 : ℕ) : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  have hp : p ^ 2 + 1 = X ^ 2 + X ^ (2 * 1 + 1 + 1) * s ^ 2 := by
    linear_combination (p + 1 + X + X ^ 2 * s) * hs + (1 + X + X ^ 2 * s + X ^ 3 * s) * h2
  rw [hp, dvd_add_left (dvd_mul_right _ _)] at h3
  have h4 := Polynomial.X_pow_dvd_iff.1 h3 2 (by norm_num)
  simp at h4

theorem d295_no (D : NewtonGroupoidData d295f) : False := by
  obtain ⟨x', y', -, h2, -⟩ := D.newton_lift 1 (ZMod 2)
    (Spec.map (CommRingCat.ofHom d295phi) ≫ d295f) (Spec.map (CommRingCat.ofHom d295phi)) rfl
  rw [← Spec.map_preimage x'] at h2
  unfold jetTruncMor at h2
  rw [← Spec.map_comp] at h2
  have h4 := Spec.map_injective h2
  have h5 := congrArg (fun g => g.hom (AdjoinRoot.root d295q)) h4
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h5
  have hroot : (AdjoinRoot.root d295q) ^ 2 + 1 = 0 := by
    have := AdjoinRoot.eval₂_root d295q
    simpa [d295q, eval₂_add, eval₂_X_pow, eval₂_C] using this
  have hr2 : ((Spec.preimage x').hom (AdjoinRoot.root d295q)) ^ 2 + 1 = 0 := by
    rw [← map_pow, ← map_one (Spec.preimage x').hom, ← map_add, hroot, map_zero]
  generalize (Spec.preimage x').hom (AdjoinRoot.root d295q) = r at h5 hr2
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  have e1 : truncHom (ZMod 2) 1 (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p := rfl
  have e2 : d295phi (AdjoinRoot.root d295q) = Ideal.Quotient.mk _ (1 + X) :=
    AdjoinRoot.lift_root _
  rw [e1, e2] at h5
  have h6 := h5
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h6
  rw [← map_pow, ← map_one (Ideal.Quotient.mk _), ← map_add, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hr2
  exact d295_coeff_contra p h6 hr2

end

end OMA.S_mo_358777

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358777.main) := fun h => by
  obtain ⟨D⟩ := h OMA.S_mo_358777.d295X OMA.S_mo_358777.d295Y OMA.S_mo_358777.d295f
    OMA.S_mo_358777.d295sepX OMA.S_mo_358777.d295sepY OMA.S_mo_358777.d295gen
    OMA.S_mo_358777.d295lci OMA.S_mo_358777.d295smY
  exact OMA.S_mo_358777.d295_no D
