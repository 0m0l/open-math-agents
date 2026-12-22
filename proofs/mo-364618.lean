import OMAStatements.S_mo_364618

open AlgebraicGeometry CategoryTheory MeasureTheory

universe v

namespace OMA.S_mo_364618

/-- Fubini and finite one-variable root sets give nullity in every finite dimension. -/
private theorem polynomial_zero_set_null {F : Type v} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [SecondCountableTopology F] [T1Space F]
    [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [SigmaFinite μ] [NullSingletonClass μ] (n : ℕ)
    (p : MvPolynomial (Fin n) F) (hp : p ≠ 0) :
    (Measure.pi fun _ : Fin n => μ) {x | MvPolynomial.eval x p = 0} = 0 := by
  classical
  induction n with
  | zero =>
    have hempty : {x : Fin 0 → F | MvPolynomial.eval x p = 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hinj : Function.Injective (MvPolynomial.aeval x : MvPolynomial (Fin 0) F →ₐ[F] F) :=
        MvPolynomial.aeval_injective_iff_of_isEmpty.mpr (algebraMap F F).injective
      apply hp (hinj ?_)
      rw [map_zero]
      exact hx
    rw [hempty, measure_empty]
  | succ n ih =>
    let ν := Measure.pi fun _ : Fin n => μ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => F) 0
    let Q := MvPolynomial.finSuccEquiv F n p
    have hQ : Q ≠ 0 := by
      intro h
      apply hp
      apply (MvPolynomial.finSuccEquiv F n).injective
      rw [map_zero]
      exact h
    let T : Set (F × (Fin n → F)) := {z | MvPolynomial.eval (e.symm z) p = 0}
    have hT : MeasurableSet T :=
      ((MvPolynomial.continuous_eval p).measurable.comp e.symm.measurable) (measurableSet_singleton 0)
    have hTpre : e ⁻¹' T = {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [T]
    have hpres : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    rw [← hTpre, hpres.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    have hgood : ∀ᵐ y ∂ν, MvPolynomial.eval y (Q.coeff Q.natDegree) ≠ 0 := by
      apply ae_iff.mpr
      simpa only [not_ne_iff, Polynomial.leadingCoeff] using
        ih Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ)
    rw [← lintegral_zero (μ := ν)]
    apply lintegral_congr_ae
    filter_upwards [hgood] with y hy
    let q := Polynomial.map (MvPolynomial.eval y) Q
    have hq : q ≠ 0 := fun h => hy (by
      have heq := congrArg (fun t : Polynomial F => t.coeff Q.natDegree) h
      simpa only [q, Polynomial.coeff_map, Polynomial.coeff_zero] using heq)
    have hsection : (fun x => (x, y)) ⁻¹' T = {x | q.IsRoot x} := by
      ext x
      have he : e.symm (x, y) = Fin.cons x y := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
      change MvPolynomial.eval (e.symm (x, y)) p = 0 ↔ q.eval x = 0
      rw [he, MvPolynomial.eval_eq_eval_mv_eval']
    rw [hsection]
    exact (Polynomial.finite_setOfPred_isRoot hq).measure_zero μ

/-- Incomparability of primes in a quasi-finite fiber forces a nonzero contraction. -/
private theorem nonzero_in_contraction {B A : Type*} [CommRing B] [CommRing A]
    [IsDomain B] [IsDomain A] [Algebra B A] [Algebra.QuasiFinite B A]
    (I : Ideal A) (hI : I ≠ ⊥) : ∃ b : B, b ≠ 0 ∧ algebraMap B A b ∈ I := by
  classical
  by_contra! h
  have hcomap : I.comap (algebraMap B A) = ⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    exact Ideal.mem_bot.mpr (by_contra (fun hn => h b hn hb))
  have hminimal : (⊥ : Ideal B) ∈ (I.comap (algebraMap B A)).minimalPrimes := by
    rw [hcomap]
    change (⊥ : Ideal B) ∈ minimalPrimes B
    simp [IsDomain.minimalPrimes_eq_singleton_bot B]
  obtain ⟨J, hJ, hIJ, hJB⟩ :=
    Ideal.exists_comap_eq_of_mem_minimalPrimes (algebraMap B A) ⊥ hminimal
  let : J.IsPrime := hJ
  have hUnder : (⊥ : Ideal A).under B = J.under B := by
    change Ideal.comap (algebraMap B A) ⊥ = Ideal.comap (algebraMap B A) J
    rw [hJB]
    exact le_antisymm ((Ideal.comap_mono (bot_le : (⊥ : Ideal A) ≤ J)).trans_eq hJB) bot_le
  have hebot := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := B) (⊥ : Ideal A) J bot_le hUnder
  exact hI (le_antisymm (hIJ.trans_eq hebot.symm) bot_le)

/-- The image of the closed complement in an étale chart lies in a hypersurface. -/
private theorem chart_complement_subset_polynomial_zero_set
    {F A : Type v} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
    {X : Scheme.{v}} [IsIntegral X] {f : X ⟶ FieldSpec F}
    (U : X.Opens) (hU : (U : Set X).Nonempty)
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    {n : ℕ} (c : MvPolynomial (Fin n) F →ₐ[F] A) (hc : c.toRingHom.Etale) :
    ∃ p : MvPolynomial (Fin n) F, p ≠ 0 ∧
      chartImage j c (closedComplementPoints (f := f) U) ⊆ {x | MvPolynomial.eval x p = 0} := by
  classical
  let W : Set (PrimeSpectrum A) := j ⁻¹' (U : Set X)
  have hW : IsOpen W := U.2.preimage j.continuous
  have hWne : W.Nonempty := by
    have hrange : (Set.range j).Nonempty := ⟨j ⟨⊥, inferInstance⟩, ⟨_, rfl⟩⟩
    obtain ⟨_, ⟨⟨z, rfl⟩, hz⟩⟩ :=
      (U.2.dense hU).inter_open_nonempty (Set.range j) j.isOpenEmbedding.isOpen_range hrange
    exact ⟨z, hz⟩
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Wᶜ).mp hW.isClosed_compl
  have hIne : I ≠ ⊥ := by
    intro hi
    obtain ⟨w, hw⟩ := hWne
    have : w ∈ Wᶜ := by rw [hI, hi, PrimeSpectrum.zeroLocus_bot]; trivial
    exact this hw
  let B := MvPolynomial (Fin n) F
  let : Algebra B A := c.toRingHom.toAlgebra
  let : Algebra.Etale B A := RingHom.etale_algebraMap.mp hc
  obtain ⟨p, hp, hpI⟩ := nonzero_in_contraction (B := B) I hIne
  refine ⟨p, hp, ?_⟩
  rintro y ⟨a, x, hx, hxa, rfl⟩
  have hra : PrimeSpectrum.comap a.toRingHom ⟨⊥, inferInstance⟩ ∈ Wᶜ := by
    let point : FieldSpec F := ⟨⊥, inferInstance⟩
    have hx' : x.val point ∉ U := hx
    have hpoint : x.val point = j (PrimeSpectrum.comap a.toRingHom point) := calc
      x.val point = (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ j) point :=
        congrArg (fun k : FieldSpec F ⟶ X => k point) hxa
      _ = _ := Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom a.toRingHom)) j point
    change j (PrimeSpectrum.comap a.toRingHom point) ∉ U
    rwa [← hpoint]
  have hz : a (c p) = 0 := by
    rw [hI] at hra
    exact Ideal.mem_bot.mp (hra hpI)
  have heval : MvPolynomial.aeval (fun i => a (c (MvPolynomial.X i))) = a.comp c := by
    ext i
    simp
  change MvPolynomial.eval (fun i => a (c (MvPolynomial.X i))) p = 0
  rw [← MvPolynomial.aeval_eq_eval, heval]
  exact hz

end OMA.S_mo_364618

open OMA.S_mo_364618

theorem OMA.solution : type_of% @OMA.S_mo_364618.main := by
  intro F _ _ _ _ X f _ _ _ _ U hU A _ _ _ j _ _ n c hc
  obtain ⟨p, hp, hab⟩ := chart_complement_subset_polynomial_zero_set U hU j c hc (f := f)
  apply measure_mono_null hab
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  borelize F
  exact polynomial_zero_set_null Measure.addHaar n p hp
