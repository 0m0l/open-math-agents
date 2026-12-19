import OMAStatements.S_mo_137580
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_137580.main := by
  intro k R _ _ _ X f U n hn b t s hs
  have hmono : ∀ {Y : Scheme} (a1 a2 : Y ⟶ (U : Scheme)), a1 ≫ U.ι = a2 ≫ U.ι → a1 = a2 :=
    fun a1 a2 h => (cancel_mono U.ι).mp h
  constructor
  · rintro ⟨a, ha, -⟩
    exact ⟨t ≫ a, by show (t ≫ a) ≫ U.ι = t ≫ s; rw [Category.assoc, ha],
      fun a' h => hmono _ _ (by rw [h, Category.assoc, ha])⟩
  · rintro ⟨a', ha', -⟩
    have hrange : Set.range s ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      by_contra hp
      let A := PowerSeries R
      let p' : PrimeSpectrum A := p
      obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p'.asIdeal p'.isPrime.ne_top
      let mpt0 : PrimeSpectrum A := ⟨M, hM.isPrime⟩
      let mpt : Spec (CommRingCat.of (PowerSeries R)) := mpt0
      have hopen : IsOpen (s ⁻¹' (U : Set X)) := U.isOpen.preimage s.continuous
      have hcl : mpt ∈ closure {p'} := (PrimeSpectrum.le_iff_mem_closure p' mpt).mp hpM
      have hnot : mpt ∉ s ⁻¹' (U : Set X) := by
        have := closure_minimal (Set.singleton_subset_iff.mpr hp) hopen.isClosed_compl
        exact this hcl
      apply hnot
      have hX : (PowerSeries.X : A) ∈ M := by
        by_contra hXM
        obtain ⟨y, c, hc, hyc⟩ := hM.exists_inv hXM
        have hcu : IsUnit c := by
          rw [PowerSeries.isUnit_iff_constantCoeff]
          have : c = 1 - y * PowerSeries.X := by rw [← hyc]; ring
          rw [this]
          simp
        exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hc hcu)
      have hI : Ideal.span ({(PowerSeries.X : A) ^ n} : Set A) ≤ M := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact M.pow_mem_of_mem hX n hn
      obtain ⟨q, hq⟩ : mpt0 ∈ Set.range (PrimeSpectrum.comap
          (Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : A) ^ n} : Set A)))) := by
        rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
          PrimeSpectrum.mem_zeroLocus, Ideal.mk_ker]
        exact hI
      have h1 : (t ≫ s) q = s mpt := by
        show s (t q) = s mpt
        congr 1
      show s mpt ∈ (U : Set X)
      rw [← h1, ← ha']
      exact (a' q).2
    refine ⟨IsOpenImmersion.lift U.ι s hrange, IsOpenImmersion.lift_fac _ _ _,
      fun a h => hmono _ _ (by rw [h, IsOpenImmersion.lift_fac])⟩
