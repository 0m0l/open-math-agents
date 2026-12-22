import OMAStatements.S_mo_331989
import Mathlib
-- Credit: @pankajarm

theorem OMA.isLoc_331989 : IsLocalization (⊥ : Ideal ℤ).primeCompl ℚ := by
  rw [Ideal.primeCompl_bot]; infer_instance

noncomputable def OMA.eta_331989 : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

theorem OMA.range_331989 :
    Set.range (PrimeSpectrum.comap (algebraMap ℤ ℚ)) = {OMA.eta_331989} := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    have hq : q.asIdeal = ⊥ := by
      rcases Ideal.eq_bot_or_top q.asIdeal with h | h
      · exact h
      · exact absurd h q.isPrime.ne_top
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap ℤ ℚ) q.asIdeal = ⊥
    rw [hq]
    exact Ideal.comap_bot_of_injective _ (algebraMap ℤ ℚ).injective_int
  · rintro rfl
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    apply PrimeSpectrum.ext
    show Ideal.comap (algebraMap ℤ ℚ) ⊥ = ⊥
    exact Ideal.comap_bot_of_injective _ (algebraMap ℤ ℚ).injective_int

theorem OMA.not_open_331989 : ¬ IsOpen ({OMA.eta_331989} : Set (PrimeSpectrum ℤ)) := by
  intro ho
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp ho.isClosed_compl
  have hzero : ∀ x ∈ I, x = 0 := by
    intro x hx
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hne : (p : ℤ) ≠ 0 := hpz.ne_zero
    have hprime : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime hne).mpr hpz
    let P : PrimeSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, hprime⟩
    have hPne : P ∈ ({OMA.eta_331989} : Set (PrimeSpectrum ℤ))ᶜ := by
      intro h
      have h2 : P.asIdeal = (⊥ : Ideal ℤ) := congrArg PrimeSpectrum.asIdeal h
      have : (p : ℤ) ∈ P.asIdeal := Ideal.subset_span (Set.mem_singleton _)
      rw [h2, Ideal.mem_bot] at this
      exact hne this
    rw [hI] at hPne
    have hxP : x ∈ P.asIdeal := hPne hx
    have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.mp hxP
    by_contra hx0
    have := Int.natAbs_le_of_dvd_ne_zero hdvd hx0
    simp at this
    omega
  have hmem : OMA.eta_331989 ∈ PrimeSpectrum.zeroLocus (I : Set ℤ) := by
    intro x hx
    show x ∈ (⊥ : Ideal ℤ)
    rw [Ideal.mem_bot]; exact hzero x hx
  rw [← hI] at hmem
  exact hmem rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331989.main) := by
  intro h
  have := @h ℤ ℚ _ _ _ ⊥ Ideal.isPrime_bot OMA.isLoc_331989
  rw [OMA.range_331989] at this
  obtain ⟨U, Z, hU, hZ, hUZ⟩ := this
  have hZuniv : ∀ y : PrimeSpectrum ℤ, y ∈ Z := by
    intro y
    have hη : OMA.eta_331989 ∈ Z := (hUZ.symm ▸ Set.mem_singleton _ : OMA.eta_331989 ∈ U ∩ Z).2
    have hle : OMA.eta_331989 ≤ y := by
      show (⊥ : Ideal ℤ) ≤ y.asIdeal
      exact bot_le
    have hcl := (PrimeSpectrum.le_iff_mem_closure _ _).mp hle
    exact (closure_minimal (Set.singleton_subset_iff.mpr hη) hZ) hcl
  apply OMA.not_open_331989
  have : ({OMA.eta_331989} : Set (PrimeSpectrum ℤ)) = U := by
    rw [hUZ]; ext y; simp [hZuniv y]
  rw [this]; exact hU
