import OMAStatements.S_mo_362524

open OMA.S_mo_362524
open NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362524.main) := by
  intro hmain
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  have := IsCyclotomicExtension.Rat.isCMField (CyclotomicField 5 ℚ) (S := {5}) ⟨5, rfl, by norm_num⟩
  let F := maximalRealSubfield (CyclotomicField 5 ℚ)
  have hF2 : Module.finrank ℚ F = 2 := by
    have h := Module.finrank_mul_finrank ℚ F (CyclotomicField 5 ℚ)
    rw [Algebra.IsQuadraticExtension.finrank_eq_two F (CyclotomicField 5 ℚ), IsCyclotomicExtension.finrank (n := 5)
      (CyclotomicField 5 ℚ) (Polynomial.cyclotomic.irreducible_rat (by norm_num)),
      show Nat.totient 5 = 4 by decide] at h
    omega
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes ((discr F).natAbs + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hpz := Nat.prime_iff_prime_int.mp hp
  have hd : ¬ (p : ℤ) ∣ discr F := fun h => by
    have := Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natCast_dvd.1 h)
    omega
  let I : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hIbot : I ≠ ⊥ := by simpa [I] using hp.ne_zero
  have := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
  obtain ⟨⟨P0, hP0p, hP0lo⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 F)
  have hP0 : (p : 𝓞 F) ∈ P0 := by
    simpa using (Ideal.liesOver_span_iff hP0p.ne_top hpz).mp hP0lo
  classical
  let primes := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hmem : ∀ P, P ∈ primes ↔ P.IsPrime ∧ P ∣ I := fun P => by
    simp only [primes, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hIbot,
      Ideal.dvd_iff_le]
  have hP0mem : P0 ∈ primes := (hmem P0).mpr ⟨hP0p, Ideal.dvd_span_singleton.mpr hP0⟩
  obtain ⟨e1, e2, hne, huniv⟩ := Nat.card_eq_two_iff.mp
    (show Nat.card (F →+* ℂ) = 2 by rw [Nat.card_eq_fintype_card, Embeddings.card, hF2])
  have hreal : ∀ (φ : F →+* ℂ) (x : F), (φ x).im = 0 := fun φ x => by
    rw [← (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x]
    exact Complex.ofReal_im _
  let D : HilbertClassicalityData F p (PadicComplex p) :=
    { hFdeg := hF2
      emb1 := e1
      emb2 := e2
      emb1_ne := hne
      emb_all := fun σ => by simpa using (huniv ▸ Set.mem_univ σ : σ ∈ ({e1, e2} : Set _))
      totallyReal1 := hreal e1
      totallyReal2 := hreal e2
      primeOfEmb1 := P0
      primeOfEmb2 := P0
      level := I
      level_dvd := dvd_rfl
      primesAbove := primes
      primesAbove_prime := fun P => (hmem P).mp
      primesAbove_maximal := fun P h d => (hmem P).mpr ⟨h, d⟩
      primeOfEmb1_mem := hP0mem
      primeOfEmb2_mem := hP0mem
      unramified := fun P hP hdvd => by
        obtain ⟨hPp, hPd⟩ := (hmem P).mp hP
        have hpP : (p : 𝓞 F) ∈ P := Ideal.dvd_span_singleton.mp hPd
        have := (not_dvd_discr_iff_forall_mem F (𝓞 F) hpz).mp hd P hPp (by simpa)
        have := (Ideal.liesOver_span_iff hPp.ne_top hpz).mpr
          (by simpa : ((p : ℤ) : 𝓞 F) ∈ P)
        have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = I := by
          simp [I, Ideal.map_span]
        refine (Ideal.ramificationIdx'_ne_one_iff (p := Ideal.span {(p : ℤ)}) (P := P)
          (by rw [hmap]; simpa [I, Ideal.span_le])).mpr
          (by rw [hmap, pow_two]; exact Ideal.le_of_dvd hdvd) ?_
        rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (by simpa using hp.ne_zero)]
        exact Ideal.ramificationIdx_eq_one P ℤ
      resDeg := fun _ => 2
      resDeg_split := fun h => absurd rfl h
      resDeg_inert := fun _ => rfl
      k := 3
      hk := by norm_num
      w := 0
      classicalForms := ⊥
      iClassicalForms := ⊥
      classical_le_iClassical := le_rfl
      cuspidalForms := ⊤
      f := 1
      hf_cuspidal := trivial
      coeff1 := LinearMap.id
      hf_norm := rfl
      Uop := fun _ => LinearMap.id
      eigenvalue := 1
      hf_eigen := by simp
      eigenvalue_ne := by simp
      slope := 0
      slope_eq := by simp
      theta1 := 0 }
  exact one_ne_zero ((Submodule.mem_bot (PadicComplex p)).mp
    ((hmain p D).2.1 fun _ _ _ => show (0 : ℚ) < (3 : ℕ) - (2 : ℕ) by norm_num))
