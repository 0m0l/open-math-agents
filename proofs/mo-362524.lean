import OMAStatements.S_mo_362524

open OMA.S_mo_362524
open NumberField

namespace OMA.P_mo_362524

abbrev K5 := CyclotomicField 5 ℚ

lemma cyc5 : IsCyclotomicExtension {5} ℚ K5 := by
  have : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 5 ℚ

lemma cm5 : IsCMField K5 := by
  have := cyc5
  exact IsCyclotomicExtension.Rat.isCMField K5 (S := {5}) ⟨5, rfl, by norm_num⟩

lemma finrank_F0 : Module.finrank ℚ (maximalRealSubfield K5) = 2 := by
  have := cm5
  have := cyc5
  have h4 : Module.finrank ℚ K5 = 4 := by
    rw [IsCyclotomicExtension.finrank (n := 5) K5
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
    decide
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K5) K5
  have := Module.finrank_mul_finrank ℚ (maximalRealSubfield K5) K5
  rw [h2, h4] at this
  omega

lemma unram {F : Type} [Field F] [NumberField F] (p : ℕ) (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ discr F) (P : Ideal (𝓞 F)) (hP : P.IsPrime)
    (hpP : ((p : ℕ) : 𝓞 F) ∈ P) :
    ¬ (P * P ∣ Ideal.span {((p : ℕ) : 𝓞 F)}) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hU := (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F) hpz).mp hd P hP (by simpa using hpP)
  have h1 : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one P ℤ
  have hlo : P.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hP.ne_top hpz).mpr (by simpa using hpP)
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa using hpz.ne_zero
  have h1' : (Ideal.span {(p : ℤ)}).ramificationIdx' P = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ hne]; exact h1
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
      Ideal.span {((p : ℕ) : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hle : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) ≤ P := by
    rw [hmap, Ideal.span_le]; simpa using hpP
  intro hdvd
  have := (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by
    rw [hmap, pow_two]; exact Ideal.le_of_dvd hdvd)
  exact this h1'

end OMA.P_mo_362524

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362524.main) := by
  intro hmain
  let F := maximalRealSubfield OMA.P_mo_362524.K5
  have hF2 : Module.finrank ℚ F = 2 := OMA.P_mo_362524.finrank_F0
  -- a prime not dividing the discriminant
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes ((discr F).natAbs + 1)
  have hd : ¬ (p : ℤ) ∣ discr F := by
    intro h
    have := Int.natAbs_dvd_natAbs.mpr h
    have h0 : (discr F).natAbs ≠ 0 := by simpa using discr_ne_zero F
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (by simpa using this)
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  let O := 𝓞 F
  let I : Ideal O := Ideal.span {((p : ℕ) : O)}
  have hIbot : I ≠ ⊥ := by
    simp only [I, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpI : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
  obtain ⟨⟨P0, hP0p, hP0lo⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := O)
  have hP0 : ((p : ℕ) : O) ∈ P0 := by
    have := (Ideal.liesOver_span_iff hP0p.ne_top hpz).mp hP0lo
    simpa using this
  classical
  let primes : Finset (Ideal O) := (UniqueFactorizationMonoid.normalizedFactors I).toFinset
  have hmem : ∀ P, P ∈ primes ↔ P.IsPrime ∧ P ∣ I := by
    intro P
    simp only [primes, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hIbot,
      Ideal.dvd_iff_le]
  have hP0mem : P0 ∈ primes := (hmem P0).mpr ⟨hP0p, Ideal.dvd_span_singleton.mpr hP0⟩
  have hcard : Nat.card (F →+* ℂ) = 2 := by
    rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card, hF2]
  obtain ⟨e1, e2, hne, huniv⟩ := Nat.card_eq_two_iff.mp hcard
  have hreal : ∀ (φ : F →+* ℂ) (x : F), (φ x).im = 0 := by
    intro φ x
    have hφ := IsTotallyReal.complexEmbedding_isReal φ
    rw [← hφ.coe_embedding_apply x]
    exact Complex.ofReal_im _
  let D : OMA.S_mo_362524.HilbertClassicalityData F p (PadicComplex p) :=
    { hFdeg := hF2
      emb1 := e1
      emb2 := e2
      emb1_ne := hne
      emb_all := by
        intro σ
        have : σ ∈ ({e1, e2} : Set _) := huniv ▸ Set.mem_univ σ
        simpa using this
      totallyReal1 := hreal e1
      totallyReal2 := hreal e2
      primeOfEmb1 := P0
      primeOfEmb2 := P0
      level := I
      level_dvd := dvd_refl _
      primesAbove := primes
      primesAbove_prime := fun P hP => (hmem P).mp hP
      primesAbove_maximal := fun P hP hd => (hmem P).mpr ⟨hP, hd⟩
      primeOfEmb1_mem := hP0mem
      primeOfEmb2_mem := hP0mem
      unramified := by
        intro P hP
        obtain ⟨hPp, hPd⟩ := (hmem P).mp hP
        exact OMA.P_mo_362524.unram (F := F) p hp hd P hPp (Ideal.dvd_span_singleton.mp hPd)
      resDeg := fun _ => 2
      resDeg_split := fun h => absurd rfl h
      resDeg_inert := fun _ => rfl
      k := 3
      hk := by norm_num
      w := 0
      classicalForms := ⊥
      iClassicalForms := ⊥
      classical_le_iClassical := le_refl _
      cuspidalForms := ⊤
      f := 1
      hf_cuspidal := Submodule.mem_top
      coeff1 := LinearMap.id
      hf_norm := rfl
      Uop := fun _ => LinearMap.id
      eigenvalue := fun _ => 1
      hf_eigen := fun _ _ => by simp
      eigenvalue_ne := fun _ _ => one_ne_zero
      slope := fun _ => 0
      slope_eq := fun _ _ => by simp
      theta1 := 0 }
  have h2 := (hmain p D).2.1 (fun P _ _ => by
    show (0 : ℚ) < ((3 : ℕ) : ℚ) - ((2 : ℕ) : ℚ)
    norm_num)
  exact one_ne_zero ((Submodule.mem_bot (PadicComplex p)).mp h2)
