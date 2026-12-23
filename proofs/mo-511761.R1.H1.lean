import OMAReductions.R_mo_511761_R1
import Mathlib

/-!
# mo-511761.R1.H1: Finite-dimensional complex quotient separating `f ∉ I`

For `R = MvPolynomial (Fin 3) ℂ`, an ideal `I : Ideal R`, and `f ∉ I`:
1. Take a maximal ideal `M` of `R` containing the colon ideal `I.colon (Ideal.span {f})`.
   Then `I ≤ M`, and the image of `f` in the Noetherian local ring `L = Localization.AtPrime M̄`
   of `S = R ⧸ I` at `M̄ = M.map (Ideal.Quotient.mk I)` is nonzero.
2. By Krull's intersection theorem (`Ideal.iInf_pow_eq_bot_of_isLocalRing`), there exists `k : ℕ`
   such that this image is not in `(IsLocalRing.maximalIdeal L) ^ k`, whence `f ∉ I ⊔ M ^ k`.
3. Set `J = I ⊔ M ^ k`. By Zariski's lemma (`finite_of_finite_type_of_isJacobsonRing`), `R ⧸ M`
   is finite-dimensional over `ℂ`, so each `X i` satisfies a monic polynomial `p_i(X i) ∈ M`.
   Then `p_i(X i) ^ k ∈ M ^ k ≤ J`, so every algebra generator `mk J (X i)` of `R ⧸ J` is
   integral over `ℂ`. Hence `Module.Finite ℂ (R ⧸ J)` by `Algebra.finite_adjoin_of_finite_of_isIntegral`.
-/

theorem OMA.solution : OMA.R_mo_511761_R1.H1 := by
  classical
  open OMA.S_mo_511761 in
  intro I f hfI
  -- 1. Maximal ideal M containing the colon ideal {r | r * f ∈ I}
  let K : Ideal R :=
    { carrier := {r : R | r * f ∈ I}
      add_mem' := fun {a b} ha hb => by
        change (a + b) * f ∈ I
        rw [add_mul]
        exact I.add_mem ha hb
      zero_mem' := by change (0 : R) * f ∈ I; simp
      smul_mem' := fun c {x} hx => by
        change (c * x) * f ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left c hx }
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ K := htop.symm ▸ Submodule.mem_top
    change (1 : R) * f ∈ I at h1
    rw [one_mul] at h1
    exact hfI h1
  obtain ⟨M, hM_max, hKM⟩ := Ideal.exists_le_maximal K hK_ne_top
  have hIM : I ≤ M := fun x hx => hKM (show x * f ∈ I from I.mul_mem_right f hx)
  -- 2. Pass to S = R ⧸ I and localize at M̄ = M.map (Ideal.Quotient.mk I)
  let S := R ⧸ I
  let π : R →+* S := Ideal.Quotient.mk I
  let Mbar : Ideal S := M.map π
  have hMbar_comap : Mbar.comap π = M := by
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective]
    change M ⊔ RingHom.ker π = M
    rw [Ideal.mk_ker]
    exact sup_eq_left.mpr hIM
  have hMbar_prime : Mbar.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : R) ∈ M := by
        rw [← hMbar_comap, Ideal.mem_comap, map_one, htop]
        exact Submodule.mem_top
      exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M h1 isUnit_one)
    · intro a b hab
      obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
      have hmul : a' * b' ∈ M := by
        rw [← hMbar_comap, Ideal.mem_comap, map_mul]
        exact hab
      rcases hM_max.isPrime.mem_or_mem hmul with ha | hb
      · exact Or.inl (Ideal.mem_map_of_mem π ha)
      · exact Or.inr (Ideal.mem_map_of_mem π hb)
  have : Mbar.IsPrime := hMbar_prime
  let L := Localization.AtPrime Mbar
  -- The image of π f in L is nonzero
  have hfL_ne : algebraMap S L (π f) ≠ 0 := by
    intro h0
    rw [IsLocalization.map_eq_zero_iff Mbar.primeCompl] at h0
    obtain ⟨⟨s, hs⟩, hsf⟩ := h0
    obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
    have hsf' : s' * f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [π, map_mul] using hsf
    have hs'M : s' ∈ M := hKM (show s' * f ∈ I from hsf')
    exact hs (Ideal.mem_map_of_mem π hs'M)
  -- 3. Krull's intersection theorem on the Noetherian local ring L
  have : IsNoetherianRing S :=
    isNoetherianRing_of_surjective R S (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Mbar.primeCompl L inferInstance
  let mL : Ideal L := IsLocalRing.maximalIdeal L
  have hmL_ne : mL ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal L).ne_top
  have hkrull : (⨅ k : ℕ, mL ^ k) = ⊥ :=
    @Ideal.iInf_pow_eq_bot_of_isLocalRing L _ mL _ _ hmL_ne
  have hex_k : ∃ k : ℕ, algebraMap S L (π f) ∉ mL ^ k := by
    by_contra hall
    push Not at hall
    have hmem : algebraMap S L (π f) ∈ ⨅ k : ℕ, mL ^ k :=
      Ideal.mem_iInf.mpr hall
    rw [hkrull, Ideal.mem_bot] at hmem
    exact hfL_ne hmem
  obtain ⟨k, hk⟩ := hex_k
  -- 4. Set J = I ⊔ M ^ k
  let J : Ideal R := I ⊔ M ^ k
  have hIJ : I ≤ J := le_sup_left
  have hfJ : f ∉ J := by
    intro hf
    rcases Submodule.mem_sup.mp hf with ⟨a, haI, b, hbMk, hab⟩
    have hpi_eq : π f = π b := by
      rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem.mpr haI), zero_add]
    have hpi_mem : π f ∈ Mbar ^ k := by
      rw [hpi_eq, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π hbMk
    have hL_mem : algebraMap S L (π f) ∈ (IsLocalRing.maximalIdeal L) ^ k := by
      have hmap : Mbar.map (algebraMap S L) = IsLocalRing.maximalIdeal L :=
        Localization.AtPrime.map_eq_maximalIdeal
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem (algebraMap S L) hpi_mem
    exact hk hL_mem
  -- 5. Show Module.Finite ℂ (R ⧸ J) using Zariski's lemma on R ⧸ M and integral generators
  have : M.IsMaximal := hM_max
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have hftM : Algebra.FiniteType ℂ (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M) Ideal.Quotient.mk_surjective
  have hfinM : Module.Finite ℂ (R ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ M)
  have hint_gen : ∀ i : Fin 3, IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i)) := by
    intro i
    have hintM : IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ M (MvPolynomial.X i)) :=
      Algebra.IsIntegral.isIntegral _
    obtain ⟨p, hp_monic, hp_eval⟩ := hintM
    refine ⟨p ^ k, hp_monic.pow k, ?_⟩
    have hpM : Polynomial.aeval (MvPolynomial.X i) p ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ ℂ M (Polynomial.aeval (MvPolynomial.X i) p) = 0
      rw [← Polynomial.aeval_algHom_apply]
      simpa [Polynomial.aeval_def] using hp_eval
    have hpkJ : Polynomial.aeval (MvPolynomial.X i) (p ^ k) ∈ J := by
      rw [map_pow]
      exact (le_sup_right : M ^ k ≤ J) (Ideal.pow_mem_pow hpM k)
    have hzero : Ideal.Quotient.mkₐ ℂ J (Polynomial.aeval (MvPolynomial.X i) (p ^ k)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hpkJ
    rw [← Polynomial.aeval_algHom_apply] at hzero
    simpa [Polynomial.aeval_def] using hzero
  -- R ⧸ J is generated as a ℂ-algebra by the finite set {mk J (X i) | i : Fin 3}
  let s : Set (R ⧸ J) := Set.range (fun i : Fin 3 => Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i))
  have hadj_top : Algebra.adjoin ℂ s = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mkₐ ℂ J r ∈ Algebra.adjoin ℂ s
    have hr : r ∈ Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin 3 → R)) := by
      rw [MvPolynomial.adjoin_range_X]; exact Algebra.mem_top
    have himg : (Algebra.adjoin ℂ (Set.range (MvPolynomial.X : Fin 3 → R))).map (Ideal.Quotient.mkₐ ℂ J) =
        Algebra.adjoin ℂ s := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    rw [← himg]
    exact ⟨r, hr, rfl⟩
  have hfin_adj : Module.Finite ℂ (Algebra.adjoin ℂ s) := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) ?_
    rintro _ ⟨i, rfl⟩
    exact hint_gen i
  have hfinJ : Module.Finite ℂ (R ⧸ J) := by
    let e : (Algebra.adjoin ℂ s) ≃ₗ[ℂ] (R ⧸ J) :=
      (Subalgebra.equivOfEq _ _ hadj_top).toLinearEquiv.trans Subalgebra.topEquiv.toLinearEquiv
    exact Module.Finite.equiv e
  exact ⟨J, hIJ, hfJ, hfinJ⟩
