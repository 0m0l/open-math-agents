import OMAReductions.R_mo_444412_R1

-- Credit: @longvvy

namespace OMA.P_mo_444412_R1_H1

open OMA.S_mo_444412 OMA.R_mo_444412_R1 MvPolynomial PrimeSpectrum Topology

private def Decomp {a b c : ℕ} (T : Tensor3 a b c) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ),
    ∀ i j k, T i j k = ∑ l, u l i * v l j * w l k

private lemma rank_le_iff_decomp {a b c r : ℕ} (T : Tensor3 a b c) :
    rank T ≤ r ↔ Decomp T r := by
  constructor
  · intro hr
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨u, v, w, hT⟩ := decomp T
    rw [hk]
    refine ⟨Fin.addCases (motive := fun _ => Fin a → ℂ) u (fun _ _ => 0),
      Fin.addCases (motive := fun _ => Fin b → ℂ) v (fun _ _ => 0),
      Fin.addCases (motive := fun _ => Fin c → ℂ) w (fun _ _ => 0), ?_⟩
    intro i j k'
    simp [Fin.sum_univ_add, hT]
  · rintro ⟨u, v, w, hT⟩
    exact bound T u v w hT

private lemma exists_closedPoint_in_constructible
    {K : Type*} [Field K] [IsAlgClosed K] {σ : Type*} [Finite σ]
    {S : Set (PrimeSpectrum (MvPolynomial σ K))}
    (hSc : IsConstructible S) (hSne : S.Nonempty) :
    ∃ a : σ → K,
      (⟨MvPolynomial.vanishingIdeal K {a}, inferInstance⟩ :
        PrimeSpectrum (MvPolynomial σ K)) ∈ S := by
  obtain ⟨Cdata, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hSc
  obtain ⟨P, hP⟩ := hSne
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] at hP
  obtain ⟨C, hC, hPC⟩ := hP
  have hloc : IsLocallyClosed C.toSet :=
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨M, hMC, hMclosed⟩ := nonempty_inter_closedPoints ⟨P, hPC⟩ hloc
  have hMmax : M.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal M).mp hMclosed
  obtain ⟨a, ha⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hMmax
  refine ⟨a, ?_⟩
  have hMeq : M = ⟨MvPolynomial.vanishingIdeal K {a}, inferInstance⟩ :=
    PrimeSpectrum.ext ha
  rw [← hMeq]
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop]
  exact ⟨C, hC, hMC⟩

private noncomputable def projHom
    {K : Type*} [Field K] {σ τ ι : Type*}
    (eqs : ι → MvPolynomial (τ ⊕ σ) K) :
    MvPolynomial σ K →+* MvPolynomial (τ ⊕ σ) K ⧸ Ideal.span (Set.range eqs) :=
  (Ideal.Quotient.mk (Ideal.span (Set.range eqs))).comp
    (MvPolynomial.rename Sum.inr).toRingHom

private def projSet
    {K : Type*} [Field K] {σ τ ι : Type*}
    (eqs : ι → MvPolynomial (τ ⊕ σ) K) :
    Set (PrimeSpectrum (MvPolynomial σ K)) :=
  Set.range (PrimeSpectrum.comap (projHom eqs))

private lemma projSet_isConstructible
    {K : Type*} [Field K] {σ τ ι : Type*} [Finite σ] [Finite τ] [Finite ι]
    (eqs : ι → MvPolynomial (τ ⊕ σ) K) :
    IsConstructible (projSet eqs) := by
  apply PrimeSpectrum.isConstructible_range_comap
  let R := MvPolynomial σ K
  let e := (MvPolynomial.sumAlgEquiv K τ σ).symm
  have hrename : (MvPolynomial.rename (R := K) Sum.inr).toRingHom =
      e.toRingHom.comp (algebraMap R (MvPolynomial τ R)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e, algebraMap_eq]
      erw [sumAlgEquiv_symm_C_C]
    · intro x
      simp [e, algebraMap_eq]
      erw [sumAlgEquiv_symm_C_X]
  have hfp_alg : (algebraMap R (MvPolynomial τ R)).FinitePresentation := by
    rw [RingHom.finitePresentation_algebraMap]
    infer_instance
  have hfp_ren :
      (MvPolynomial.rename (R := K) (Sum.inr : σ → τ ⊕ σ)).toRingHom.FinitePresentation := by
    rw [hrename]
    exact (RingHom.FinitePresentation.of_bijective e.bijective).comp hfp_alg
  refine hfp_ren.comp_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact Submodule.fg_span (Set.finite_range eqs)

private lemma exists_zero_of_ne_top_span
    {F L : Type*} [Field F] [Field L] [IsAlgClosed L] [Algebra F L]
    {τ ι : Type*} [Finite τ]
    (eqs : ι → MvPolynomial τ F) (hne : Ideal.span (Set.range eqs) ≠ ⊤) :
    ∃ y : τ → L, ∀ j, MvPolynomial.aeval y (eqs j) = 0 := by
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨y, hyM⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal L hMmax
  refine ⟨y, fun j => ?_⟩
  have hjM : eqs j ∈ M := hJM (Ideal.subset_span (Set.mem_range_self j))
  rw [hyM, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hjM
  exact hjM

private lemma mem_projSet_iff
    {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]
    {σ τ ι : Type*} [Finite σ] [Finite τ]
    (eqs : ι → MvPolynomial (τ ⊕ σ) K) (x : σ → L) :
    (⟨MvPolynomial.vanishingIdeal K {x}, inferInstance⟩ :
        PrimeSpectrum (MvPolynomial σ K)) ∈ projSet eqs ↔
      ∃ y : τ → L, ∀ j, MvPolynomial.aeval (Sum.elim y x) (eqs j) = 0 := by
  classical
  let J := Ideal.span (Set.range eqs)
  let P_x : Ideal (MvPolynomial σ K) := MvPolynomial.vanishingIdeal K {x}
  let Px : PrimeSpectrum (MvPolynomial σ K) := ⟨P_x, inferInstance⟩
  change Px ∈ Set.range (PrimeSpectrum.comap (projHom eqs)) ↔ _
  constructor
  · rintro ⟨Q, hQ⟩
    by_contra! hno
    let R₀ := MvPolynomial σ K ⧸ P_x
    have hP_ker : P_x = RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom := by
      ext p
      simp [P_x]
    let toR₀ : MvPolynomial σ K →+* R₀ := Ideal.Quotient.mk P_x
    let inclR₀ : R₀ →+* L :=
      Ideal.Quotient.lift P_x (MvPolynomial.aeval (R := K) x).toRingHom (fun _ hp => by
        rwa [← RingHom.mem_ker, ← hP_ker])
    have hinclR₀ : Function.Injective inclR₀ := by
      rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
      intro z hz
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.mem_ker] at hz
      have hp : p ∈ P_x := by
        rw [hP_ker, RingHom.mem_ker]
        dsimp only [inclR₀] at hz
        rw [Ideal.Quotient.lift_mk] at hz
        exact hz
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
    let F := FractionRing R₀
    let ι_F : F →+* L := IsFractionRing.lift hinclR₀
    let E₀ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ R₀ :=
      (MvPolynomial.map toR₀).comp (MvPolynomial.sumAlgEquiv K τ σ).toRingHom
    let E : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ F :=
      (MvPolynomial.map (algebraMap R₀ F)).comp E₀
    have hE_eq (p : MvPolynomial (τ ⊕ σ) K) (y : τ → L) :
        MvPolynomial.eval₂ ι_F y (E p) = MvPolynomial.aeval (Sum.elim y x) p := by
      suffices h : (MvPolynomial.eval₂Hom ι_F y).comp E =
          (MvPolynomial.aeval (R := K) (Sum.elim y x)).toRingHom from
        DFunLike.congr_fun h p
      apply MvPolynomial.ringHom_ext
      · intro c
        dsimp only [E, E₀]
        simp only [RingHom.comp_apply, coe_eval₂Hom]
        erw [sumAlgEquiv_C_inl]
        rw [map_C, map_C, eval₂_C]
        dsimp only [ι_F]
        rw [IsFractionRing.lift_algebraMap]
        dsimp only [inclR₀, toR₀]
        rw [Ideal.Quotient.lift_mk]
        simp
      · rintro (t | s)
        · dsimp only [E, E₀]
          simp only [RingHom.comp_apply, coe_eval₂Hom]
          erw [sumAlgEquiv_X_inl]
          rw [map_X, map_X, eval₂_X]
          simp
        · dsimp only [E, E₀]
          simp only [RingHom.comp_apply, coe_eval₂Hom]
          erw [sumAlgEquiv_X_inr]
          rw [map_C, map_C, eval₂_C]
          dsimp only [ι_F]
          rw [IsFractionRing.lift_algebraMap]
          dsimp only [inclR₀, toR₀]
          rw [Ideal.Quotient.lift_mk]
          simp
    let JF : Ideal (MvPolynomial τ F) := Ideal.span (Set.range (E ∘ eqs))
    have hJF_top : JF = ⊤ := by
      by_contra hne
      obtain ⟨y, hy⟩ :=
        @exists_zero_of_ne_top_span (FractionRing R₀) L _ _ _ ι_F.toAlgebra τ ι _ (E ∘ eqs) hne
      obtain ⟨j, hj⟩ := hno y
      apply hj
      rw [← hE_eq (eqs j) y]
      exact hy j
    have h1 : (1 : MvPolynomial τ F) ∈ JF := hJF_top ▸ Submodule.mem_top
    dsimp only [JF] at h1
    rw [Finsupp.mem_ideal_span_range_iff_exists_finsupp] at h1
    rcases h1 with ⟨c, hc⟩
    let S : Finset F := c.support.biUnion fun j => (c j).support.image (c j).coeff
    obtain ⟨⟨b, hb_nzd⟩, hb⟩ :=
      IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R₀) S
    have hcoeff_int : ∀ j ∈ c.support, ∀ α ∈ (c j).support,
        IsLocalization.IsInteger R₀ (b • (c j).coeff α) := by
      intro j hj α hα
      exact hb _ (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hα⟩)
    let c' (j : ι) : MvPolynomial τ R₀ :=
      if hj : j ∈ c.support then
        ∑ α ∈ (c j).support, monomial α
          (if hα : α ∈ (c j).support then (hcoeff_int j hj α hα).choose else 0)
      else 0
    have hc'_map (j : ι) :
        MvPolynomial.map (algebraMap R₀ F) (c' j) = C (algebraMap R₀ F b) * c j := by
      by_cases hj : j ∈ c.support
      · ext α
        dsimp only [c']
        rw [dif_pos hj]
        simp only [map_sum, map_monomial, coeff_sum, coeff_monomial, coeff_C_mul]
        by_cases hα : α ∈ (c j).support
        · rw [Finset.sum_eq_single α]
          · simp only [↓reduceIte, dif_pos hα]
            have hspec := (hcoeff_int j hj α hα).choose_spec
            exact hspec.trans (Algebra.smul_def b ((c j).coeff α))
          · intro β _ hβα
            rw [if_neg hβα]
          · intro hbad
            exact absurd hα hbad
        · rw [Finset.sum_eq_zero]
          · have hc0 : (c j).coeff α = 0 := Finsupp.notMem_support_iff.mp hα
            simp [hc0]
          · intro β hβ
            have hβα : β ≠ α := fun h => hα (h ▸ hβ)
            rw [if_neg hβα]
      · have hcj : c j = 0 := Finsupp.notMem_support_iff.mp hj
        simp [c', hcj]
    have h_in_F : MvPolynomial.map (algebraMap R₀ F) (C b) =
        MvPolynomial.map (algebraMap R₀ F) (∑ j ∈ c.support, c' j * E₀ (eqs j)) := by
      rw [map_C, map_sum]
      calc C (algebraMap R₀ F b)
          = C (algebraMap R₀ F b) * (1 : MvPolynomial τ F) := by rw [mul_one]
        _ = C (algebraMap R₀ F b) * ∑ j ∈ c.support, c j * E (eqs j) := by
            congr 1
            simpa [Finsupp.sum, smul_eq_mul] using hc.symm
        _ = ∑ j ∈ c.support, (C (algebraMap R₀ F b) * c j) * E (eqs j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ∑ j ∈ c.support, MvPolynomial.map (algebraMap R₀ F) (c' j * E₀ (eqs j)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [map_mul, hc'_map j]
            rfl
    have h_in_R₀ : (C b : MvPolynomial τ R₀) = ∑ j ∈ c.support, c' j * E₀ (eqs j) :=
      MvPolynomial.map_injective _ (IsFractionRing.injective R₀ F) h_in_F
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective b
    have hC' : ∀ j : ι, ∃ Cj : MvPolynomial τ (MvPolynomial σ K), MvPolynomial.map toR₀ Cj = c' j :=
      fun j => MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective (c' j)
    choose C' hC'_spec using hC'
    let H (j : ι) : MvPolynomial (τ ⊕ σ) K := (MvPolynomial.sumAlgEquiv K τ σ).symm (C' j)
    let δ : MvPolynomial (τ ⊕ σ) K := MvPolynomial.rename Sum.inr d - ∑ j ∈ c.support, H j * eqs j
    have hδ_zero : MvPolynomial.map toR₀ (MvPolynomial.sumAlgEquiv K τ σ δ) = 0 := by
      have hren : MvPolynomial.sumAlgEquiv K τ σ (MvPolynomial.rename Sum.inr d) = C d := by
        have := congrArg (fun f => f d) (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := K) (S₁ := τ) (S₂ := σ))
        simpa [IsScalarTower.toAlgHom, algebraMap_eq] using this
      simp only [δ, map_sub, hren, map_sum, map_mul, H, AlgEquiv.apply_symm_apply, hC'_spec]
      have : ∀ j, MvPolynomial.map toR₀ (MvPolynomial.sumAlgEquiv K τ σ (eqs j)) = E₀ (eqs j) :=
        fun j => rfl
      simp_rw [this]
      rw [map_C, hd, h_in_R₀, sub_self]
    have hδ_coeffs : ∀ α, (MvPolynomial.sumAlgEquiv K τ σ δ).coeff α ∈ P_x := by
      intro α
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change toR₀ ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α) = 0
      rw [← MvPolynomial.coeff_map, hδ_zero, coeff_zero]
    have hδ_sum : δ = ∑ α ∈ (MvPolynomial.sumAlgEquiv K τ σ δ).support,
        MvPolynomial.rename Sum.inr ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α) *
          (MvPolynomial.sumAlgEquiv K τ σ).symm (monomial α 1) := by
      have has := MvPolynomial.as_sum (MvPolynomial.sumAlgEquiv K τ σ δ)
      have hsym := congrArg (MvPolynomial.sumAlgEquiv K τ σ).symm has
      rw [AlgEquiv.symm_apply_apply] at hsym
      conv_lhs => rw [hsym]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro α _
      have := congrArg (fun f => f ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α))
        (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := K) (S₁ := τ) (S₂ := σ))
      have heq : (MvPolynomial.sumAlgEquiv K τ σ) (MvPolynomial.rename Sum.inr
          ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α)) =
          C ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α) := by
        simpa [IsScalarTower.toAlgHom, algebraMap_eq] using this
      conv_lhs =>
        rw [← mul_one ((MvPolynomial.sumAlgEquiv K τ σ δ).coeff α), ← C_mul_monomial,
          map_mul, ← heq, AlgEquiv.symm_apply_apply]
    have hδ_in_Q : Ideal.Quotient.mk J δ ∈ Q.asIdeal := by
      rw [hδ_sum, map_sum]
      apply Ideal.sum_mem
      intro α _
      rw [map_mul]
      apply Ideal.mul_mem_right
      have hmemP : (MvPolynomial.sumAlgEquiv K τ σ δ).coeff α ∈ Px.asIdeal := hδ_coeffs α
      rw [← hQ] at hmemP
      exact hmemP
    have hsum_in_J : (∑ j ∈ c.support, H j * eqs j) ∈ J := by
      apply Ideal.sum_mem
      intro j _
      exact Ideal.mul_mem_left J (H j) (Ideal.subset_span (Set.mem_range_self j))
    have hsum_mk : Ideal.Quotient.mk J (∑ j ∈ c.support, H j * eqs j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hsum_in_J
    have hd_in_Q : projHom eqs d ∈ Q.asIdeal := by
      have : Ideal.Quotient.mk J δ =
          projHom eqs d - Ideal.Quotient.mk J (∑ j ∈ c.support, H j * eqs j) := by
        dsimp only [δ, projHom, J]
        rw [map_sub]
        rfl
      rw [this, hsum_mk, sub_zero] at hδ_in_Q
      exact hδ_in_Q
    have hd_in_Px : d ∈ Px.asIdeal := by
      rw [← hQ]
      exact hd_in_Q
    have hb_zero : b = 0 := by
      rw [← hd]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hd_in_Px
    have hnt : Nontrivial R₀ := Ideal.Quotient.nontrivial_iff.mpr (by
      intro htop
      have h1P : (1 : MvPolynomial σ K) ∈ P_x := htop ▸ Submodule.mem_top
      rw [hP_ker, RingHom.mem_ker, map_one] at h1P
      exact one_ne_zero h1P)
    exact (nonZeroDivisors.ne_zero hb_nzd) hb_zero
  · rintro ⟨y, hy⟩
    let φ : MvPolynomial (τ ⊕ σ) K →ₐ[K] L := MvPolynomial.aeval (Sum.elim y x)
    have hJ : ∀ p ∈ J, φ.toRingHom p = 0 := by
      intro p hp
      rw [← RingHom.mem_ker]
      refine (Ideal.span_le.mpr ?_) hp
      rintro _ ⟨j, rfl⟩
      exact hy j
    let φbar : (MvPolynomial (τ ⊕ σ) K ⧸ J) →+* L :=
      Ideal.Quotient.lift J φ.toRingHom hJ
    refine ⟨⟨RingHom.ker φbar, RingHom.ker_isPrime _⟩, ?_⟩
    ext p
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker, projHom,
      RingHom.comp_apply, Px, P_x, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    change φbar (Ideal.Quotient.mk J (MvPolynomial.rename Sum.inr p)) = 0 ↔ _
    dsimp only [φbar]
    rw [Ideal.Quotient.lift_mk]
    have hren : φ.toRingHom (MvPolynomial.rename Sum.inr p) = MvPolynomial.aeval x p := by
      change φ (MvPolynomial.rename Sum.inr p) = MvPolynomial.aeval x p
      dsimp only [φ]
      rw [aeval_rename]
      rfl
    rw [hren]

private noncomputable def rankEqs
    {K : Type*} [Field K] {a b c : ℕ} (r : ℕ) {σ : Type*}
    (target : Fin a → Fin b → Fin c → MvPolynomial ((((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)) ⊕ σ) K) :
    Fin a × Fin b × Fin c →
      MvPolynomial ((((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)) ⊕ σ) K :=
  fun p =>
    target p.1 p.2.1 p.2.2 -
      ∑ l : Fin r,
        MvPolynomial.X (.inl (.inl (.inl (l, p.1)))) *
        MvPolynomial.X (.inl (.inl (.inr (l, p.2.1)))) *
        MvPolynomial.X (.inl (.inr (l, p.2.2)))

private lemma mem_projSet_rankEqs_iff
    {K : Type*} [Field K] [Algebra K ℂ]
    {a b c r : ℕ} {σ : Type*} [Finite σ]
    (T : (σ → ℂ) → Tensor3 a b c)
    (T_poly : Fin a → Fin b → Fin c →
      MvPolynomial ((((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)) ⊕ σ) K)
    (hT_poly : ∀ (y : (((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)) → ℂ) (x : σ → ℂ)
      i j k, MvPolynomial.aeval (Sum.elim y x) (T_poly i j k) = T x i j k)
    (x : σ → ℂ) :
    (⟨MvPolynomial.vanishingIdeal K {x}, inferInstance⟩ :
        PrimeSpectrum (MvPolynomial σ K)) ∈ projSet (rankEqs r T_poly) ↔
      Decomp (T x) r := by
  rw [mem_projSet_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun l i => y (.inl (.inl (l, i))),
      fun l j => y (.inl (.inr (l, j))),
      fun l k => y (.inr (l, k)), ?_⟩
    intro i j k
    have h0 := hy (i, j, k)
    simp only [rankEqs, map_sub, map_sum, map_mul, aeval_X, Sum.elim_inl, hT_poly] at h0
    exact sub_eq_zero.mp h0
  · rintro ⟨u, v, w, hT⟩
    refine ⟨Sum.elim (Sum.elim (fun p => u p.1 p.2) (fun p => v p.1 p.2)) (fun p => w p.1 p.2), ?_⟩
    rintro ⟨i, j, k⟩
    simp only [rankEqs, map_sub, map_sum, map_mul, aeval_X, Sum.elim_inl, hT_poly]
    exact sub_eq_zero.mpr (hT i j k)

end OMA.P_mo_444412_R1_H1

section

open Topology

private lemma algClosure_rat_isAlgebraic :
    Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨p, hp0, hp⟩ := @Algebra.IsAlgebraic.isAlgebraic ℚ (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.isAlgebraic ℚ) z
  refine ⟨p, hp0, ?_⟩
  have hmap : algebraMap ℚ (AlgebraicClosure ℚ) =
      @algebraMap ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) :=
    RingHom.ext_rat _ _
  simpa only [Polynomial.aeval_def, hmap] using hp

private noncomputable def algClosureToComplex : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
  letI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := algClosure_rat_isAlgebraic
  IsAlgClosed.lift

private theorem solution_aux
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) [Algebra (AlgebraicClosure ℚ) ℂ]
    (hι : ∀ x, algebraMap (AlgebraicClosure ℚ) ℂ x = ι x) :
    OMA.R_mo_444412_R1.H1 := by
  classical
  intro a b c d e f X Y
  let σ := (Fin a × Fin b × Fin c) ⊕ (Fin d × Fin e × Fin f)
  let tA : (σ → ℂ) → OMA.S_mo_444412.Tensor3 a b c := fun z i j k => z (.inl (i, j, k))
  let tB : (σ → ℂ) → OMA.S_mo_444412.Tensor3 d e f := fun z i j k => z (.inr (i, j, k))
  let tAB : (σ → ℂ) → OMA.S_mo_444412.Tensor3 (a + d) (b + e) (c + f) :=
    fun z => OMA.S_mo_444412.dsum (tA z) (tB z)
  let polyA (r : ℕ) : Fin a → Fin b → Fin c →
      MvPolynomial ((((Fin r × Fin a) ⊕ (Fin r × Fin b)) ⊕ (Fin r × Fin c)) ⊕ σ) (AlgebraicClosure ℚ) :=
    fun i j k => MvPolynomial.X (.inr (.inl (i, j, k)))
  let polyB (r : ℕ) : Fin d → Fin e → Fin f →
      MvPolynomial ((((Fin r × Fin d) ⊕ (Fin r × Fin e)) ⊕ (Fin r × Fin f)) ⊕ σ) (AlgebraicClosure ℚ) :=
    fun i j k => MvPolynomial.X (.inr (.inr (i, j, k)))
  let polyAB (r : ℕ) : Fin (a + d) → Fin (b + e) → Fin (c + f) →
      MvPolynomial ((((Fin r × Fin (a + d)) ⊕ (Fin r × Fin (b + e))) ⊕ (Fin r × Fin (c + f))) ⊕ σ) (AlgebraicClosure ℚ) :=
    fun i j k =>
      Fin.addCases
        (fun i₁ => Fin.addCases
          (fun j₁ => Fin.addCases (fun k₁ => MvPolynomial.X (.inr (.inl (i₁, j₁, k₁)))) (fun _ => 0) k)
          (fun _ => 0) j)
        (fun i₂ => Fin.addCases (fun _ => 0)
          (fun j₂ => Fin.addCases (fun _ => 0) (fun k₂ => MvPolynomial.X (.inr (.inr (i₂, j₂, k₂)))) k) j) i
  have hA_eval (r : ℕ) (y : _ → ℂ) (x : σ → ℂ) i j k :
      MvPolynomial.aeval (Sum.elim y x) (polyA r i j k) = tA x i j k := by
    simp [polyA, tA]
  have hB_eval (r : ℕ) (y : _ → ℂ) (x : σ → ℂ) i j k :
      MvPolynomial.aeval (Sum.elim y x) (polyB r i j k) = tB x i j k := by
    simp [polyB, tB]
  have hAB_eval (r : ℕ) (y : _ → ℂ) (x : σ → ℂ) i j k :
      MvPolynomial.aeval (Sum.elim y x) (polyAB r i j k) = tAB x i j k := by
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> cases k using Fin.addCases <;>
      simp [polyAB, tAB, tA, tB, OMA.S_mo_444412.dsum]
  let rX := OMA.S_mo_444412.rank X
  let rY := OMA.S_mo_444412.rank Y
  let rXY := OMA.S_mo_444412.rank (OMA.S_mo_444412.dsum X Y)
  let S_X := OMA.P_mo_444412_R1_H1.projSet (OMA.P_mo_444412_R1_H1.rankEqs rX (polyA rX))
  let S_Y := OMA.P_mo_444412_R1_H1.projSet (OMA.P_mo_444412_R1_H1.rankEqs rY (polyB rY))
  let S_XY := OMA.P_mo_444412_R1_H1.projSet (OMA.P_mo_444412_R1_H1.rankEqs rXY (polyAB rXY))
  let S_nX : Set (PrimeSpectrum (MvPolynomial σ (AlgebraicClosure ℚ))) :=
    if 0 < rX then (OMA.P_mo_444412_R1_H1.projSet (OMA.P_mo_444412_R1_H1.rankEqs (rX - 1) (polyA (rX - 1))))ᶜ else Set.univ
  let S_nY : Set (PrimeSpectrum (MvPolynomial σ (AlgebraicClosure ℚ))) :=
    if 0 < rY then (OMA.P_mo_444412_R1_H1.projSet (OMA.P_mo_444412_R1_H1.rankEqs (rY - 1) (polyB (rY - 1))))ᶜ else Set.univ
  let W := S_X ∩ S_Y ∩ S_XY ∩ S_nX ∩ S_nY
  have hW_constr : IsConstructible W := by
    refine ((((OMA.P_mo_444412_R1_H1.projSet_isConstructible _).inter
      (OMA.P_mo_444412_R1_H1.projSet_isConstructible _)).inter
      (OMA.P_mo_444412_R1_H1.projSet_isConstructible _)).inter ?_).inter ?_
    · dsimp only [S_nX]
      split_ifs
      · exact (OMA.P_mo_444412_R1_H1.projSet_isConstructible _).compl
      · exact IsConstructible.univ
    · dsimp only [S_nY]
      split_ifs
      · exact (OMA.P_mo_444412_R1_H1.projSet_isConstructible _).compl
      · exact IsConstructible.univ
  let x₀ : σ → ℂ := Sum.elim (fun p => X p.1 p.2.1 p.2.2) (fun p => Y p.1 p.2.1 p.2.2)
  have hx₀_A : tA x₀ = X := by ext i j k; rfl
  have hx₀_B : tB x₀ = Y := by ext i j k; rfl
  have hx₀_AB : tAB x₀ = OMA.S_mo_444412.dsum X Y := by simp [tAB, hx₀_A, hx₀_B]
  let Px₀ : PrimeSpectrum (MvPolynomial σ (AlgebraicClosure ℚ)) := ⟨MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ) {x₀}, inferInstance⟩
  have hW_ne : W.Nonempty := by
    refine ⟨Px₀, ?_⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tA (polyA rX) (hA_eval rX), hx₀_A,
        ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp]
    · rw [OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tB (polyB rY) (hB_eval rY), hx₀_B,
        ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp]
    · rw [OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tAB (polyAB rXY) (hAB_eval rXY), hx₀_AB,
        ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp]
    · dsimp only [S_nX]
      split_ifs with hrX
      · simp only [Set.mem_compl_iff]
        rw [OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tA (polyA (rX - 1)) (hA_eval (rX - 1)), hx₀_A,
          ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp]
        change ¬ rX ≤ rX - 1
        omega
      · trivial
    · dsimp only [S_nY]
      split_ifs with hrY
      · simp only [Set.mem_compl_iff]
        rw [OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tB (polyB (rY - 1)) (hB_eval (rY - 1)), hx₀_B,
          ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp]
        change ¬ rY ≤ rY - 1
        omega
      · trivial
  obtain ⟨a₀, ha₀W⟩ := OMA.P_mo_444412_R1_H1.exists_closedPoint_in_constructible hW_constr hW_ne
  let xa : σ → ℂ := ι ∘ a₀
  have hvan_eq : MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ) {xa} =
      MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ) {a₀} := by
    ext p
    simp only [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    have haeval : MvPolynomial.aeval (R := AlgebraicClosure ℚ) xa p =
        ι (MvPolynomial.aeval (R := AlgebraicClosure ℚ) a₀ p) := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [hι]
      | add p q hp hq => simp [hp, hq]
      | mul_X p s hp => simp [hp, xa]
    rw [haeval]
    exact (map_eq_zero_iff ι.toRingHom ι.injective).trans (by simp)
  have hPa_eq : (⟨MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ) {xa}, inferInstance⟩ :
      PrimeSpectrum (MvPolynomial σ (AlgebraicClosure ℚ))) =
      ⟨MvPolynomial.vanishingIdeal (AlgebraicClosure ℚ) {a₀}, inferInstance⟩ :=
    PrimeSpectrum.ext hvan_eq
  rw [← hPa_eq] at ha₀W
  let A : OMA.S_mo_444412.Tensor3 a b c := tA xa
  let B : OMA.S_mo_444412.Tensor3 d e f := tB xa
  have hisAlg (z : AlgebraicClosure ℚ) : IsAlgebraic ℚ (ι z) := by
    obtain ⟨p, hp0, hp⟩ := algClosure_rat_isAlgebraic.isAlgebraic z
    exact ⟨p, hp0, by simpa only [Polynomial.aeval_algHom_apply, map_zero] using congrArg ι hp⟩
  refine ⟨A, B, fun i j k => hisAlg _, fun i j k => hisAlg _, ?_, ?_, ?_⟩
  · have hle : OMA.S_mo_444412.rank A ≤ rX := by
      rw [OMA.P_mo_444412_R1_H1.rank_le_iff_decomp,
        ← OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tA (polyA rX) (hA_eval rX)]
      exact ha₀W.1.1.1.1
    have hge : rX ≤ OMA.S_mo_444412.rank A := by
      by_cases hrX : 0 < rX
      · have hn := ha₀W.1.2
        dsimp only [S_nX] at hn
        rw [if_pos hrX, Set.mem_compl_iff,
          OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tA (polyA (rX - 1)) (hA_eval (rX - 1)),
          ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp] at hn
        change ¬ OMA.S_mo_444412.rank A ≤ rX - 1 at hn
        omega
      · omega
    exact le_antisymm hle hge
  · have hle : OMA.S_mo_444412.rank B ≤ rY := by
      rw [OMA.P_mo_444412_R1_H1.rank_le_iff_decomp,
        ← OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tB (polyB rY) (hB_eval rY)]
      exact ha₀W.1.1.1.2
    have hge : rY ≤ OMA.S_mo_444412.rank B := by
      by_cases hrY : 0 < rY
      · have hn := ha₀W.2
        dsimp only [S_nY] at hn
        rw [if_pos hrY, Set.mem_compl_iff,
          OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tB (polyB (rY - 1)) (hB_eval (rY - 1)),
          ← OMA.P_mo_444412_R1_H1.rank_le_iff_decomp] at hn
        change ¬ OMA.S_mo_444412.rank B ≤ rY - 1 at hn
        omega
      · omega
    exact le_antisymm hle hge
  · rw [show OMA.S_mo_444412.dsum A B = tAB xa from rfl,
      OMA.P_mo_444412_R1_H1.rank_le_iff_decomp,
      ← OMA.P_mo_444412_R1_H1.mem_projSet_rankEqs_iff tAB (polyAB rXY) (hAB_eval rXY)]
    exact ha₀W.1.1.2

end

theorem OMA.solution : OMA.R_mo_444412_R1.H1 :=
  @solution_aux algClosureToComplex algClosureToComplex.toRingHom.toAlgebra (fun _ => rfl)
