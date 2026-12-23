import OMAStatements.S_mo_389735
import Mathlib

-- Problem: mo-389735
-- Upstream: https://mathoverflow.net/questions/389735
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_389735

open scoped Pointwise

private theorem finite_of_actions {S R X : Type*} [CommRing S] [CommRing R]
    [AddCommGroup X] [Module S X] [Module R X] [Module.Finite S X]
    (h : ∀ s : S, ∃ r : R, ∀ x : X, s • x = r • x) : Module.Finite R X := by
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := S) (M := X)
  let N := Submodule.span R (t : Set X)
  let P : Submodule S X :=
    { N.toAddSubmonoid with
      smul_mem' := fun s x hx => by
        obtain ⟨r, hr⟩ := h s
        rw [hr x]
        exact N.smul_mem r hx }
  have hP : (⊤ : Submodule S X) ≤ P := ht ▸ Submodule.span_le.mpr
    (fun x hx => Submodule.subset_span (R := R) hx)
  exact ⟨⟨t, top_unique (fun x hx => hP (Submodule.mem_top : x ∈ (⊤ : Submodule S X)))⟩⟩

/-- The total-degree truncation represents the series modulo a power of the variable ideal. -/
private theorem trunc_sub_mem {σ O : Type*} [Finite σ] [CommRing O]
    (n : ℕ) (s : MvPowerSeries σ O) :
    s - (s.truncTotal n : MvPolynomial σ O) ∈
      (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries σ O)) ^ n := by
  let I := MvPolynomial.idealOfVars σ O
  let J : Ideal (MvPowerSeries σ O) := Ideal.span (Set.range MvPowerSeries.X)
  let e := MvPowerSeries.toAdicCompletionAlgEquiv σ O
  have he : J.map e.toRingEquiv = I.map (algebraMap (MvPolynomial σ O) (AdicCompletion I (MvPolynomial σ O))) := by
    simp_rw [J, I, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    ext1 i
    simp [AdicCompletion.algebraMap_apply, ← MvPolynomial.coe_X, MvPowerSeries.toAdicCompletion_coe, e]
  change s - (s.truncTotal n : MvPolynomial σ O) ∈ J ^ n
  rw [← (J ^ n).comap_map_of_bijective e.toRingEquiv.toRingHom e.bijective,
    Ideal.mem_comap]
  change e (s - (s.truncTotal n : MvPolynomial σ O)) ∈ (J ^ n).map e.toRingEquiv
  rw [Ideal.map_pow, he, ← Ideal.map_pow]
  change e (s - (s.truncTotal n : MvPolynomial σ O)) ∈
    ((I ^ n).map (algebraMap (MvPolynomial σ O) (AdicCompletion I (MvPolynomial σ O)))).restrictScalars
      (MvPolynomial σ O)
  rw [← Ideal.smul_top_eq_map]
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (MvPolynomial.idealOfVars_fg σ O),
    LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero]
  change (MvPowerSeries.toAdicCompletion σ O s).val n =
    (MvPowerSeries.toAdicCompletion σ O (s.truncTotal n : MvPolynomial σ O)).val n
  rw [MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal, MvPowerSeries.toAdicCompletion_coe]
  rfl

/-- Maps into a separated ring agree if they agree on the variables and send them into the ideal. -/
private theorem hom_ext_of_vars {σ O T : Type*} [Finite σ] [CommRing O] [CommRing T]
    [Algebra O T] (K : Ideal T) [IsHausdorff K T]
    {f g : MvPowerSeries σ O →ₐ[O] T} (h : ∀ i, f (MvPowerSeries.X i) = g (MvPowerSeries.X i))
    (hf : ∀ i, f (MvPowerSeries.X i) ∈ K) : f = g := by
  let J : Ideal (MvPowerSeries σ O) := Ideal.span (Set.range MvPowerSeries.X)
  have map_le (u : MvPowerSeries σ O →ₐ[O] T) (hu : ∀ i, u (MvPowerSeries.X i) ∈ K) :
      ∀ n, (J ^ n).map u ≤ K ^ n := by
    intro n
    rw [Ideal.map_pow]
    apply Ideal.pow_right_mono
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hu i
  have hp := MvPolynomial.algHom_ext
    (f := f.comp (MvPolynomial.coeToMvPowerSeries.algHom O))
    (g := g.comp (MvPolynomial.coeToMvPowerSeries.algHom O))
    (fun i => by simpa using h i)
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' K
  intro n s
  have hcongr (u : MvPowerSeries σ O →ₐ[O] T) (hu : ∀ i, u (MvPowerSeries.X i) ∈ K) :
      Ideal.Quotient.mk (K ^ n) (u s) =
        Ideal.Quotient.mk (K ^ n) (u (s.truncTotal n : MvPolynomial σ O)) := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact map_le u hu n (Ideal.mem_map_of_mem u (trunc_sub_mem n s))
  rw [hcongr f hf, hcongr g (fun i => h i ▸ hf i)]
  exact congrArg (Ideal.Quotient.mk (K ^ n)) (DFunLike.congr_fun hp (s.truncTotal n))

/-- Evaluate a series by evaluating its polynomial truncations in the adic quotients. -/
private theorem exists_eval {σ O R : Type*} [Finite σ] [CommRing O] [CommRing R]
    [Algebra O R] (I : Ideal R) [IsAdicComplete I R] (a : σ → R)
    (ha : ∀ i, a i ∈ I) :
    ∃ f : MvPowerSeries σ O →ₐ[O] R, ∀ i, f (MvPowerSeries.X i) = a i := by
  let J := MvPolynomial.idealOfVars σ O
  let p : MvPolynomial σ O →ₐ[O] R := MvPolynomial.aeval a
  have hp : J.map p ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    change Ideal.span (Set.range MvPolynomial.X) ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [p] using ha i
  have hpPow (n : ℕ) : J ^ n ≤ (I ^ n).comap p := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hp n
  let f (n : ℕ) : MvPowerSeries σ O →ₐ[O] R ⧸ I ^ n :=
    (Ideal.quotientMapₐ (I ^ n) p (hpPow n)).comp
      ((MvPowerSeries.truncTotalAlgHom σ O n).restrictScalars O)
  have hf (n : ℕ) (s : MvPowerSeries σ O) : f n s =
      Ideal.Quotient.mk (I ^ n) (p (s.truncTotal n)) := rfl
  have hcompat : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right hmn)).comp (f n) = f m := by
    intro m n hmn
    ext1 s
    rw [AlgHom.comp_apply, hf, hf]
    change Ideal.Quotient.mk (I ^ m) (p (s.truncTotal n)) =
      Ideal.Quotient.mk (I ^ m) (p (s.truncTotal m))
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    exact hpPow m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hmn le_rfl s)
  refine ⟨IsAdicComplete.liftAlgHom I f hcompat, fun i => ?_⟩
  have hpoly (n : ℕ) (q : MvPolynomial σ O) : f n q = Ideal.Quotient.mk (I ^ n) (p q) := by
    change Ideal.quotientMapₐ (I ^ n) p (hpPow n)
      (MvPowerSeries.truncTotalAlgHom σ O n q) = _
    rw [show MvPowerSeries.truncTotalAlgHom σ O n q = Ideal.Quotient.mk (J ^ n) q from
      (MvPowerSeries.truncTotalAlgHom σ O n).commutes q]
    rfl
  suffices hh : (fun i => IsAdicComplete.liftAlgHom I f hcompat (MvPowerSeries.X i)) = a
  · exact congrFun hh i
  apply IsHausdorff.funext' I
  intro n j
  rw [IsAdicComplete.mk_liftAlgHom, ← MvPolynomial.coe_X, hpoly]
  simp [p]

end OMA.Aux_mo_389735

open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_389735.main := by
  intro O _ _ _ _ R _ _ _ _ _ _ g X _ _ _ _ _ _ hfinite h
  let S := MvPowerSeries (Fin g) O
  let m := IsLocalRing.maximalIdeal R
  let : Module.Finite S X := hfinite
  refine ⟨OMA.Aux_mo_389735.finite_of_actions h, ?_⟩
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨(Algebra.ofId O R).comp
      { toRingHom := MvPowerSeries.constantCoeff
        commutes' := fun a => MvPowerSeries.constantCoeff_C a },
      fun _ _ => Subsingleton.elim _ _⟩
  choose a ha using fun i : Fin g => h (MvPowerSeries.X i)
  have ham (i : Fin g) : a i ∈ m := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hi : MvPowerSeries.X i (R := O) ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
      exact not_isUnit_zero
    apply Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator S X) hi)
    symm
    apply top_unique
    intro x _
    refine (Submodule.mem_smul_pointwise_iff_exists x _ _).mpr ⟨(↑u⁻¹ : R) • x, trivial, ?_⟩
    rw [ha, ← hu, smul_smul, Units.mul_inv, one_smul]
  obtain ⟨ι, hι⟩ := OMA.Aux_mo_389735.exists_eval (O := O) m a ham
  let ract : R →ₐ[O] Module.End O X := Algebra.lsmul O O X
  let sact : S →ₐ[O] Module.End O X := Algebra.lsmul O O X
  let f : S →ₐ[O] ract.range := sact.codRestrict ract.range (fun s => by
    obtain ⟨r, hr⟩ := h s
    exact (ract.mem_range).mpr ⟨r, LinearMap.ext (fun x => (hr x).symm)⟩)
  -- Compare the two actions in the quotient of R by the annihilator of X.
  let K := RingHom.ker ract.rangeRestrict
  let e : (R ⧸ K) ≃ₐ[O] ract.range :=
    Ideal.quotientKerAlgEquivOfSurjective ract.rangeRestrict_surjective
  let q : R →ₐ[O] R ⧸ K := Ideal.Quotient.mkₐ O K
  let H : S →ₐ[O] R ⧸ K := e.symm.toAlgHom.comp f
  have hqe (r : R) : e (q r) = ract.rangeRestrict r := rfl
  have hx (i : Fin g) : (q.comp ι) (MvPowerSeries.X i) = H (MvPowerSeries.X i) := by
    apply e.injective
    simp only [AlgHom.comp_apply, hι, hqe, H, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
    exact Subtype.ext (LinearMap.ext (fun x => (ha i x).symm))
  let L := m.map q
  let : IsHausdorff L (R ⧸ K) := IsHausdorff.map_algebraMap_iff.mpr inferInstance
  have hmaps : q.comp ι = H :=
    OMA.Aux_mo_389735.hom_ext_of_vars L hx (fun i => by
      rw [AlgHom.comp_apply, hι]
      exact Ideal.mem_map_of_mem q (ham i))
  refine ⟨ι, fun s x => ?_⟩
  have hs : ract.rangeRestrict (ι s) = f s := by
    rw [← hqe, ← AlgHom.comp_apply, hmaps]
    exact e.apply_symm_apply (f s)
  exact (LinearMap.congr_fun (congrArg Subtype.val hs) x).symm
