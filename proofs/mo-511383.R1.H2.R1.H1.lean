import OMAReductions.R_mo_511383_R1_H2_R1

open scoped TensorProduct BigOperators

section CommHopfTools

/-- Helper: every `ℂ`-subalgebra of `G → ℂ` (for finite `G`) is closed under pointwise complex
conjugation, because it is spanned by the indicator functions of its level-set equivalence
classes. -/
private lemma subalgebra_pi_star_mem {G : Type} [Fintype G] [DecidableEq G]
    (A : Subalgebra ℂ (G → ℂ)) {f : G → ℂ} (hf : f ∈ A) :
    (fun g => star (f g)) ∈ A := by
  classical
  -- Equivalence relation: two points agree on every function in `A`.
  let rel : G → G → Prop := fun g h => ∀ u ∈ A, u g = u h
  -- For any `g : G`, the indicator function of `{h | rel g h}` lies in `A`.
  have hind_mem : ∀ g : G, (fun h : G => if rel g h then (1 : ℂ) else 0) ∈ A := by
    intro g
    let S : Finset G := Finset.univ.filter (fun h => ¬ rel g h)
    have hsep : ∀ h ∈ S, ∃ u : G → ℂ, u ∈ A ∧ u g = 1 ∧ u h = 0 := by
      intro h hh
      have hnr : ¬ rel g h := (Finset.mem_filter.mp hh).2
      dsimp only [rel] at hnr
      push_neg at hnr
      obtain ⟨v, hvA, hne⟩ := hnr
      let c : ℂ := v g - v h
      have hc : c ≠ 0 := sub_ne_zero.mpr hne
      let u : G → ℂ := c⁻¹ • (v - algebraMap ℂ (G → ℂ) (v h))
      refine ⟨u, ?_, ?_, ?_⟩
      · exact A.smul_mem (A.sub_mem hvA (A.algebraMap_mem (v h))) c⁻¹
      · show c⁻¹ * (v g - v h) = 1
        exact inv_mul_cancel₀ hc
      · show c⁻¹ * (v h - v h) = 0
        simp
    choose u huA hug huh using fun h : {x // x ∈ S} => hsep h.1 h.2
    let q : G → ℂ := ∏ h : {x // x ∈ S}, u h
    have hqA : q ∈ A := A.prod_mem fun h _ => huA h
    have hq_eq : q = fun k : G => if rel g k then (1 : ℂ) else 0 := by
      funext k
      simp only [q, Finset.prod_apply]
      by_cases hr : rel g k
      · rw [if_pos hr]
        apply Finset.prod_eq_one
        intro h _
        rw [← hr (u h) (huA h), hug h]
      · rw [if_neg hr]
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hr⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨k, hkS⟩) (huh ⟨k, hkS⟩)
    rwa [← hq_eq]
  -- Pick a representative indicator for each equivalence class and show `f` is a `ℂ`-linear combo.
  let ind : G → (G → ℂ) := fun g k => if rel g k then (1 : ℂ) else 0
  let cardC : G → ℕ := fun g => (Finset.univ.filter (fun k => rel g k)).card
  have hrepr : ∀ k : G,
      (∑ g : G, ((star (f g)) / (cardC g : ℂ)) • ind g) k = star (f k) := by
    intro k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ind]
    have hsum : ∑ g : G, star (f g) / (cardC g : ℂ) * (if rel g k then (1 : ℂ) else 0) =
        ∑ g ∈ Finset.univ.filter (fun g => rel k g), star (f k) / (cardC k : ℂ) := by
      calc
        ∑ g : G, star (f g) / (cardC g : ℂ) * (if rel g k then (1 : ℂ) else 0)
            = ∑ g : G, if rel g k then star (f g) / (cardC g : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases h : rel g k <;> simp [h]
        _ = ∑ g ∈ Finset.univ.filter (fun g => rel g k), star (f g) / (cardC g : ℂ) := by
              rw [Finset.sum_filter]
        _ = ∑ g ∈ Finset.univ.filter (fun g => rel k g), star (f k) / (cardC k : ℂ) := by
              have hfilt : Finset.univ.filter (fun g => rel g k) =
                  Finset.univ.filter (fun g => rel k g) := by
                ext g
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩
              rw [hfilt]
              refine Finset.sum_congr rfl fun g hg => ?_
              have hkg : rel k g := (Finset.mem_filter.mp hg).2
              have hfg : f g = f k := (hkg f hf).symm
              have hcg : cardC g = cardC k := by
                dsimp only [cardC]
                congr 1
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun hgx u hu => (hkg u hu).trans (hgx u hu),
                  fun hkx u hu => (hkg u hu).symm.trans (hkx u hu)⟩
              rw [hfg, hcg]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hne : (cardC k : ℂ) ≠ 0 := by
      have hpos : 0 < cardC k := Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun _ _ => rfl⟩⟩
      exact_mod_cast hpos.ne'
    change (cardC k : ℂ) * (star (f k) / (cardC k : ℂ)) = star (f k)
    field_simp [hne]
  have hmem : (∑ g : G, (star (f g) / (cardC g : ℂ)) • ind g) ∈ A :=
    A.sum_mem fun g _ => A.smul_mem (hind_mem g) _
  have heq : (∑ g : G, (star (f g) / (cardC g : ℂ)) • ind g) = fun k => star (f k) := by
    funext k
    exact hrepr k
  rwa [← heq]

/-- For a finite-dimensional commutative semisimple `ℂ`-algebra `H`, the evaluation map
`H →ₐ[ℂ] ((H →ₐ[ℂ] ℂ) → ℂ)` is a `ℂ`-algebra equivalence, and `H →ₐ[ℂ] ℂ` is finite. -/
private lemma evalEquivPi (H : Type) [CommRing H] [Algebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    ∃ (_ : Fintype (H →ₐ[ℂ] ℂ)) (ev : H ≃ₐ[ℂ] ((H →ₐ[ℂ] ℂ) → ℂ)),
      ∀ (a : H) (g : H →ₐ[ℂ] ℂ), ev a g = g a := by
  classical
  -- Maximal ideals of `H` are finite (since `H` is Artinian).
  have : IsArtinianRing H := IsArtinianRing.of_finite ℂ H
  let MSet : Set (Ideal H) := {m | m.IsMaximal}
  have hMfin : MSet.Finite := by
    haveI : Finite (MaximalSpectrum H) := inferInstance
    have : MSet = Set.range (MaximalSpectrum.asIdeal (R := H)) := by
      ext m
      exact ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.isMaximal⟩
    rw [this]
    exact Set.finite_range _
  let M : Finset (Ideal H) := hMfin.toFinset
  have hMmem : ∀ m : Ideal H, m ∈ M ↔ m.IsMaximal := fun m => hMfin.mem_toFinset
  -- Each quotient `H ⧸ m` is isomorphic to `ℂ` as a `ℂ`-algebra.
  have hquot_equiv : ∀ m ∈ M, Nonempty ((H ⧸ m) ≃ₐ[ℂ] ℂ) := by
    intro m hm
    have : m.IsMaximal := (hMmem m).mp hm
    letI : Field (H ⧸ m) := Ideal.Quotient.field m
    have : FiniteDimensional ℂ (H ⧸ m) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ ℂ m).toLinearMap (Ideal.Quotient.mk_surjective)
    have hbij : Function.Bijective (algebraMap ℂ (H ⧸ m)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ (H ⧸ m)) hbij).symm⟩
  -- Build a `ℂ`-algebra hom `H →ₐ[ℂ] (∀ m : M, H ⧸ m.1)` via quotient maps.
  let π : H →ₐ[ℂ] (∀ m : {x // x ∈ M}, H ⧸ m.1) :=
    AlgHom.pi fun m => Ideal.Quotient.mkₐ ℂ m.1
  -- `π` is injective because `⋂ m ∈ M, m = Ring.jacobson H = ⊥`.
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxjac : x ∈ Ring.jacobson H := by
      rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
      intro m hm
      have hmM : (m : Ideal H) ∈ M := (hMmem m).mpr (Ideal.isMaximal_def.mpr hm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx ⟨m, hmM⟩)
    have hbot : Ring.jacobson H = ⊥ := IsSemisimpleRing.jacobson_eq_bot H
    rwa [hbot, Ideal.mem_bot] at hxjac
  -- `π` is surjective by the Chinese Remainder Theorem.
  have hπ_surj : Function.Surjective π := by
    intro y
    have hpw : Pairwise (Function.onFun IsCoprime (fun m : {x // x ∈ M} => m.1)) := by
      intro a b hab
      have ha : a.1.IsMaximal := (hMmem a.1).mp a.2
      have hb : b.1.IsMaximal := (hMmem b.1).mp b.2
      exact Ideal.isCoprime_iff_sup_eq.mpr (ha.coprime_of_ne hb (fun h => hab (Subtype.ext h)))
    let hcrt := Ideal.quotientInfRingEquivPiQuotient (fun m : {x // x ∈ M} => m.1) hpw
    obtain ⟨q, hq⟩ := hcrt.surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨x, ?_⟩
    funext m
    have h := congrFun hq m
    simp only [hcrt, Ideal.quotientInfRingEquivPiQuotient, RingEquiv.ofBijective_apply,
      Ideal.quotientInfToPiQuotient_mk] at h
    exact h
  -- Convert `∀ m : M, H ⧸ m.1` to `M → ℂ` and identify `M ≃ (H →ₐ[ℂ] ℂ)`.
  let eM : ∀ m : {x // x ∈ M}, (H ⧸ m.1) ≃ₐ[ℂ] ℂ :=
    fun m => Classical.choice (hquot_equiv m.1 m.2)
  let ePi : H ≃ₐ[ℂ] ({x // x ∈ M} → ℂ) :=
    (AlgEquiv.ofBijective π ⟨hπ_inj, hπ_surj⟩).trans
      (AlgEquiv.piCongrRight fun m => eM m)
  -- Every `χ : H →ₐ[ℂ] ℂ` corresponds uniquely to its kernel `RingHom.ker χ ∈ M`.
  let φ_to : {x // x ∈ M} → (H →ₐ[ℂ] ℂ) := fun m =>
    (eM m).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m.1)
  have hφ_bij : Function.Bijective φ_to := by
    constructor
    · intro a b hab
      apply Subtype.ext
      have hker : ∀ m : {x // x ∈ M}, RingHom.ker (φ_to m).toRingHom = m.1 := by
        intro m
        ext x
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φ_to,
          AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_eq_zero_iff _ (eM m).injective]
        exact Ideal.Quotient.eq_zero_iff_mem
      rw [← hker a, ← hker b, hab]
    · intro χ
      have hsurj : Function.Surjective χ := fun r => ⟨algebraMap ℂ H r, χ.commutes r⟩
      have hmax : (RingHom.ker χ.toRingHom).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective χ.toRingHom hsurj
      let m : {x // x ∈ M} := ⟨RingHom.ker χ.toRingHom, (hMmem _).mpr hmax⟩
      refine ⟨m, ?_⟩
      ext x
      have hker_eq : (φ_to m) (x - algebraMap ℂ H (χ x)) = 0 := by
        change (eM m) (Ideal.Quotient.mk m.1 (x - algebraMap ℂ H (χ x))) = 0
        have : x - algebraMap ℂ H (χ x) ∈ m.1 := by
          change χ (x - algebraMap ℂ H (χ x)) = 0
          simp
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this, map_zero]
      rw [map_sub, AlgHom.commutes] at hker_eq
      exact sub_eq_zero.mp hker_eq
  let eIdx : {x // x ∈ M} ≃ (H →ₐ[ℂ] ℂ) := Equiv.ofBijective φ_to hφ_bij
  letI : Fintype (H →ₐ[ℂ] ℂ) := Fintype.ofEquiv {x // x ∈ M} eIdx
  let ev : H ≃ₐ[ℂ] ((H →ₐ[ℂ] ℂ) → ℂ) := ePi.trans (AlgEquiv.piCongrLeft' ℂ (fun _ => ℂ) eIdx)
  refine ⟨inferInstance, ev, ?_⟩
  intro a g
  obtain ⟨m, rfl⟩ := hφ_bij.2 g
  change ev a (eIdx m) = φ_to m a
  simp only [ev, ePi, AlgEquiv.trans_apply, AlgEquiv.piCongrLeft'_apply]
  simp only [Equiv.piCongrLeft', Equiv.coe_fn_mk, Equiv.symm_apply_apply,
    AlgEquiv.piCongrRight_apply, π, φ_to]
  exact congrArg (eM m) rfl

end CommHopfTools

theorem OMA.solution : OMA.R_mo_511383_R1_H2_R1.H1 := by
  intro H _ _ _ _ hcomm _ φ hφ hI L K _ _ x hx hz
  classical
  letI : CommRing H := { ‹Ring H› with mul_comm := hcomm }
  obtain ⟨instFin, ev, hev_apply⟩ := evalEquivPi H
  letI : Fintype (H →ₐ[ℂ] ℂ) := instFin
  -- Define the convolution product and inverse on `G := H →ₐ[ℂ] ℂ`.
  let G := H →ₐ[ℂ] ℂ
  let mulG : G → G → G := fun χ ψ =>
    { toFun := fun a =>
        LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap ψ.toLinearMap (Coalgebra.comul a))
      map_one' := by
        rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
        simp [LinearMap.mul'_apply, mul_comm]
      map_mul' := fun a b => by
        rw [Bialgebra.comul_mul]
        have hmul : ∀ t₁ t₂ : H ⊗[ℂ] H,
            LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap ψ.toLinearMap (t₁ * t₂)) =
            LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap ψ.toLinearMap t₁) *
            LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap ψ.toLinearMap t₂) := by
          intro t₁ t₂
          refine TensorProduct.induction_on t₁ (by simp) (fun a₁ b₁ => ?_) (fun u v hu hv => ?_)
          · refine TensorProduct.induction_on t₂ (by simp) (fun a₂ b₂ => ?_) (fun u v hu hv => ?_)
            · simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
              ring
            · rw [mul_add, map_add, map_add, map_add, map_add, mul_add, hu, hv]
          · rw [add_mul, map_add, map_add, map_add, map_add, add_mul, hu, hv]
        exact hmul _ _
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
          Algebra.TensorProduct.one_def]
        simp [LinearMap.mul'_apply, mul_comm] }
  let counitG : G :=
    { toFun := fun a => Coalgebra.counit (R := ℂ) a
      map_one' := Bialgebra.counit_one
      map_mul' := fun a b => Bialgebra.counit_mul a b
      map_zero' := map_zero _
      map_add' := fun a b => map_add _ a b
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.counit_one]
        simp }
  let invG : G → G := fun ψ =>
    { toFun := fun a => ψ (HopfAlgebra.antipode ℂ a)
      map_one' := by simp [HopfAlgebra.antipode_one]
      map_mul' := fun a b => by
        rw [HopfAlgebra.antipode_mul_distrib, map_mul, mul_comm]
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
        simp }
  have hmul_counit_left : ∀ χ : G, mulG counitG χ = χ := by
    intro χ
    ext a
    change LinearMap.mul' ℂ ℂ (TensorProduct.map (Coalgebra.counit (R := ℂ)) χ.toLinearMap
      (Coalgebra.comul a)) = χ a
    have hstep : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map (Coalgebra.counit (R := ℂ) (A := H)) χ.toLinearMap) =
        χ.toLinearMap.comp ((TensorProduct.lid ℂ H).toLinearMap.comp
          (LinearMap.rTensor H (Coalgebra.counit (R := ℂ) (A := H)))) := by
      apply TensorProduct.ext'
      intro u v
      simp [LinearMap.mul'_apply, mul_comm]
    have := LinearMap.congr_fun hstep (Coalgebra.comul (R := ℂ) a)
    simpa [Coalgebra.rTensor_counit_comul] using this
  have hmul_counit_right : ∀ χ : G, mulG χ counitG = χ := by
    intro χ
    ext a
    change LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap (Coalgebra.counit (R := ℂ))
      (Coalgebra.comul a)) = χ a
    have hstep : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map χ.toLinearMap (Coalgebra.counit (R := ℂ) (A := H))) =
        χ.toLinearMap.comp ((TensorProduct.rid ℂ H).toLinearMap.comp
          (LinearMap.lTensor H (Coalgebra.counit (R := ℂ) (A := H)))) := by
      apply TensorProduct.ext'
      intro u v
      simp [LinearMap.mul'_apply, mul_comm]
    have := LinearMap.congr_fun hstep (Coalgebra.comul (R := ℂ) a)
    simpa [Coalgebra.lTensor_counit_comul] using this
  have hmul_inv_left : ∀ χ : G, mulG (invG χ) χ = counitG := by
    intro χ
    ext a
    change LinearMap.mul' ℂ ℂ (TensorProduct.map
      (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ)) χ.toLinearMap
      (Coalgebra.comul a)) = Coalgebra.counit a
    have hstep : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ)) χ.toLinearMap) =
        χ.toLinearMap.comp ((LinearMap.mul' ℂ H).comp
          (LinearMap.rTensor H (HopfAlgebra.antipode ℂ))) := by
      apply TensorProduct.ext'
      intro u v
      simp [LinearMap.mul'_apply, map_mul]
    have := LinearMap.congr_fun hstep (Coalgebra.comul (R := ℂ) a)
    change ((LinearMap.mul' ℂ ℂ).comp
      (TensorProduct.map (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ)) χ.toLinearMap))
      (Coalgebra.comul (R := ℂ) a) = Coalgebra.counit (R := ℂ) a
    rw [this, LinearMap.comp_apply, LinearMap.comp_apply,
      HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) a,
      Algebra.algebraMap_eq_smul_one]
    simp [map_smul]
  have hmul_inv_right : ∀ χ : G, mulG χ (invG χ) = counitG := by
    intro χ
    ext a
    change LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap
      (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ)) (Coalgebra.comul a)) = Coalgebra.counit a
    have hstep : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map χ.toLinearMap (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ))) =
        χ.toLinearMap.comp ((LinearMap.mul' ℂ H).comp
          (LinearMap.lTensor H (HopfAlgebra.antipode ℂ))) := by
      apply TensorProduct.ext'
      intro u v
      simp [LinearMap.mul'_apply, map_mul]
    have := LinearMap.congr_fun hstep (Coalgebra.comul (R := ℂ) a)
    change ((LinearMap.mul' ℂ ℂ).comp
      (TensorProduct.map χ.toLinearMap (χ.toLinearMap.comp (HopfAlgebra.antipode ℂ))))
      (Coalgebra.comul (R := ℂ) a) = Coalgebra.counit (R := ℂ) a
    rw [this, LinearMap.comp_apply, LinearMap.comp_apply,
      HopfAlgebra.mul_antipode_lTensor_comul_apply (R := ℂ) a,
      Algebra.algebraMap_eq_smul_one]
    simp [map_smul]
  have hmul_assoc : ∀ a b c : G, mulG (mulG a b) c = mulG a (mulG b c) := by
    intro a b c
    ext z
    let tri : H ⊗[ℂ] (H ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
      (LinearMap.mul' ℂ ℂ).comp (TensorProduct.map a.toLinearMap
        ((LinearMap.mul' ℂ ℂ).comp (TensorProduct.map b.toLinearMap c.toLinearMap)))
    have hL : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map (mulG a b).toLinearMap c.toLinearMap) =
        tri.comp ((TensorProduct.assoc ℂ H H H).toLinearMap.comp
          (LinearMap.rTensor H (Coalgebra.comul (R := ℂ)))) := by
      apply TensorProduct.ext'
      intro u v
      change (LinearMap.mul' ℂ ℂ (TensorProduct.map a.toLinearMap b.toLinearMap
          (Coalgebra.comul (R := ℂ) u))) * c v =
        tri (TensorProduct.assoc ℂ H H H (Coalgebra.comul (R := ℂ) u ⊗ₜ[ℂ] v))
      refine TensorProduct.induction_on (Coalgebra.comul (R := ℂ) u) (by simp)
        (fun x y => by simp [tri, LinearMap.mul'_apply, mul_assoc])
        (fun s t hs ht => by simp [TensorProduct.add_tmul, add_mul, map_add, hs, ht])
    have hR : (LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map a.toLinearMap (mulG b c).toLinearMap) =
        tri.comp (LinearMap.lTensor H (Coalgebra.comul (R := ℂ))) := by
      apply TensorProduct.ext'
      intro u v
      change a u * LinearMap.mul' ℂ ℂ (TensorProduct.map b.toLinearMap c.toLinearMap
          (Coalgebra.comul (R := ℂ) v)) =
        tri (u ⊗ₜ[ℂ] Coalgebra.comul (R := ℂ) v)
      rfl
    change ((LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map (mulG a b).toLinearMap c.toLinearMap)) (Coalgebra.comul (R := ℂ) z) =
      ((LinearMap.mul' ℂ ℂ).comp
        (TensorProduct.map a.toLinearMap (mulG b c).toLinearMap)) (Coalgebra.comul (R := ℂ) z)
    rw [hL, hR]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    congr 1
    exact Coalgebra.coassoc_apply (R := ℂ) z
  -- Primitive idempotents `e g := ev.symm (Pi.single g 1)` satisfy `g' (e g) = δ_{g', g}`.
  let e : G → H := fun g => ev.symm (Pi.single g 1)
  have he_eval : ∀ g h : G, ev (e g) h = Pi.single (M := fun _ => ℂ) g (1 : ℂ) h := fun g h => by
    simp [e]
  -- Using `IsLeftIntegral φ`, show `φ (e g)` is independent of `g : G`.
  have hφ_eq : ∀ g₁ g₂ : G, φ (e g₁) = φ (e g₂) := by
    intro g₁ g₂
    have hact : ∀ (χ : G) (a : H),
        ∑ h : G, (mulG χ h) a * φ (e h) = φ a := by
      intro χ a
      have hI' := hI a
      have hχ := congrArg (fun z : H => ev z χ) hI'
      have hrhs : ev (φ a • (1 : H)) χ = φ a := by simp
      rw [hrhs] at hχ
      -- Expand `φ` in the dual basis `{e h}`.
      have hφ_expand : ∀ t : H, φ t = ∑ h : G, ev t h * φ (e h) := by
        intro t
        have ht : t = ∑ h : G, ev t h • e h := by
          apply ev.injective
          funext k
          simp [e, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [ht]
        simp [map_sum, map_smul]
      have hcomp : ∀ u : H ⊗[ℂ] H,
          ev (TensorProduct.rid ℂ H (LinearMap.lTensor H φ u)) χ =
          ∑ h : G, LinearMap.mul' ℂ ℂ (TensorProduct.map χ.toLinearMap h.toLinearMap u) * φ (e h) := by
        intro u
        refine TensorProduct.induction_on u (by simp) (fun a₁ a₂ => ?_) (fun u₁ u₂ hu₁ hu₂ => ?_)
        · simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, Pi.smul_apply,
            smul_eq_mul, TensorProduct.map_tmul, LinearMap.mul'_apply]
          rw [hφ_expand a₂, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [hev_apply, AlgHom.toLinearMap_apply]
          ring
        · rw [map_add, map_add, map_add, Pi.add_apply, hu₁, hu₂, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [map_add, map_add]
          ring
      rw [hcomp] at hχ
      exact hχ
    -- Pick `χ := mulG g₁ (invG g₂)` so `mulG χ g₂ = g₁`.
    let χ : G := mulG g₁ (invG g₂)
    have hmul_eq : ∀ h : G, mulG χ h = g₁ ↔ h = g₂ := by
      intro h
      constructor
      · intro hh
        have h1 : mulG (invG g₁) (mulG χ h) = mulG (invG g₁) g₁ := by rw [hh]
        rw [hmul_inv_left] at h1
        change mulG (invG g₁) (mulG (mulG g₁ (invG g₂)) h) = counitG at h1
        rw [← hmul_assoc, ← hmul_assoc, hmul_inv_left, hmul_counit_left] at h1
        have h2 : mulG g₂ (mulG (invG g₂) h) = mulG g₂ counitG := by rw [h1]
        rwa [← hmul_assoc, hmul_inv_right, hmul_counit_left, hmul_counit_right] at h2
      · rintro rfl
        show mulG (mulG g₁ (invG h)) h = g₁
        rw [hmul_assoc, hmul_inv_left, hmul_counit_right]
    have hsum := hact χ (e g₁)
    rw [Finset.sum_eq_single g₂] at hsum
    · have : (mulG χ g₂) (e g₁) = 1 := by
        rw [(hmul_eq g₂).mpr rfl, ← hev_apply]
        simpa using he_eval g₁ g₁
      rw [this, one_mul] at hsum
      exact hsum.symm
    · intro h _ hh
      have hne : mulG χ h ≠ g₁ := fun heq => hh ((hmul_eq h).mp heq)
      have hzero : (mulG χ h) (e g₁) = 0 := by
        rw [← hev_apply, he_eval]
        exact Pi.single_eq_of_ne hne 1
      rw [hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ g₂) h
  -- Let `c := φ (e counitG)`. Then `c ≠ 0` and `φ a = c * ∑ g : G, ev a g`.
  let c : ℂ := φ (e counitG)
  have hφ_formula : ∀ a : H, φ a = c * ∑ g : G, ev a g := by
    intro a
    have ha : a = ∑ g : G, ev a g • e g := by
      apply ev.injective
      funext k
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, smul_eq_mul, hφ_eq g counitG, mul_comm]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hφ
    ext a
    rw [hφ_formula a, hc0, zero_mul]
    rfl
  -- Both `L.map ev` and `K.map ev` are closed under pointwise `star`.
  let yFun : G → ℂ := fun g => star (ev x g)
  have hy_mem : yFun ∈ (L.map ev.toAlgHom).toSubmodule ⊔ (K.map ev.toAlgHom).toSubmodule := by
    have hx' : ev x ∈ (L.map ev.toAlgHom).toSubmodule ⊔ (K.map ev.toAlgHom).toSubmodule := by
      have hmap : (L.toSubmodule ⊔ K.toSubmodule).map ev.toAlgHom.toLinearMap =
          (L.map ev.toAlgHom).toSubmodule ⊔ (K.map ev.toAlgHom).toSubmodule := by
        rw [Submodule.map_sup, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule]
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx'
    have hsu : (fun g => star (u g)) ∈ (L.map ev.toAlgHom).toSubmodule :=
      subalgebra_pi_star_mem (L.map ev.toAlgHom) hu
    have hsv : (fun g => star (v g)) ∈ (K.map ev.toAlgHom).toSubmodule :=
      subalgebra_pi_star_mem (K.map ev.toAlgHom) hv
    have hsum : yFun = (fun g => star (u g)) + (fun g => star (v g)) := by
      funext g
      change star (ev x g) = star (u g) + star (v g)
      rw [← huv, Pi.add_apply, star_add]
    rw [hsum]
    exact Submodule.add_mem_sup hsu hsv
  let y : H := ev.symm yFun
  have hy_LK : y ∈ L.toSubmodule ⊔ K.toSubmodule := by
    have hmap : (L.toSubmodule ⊔ K.toSubmodule).map ev.toAlgHom.toLinearMap =
        (L.map ev.toAlgHom).toSubmodule ⊔ (K.map ev.toAlgHom).toSubmodule := by
      rw [Submodule.map_sup, Subalgebra.map_toSubmodule, Subalgebra.map_toSubmodule]
    rw [← hmap] at hy_mem
    obtain ⟨z, hzLK, hzeq⟩ := hy_mem
    have : z = y := ev.injective (by simpa [y] using hzeq)
    rwa [← this]
  have hzero : φ (x * y) = 0 := hz y hy_LK
  rw [hφ_formula (x * y)] at hzero
  have hsum_zero : ∑ g : G, ev (x * y) g = 0 := (mul_eq_zero.mp hzero).resolve_left hc_ne
  have hnorm_sum : ∑ g : G, (Complex.normSq (ev x g) : ℝ) = 0 := by
    have hcast : ((∑ g : G, (Complex.normSq (ev x g) : ℝ)) : ℂ) = 0 := by
      push_cast
      rw [← hsum_zero]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, Pi.mul_apply, show ev y g = star (ev x g) from by simp [y, yFun]]
      exact Complex.mul_conj (ev x g) |>.symm
    exact_mod_cast hcast
  have hall : ∀ g : G, ev x g = 0 := by
    intro g
    have hnn : ∀ k ∈ (Finset.univ : Finset G), 0 ≤ Complex.normSq (ev x k) :=
      fun k _ => Complex.normSq_nonneg _
    have hg0 : Complex.normSq (ev x g) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hnorm_sum g (Finset.mem_univ g)
    exact Complex.normSq_eq_zero.mp hg0
  exact ev.injective (by funext g; simp [hall g])
