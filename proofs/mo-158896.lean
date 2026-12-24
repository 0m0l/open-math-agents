import OMAStatements.S_mo_158896

namespace OMA.P_mo_158896

open OMA.S_mo_158896

private abbrev GalQ := Qbar ≃ₐ[ℚ] Qbar

private noncomputable def eOf (q : ℚ) : Multiplicative QmodZ :=
  Multiplicative.ofAdd (QuotientAddGroup.mk q)

private noncomputable def actU (σ : GalQ) : Qbarˣ →* Qbarˣ :=
  Units.map (σ : Qbar →* Qbar)

instance : IsGalois ℚ Qbar := by
  convert @IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.instAlgebra (k := ℚ)) (AlgebraicClosure.instIsAlgClosure ℚ) _
  exact Subsingleton.elim _ _

private lemma isOpenMap_pair : IsOpenMap (fun x : G => (x.left, x.right)) := by
  rintro _ ⟨V, hV, rfl⟩
  rwa [Set.image_preimage_eq _ fun y => ⟨⟨y.1, y.2⟩, rfl⟩]

private lemma eN_pow (N : ℕ) (hN : 0 < N) : eOf (1 / N) ^ N = 1 := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  change (Multiplicative.ofAdd (QuotientAddGroup.mk ((1 : ℚ) / N) : QmodZ)) ^ N = 1
  rw [← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one_div_cancel hN',
    (QuotientAddGroup.eq_zero_iff (1 : ℚ)).2 (AddSubgroup.mem_zmultiples 1)]
  rfl

private lemma image_open (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ K : IntermediateField ℚ Qbar, FiniteDimensional ℚ K ∧
      ∀ σ : GalQ, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup := by
  let I : Subgroup GalQ := H.map SemidirectProduct.rightHom
  have hIopen : IsOpen (I : Set GalQ) := by
    convert isOpenMap_snd _ (isOpenMap_pair _ hH) using 1
    ext σ; simp [I]
  let C : ClosedSubgroup GalQ := ⟨I, Subgroup.isClosed_of_isOpen I hIopen⟩
  have hfix : (IntermediateField.fixedField I).fixingSubgroup = I :=
    InfiniteGalois.fixingSubgroup_fixedField C
  refine ⟨IntermediateField.fixedField I, ?_, fun σ => by simp [hfix, I]⟩
  rw [← InfiniteGalois.isOpen_iff_finite, hfix]; exact hIopen

private lemma zhat_basis (U : Subgroup Zhat1) (hU : IsOpen (U : Set Zhat1)) :
    ∃ M : ℕ, 0 < M ∧ ∀ f : Zhat1, f (eOf (1 / M)) = 1 → f ∈ U := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have h1 : (U : Set Zhat1) ∈ nhds (1 : Zhat1) := hU.mem_nhds U.one_mem
  rw [nhds_induced] at h1
  obtain ⟨V, hV, hVU⟩ := h1
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, tt, htt, hIV⟩ := hV
  let M : ℕ := ∏ x ∈ hI.toFinset, (Quotient.out (Multiplicative.toAdd x)).den
  have hMpos : 0 < M := Finset.prod_pos fun x _ => (Quotient.out (Multiplicative.toAdd x)).den_pos
  refine ⟨M, hMpos, fun f hf => hVU (hIV fun x hx => ?_)⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x => (Quotient.out (Multiplicative.toAdd x)).den)
    (hI.mem_toFinset.2 hx)
  set q : ℚ := Quotient.out (Multiplicative.toAdd x) with hq
  have hqM : q = ((q.num * c : ℤ) : ℚ) * ((1 : ℚ) / M) := by
    have hMc : (M : ℚ) = q.den * c := by exact_mod_cast hc
    have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hc0 : (c : ℚ) ≠ 0 := fun h => hM0 (by rw [hMc, h, mul_zero])
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hMc]; push_cast; field_simp
  have hxpow : x = eOf (1 / M) ^ (q.num * c) := by
    have hxq : x = eOf q := by rw [hq]; simp [eOf]
    rw [hxq, eOf, eOf, ← ofAdd_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← hqM]
  have hfx : f x = 1 := by rw [hxpow, map_zpow, hf, one_zpow]
  show ((f x : Qbarˣ) : Qbar) ∈ tt x
  rw [hfx]; exact mem_of_mem_nhds (htt x)

private lemma exists_root (x : Multiplicative QmodZ) (N : ℕ) (hN : 0 < N) : ∃ y, y ^ N = x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨eOf (q / N), ?_⟩
  rw [eOf, ← ofAdd_nsmul, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ q hN', hq]
  rfl

private lemma ker_pow (f : Zhat1) (M : ℕ) (hM : 0 < M) (hf : f (eOf (1 / M)) = 1) :
    ∃ g : Zhat1, f = g ^ M := by
  have htor : ∀ t : Multiplicative QmodZ, t ^ M = 1 → f t = 1 := fun t ht => by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd t)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff (M • q)).1
      (by rw [QuotientAddGroup.mk_nsmul, hq]; exact congrArg Multiplicative.toAdd ht))
    have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
    have hqk : q = (k : ℚ) * ((1 : ℚ) / M) := by
      rw [show (k : ℚ) = M * q by simpa using hk]; field_simp
    have ht' : t = eOf (1 / M) ^ k := by
      rw [eOf, ← ofAdd_zsmul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← hqk, hq]; rfl
    rw [ht', map_zpow, hf, one_zpow]
  choose r hr using fun x => exists_root x M hM
  refine ⟨MonoidHom.mk' (fun x => f (r x)) fun x y => ?_, MonoidHom.ext fun x => ?_⟩
  · have h1 := htor (r (x * y) * (r x * r y)⁻¹)
      (by rw [mul_pow, inv_pow, mul_pow, hr, hr, hr, mul_inv_cancel])
    rw [map_mul, map_inv, map_mul] at h1
    exact mul_inv_eq_one.1 h1
  · rw [MonoidHom.pow_apply, MonoidHom.mk'_apply, ← map_pow, hr]

private lemma zhat_open_subgroup (U : Subgroup Zhat1) (M : ℕ) (hM : 0 < M)
    (hker : ∀ f : Zhat1, f (eOf (1 / M)) = 1 → f ∈ U) :
    ∃ N : ℕ, 0 < N ∧ ∀ z : Zhat1, z ∈ U ↔ ∃ y : Zhat1, z = y ^ N := by
  classical
  let ev : Zhat1 →* Qbarˣ := MonoidHom.eval (eOf (1 / M))
  have hevM : ∀ f : Zhat1, ev f ^ M = 1 := fun f => by
    show f (eOf (1 / M)) ^ M = 1; rw [← map_pow, eN_pow M hM, map_one]
  have : NeZero M := ⟨hM.ne'⟩
  have hfinR : (((rootsOfUnity M Qbar : Subgroup Qbarˣ) : Set Qbarˣ)).Finite :=
    Set.finite_coe_iff.1 (inferInstance : Finite (rootsOfUnity M Qbar))
  let A : Subgroup Qbarˣ := ev.range
  let B : Subgroup Qbarˣ := U.map ev
  have hAfin : Finite A :=
    (hfinR.subset (by rintro _ ⟨f, rfl⟩; exact (mem_rootsOfUnity _ _).2 (hevM f))).to_subtype
  have hBfin : Finite B :=
    (hfinR.subset (by rintro _ ⟨f, _, rfl⟩; exact (mem_rootsOfUnity _ _).2 (hevM f))).to_subtype
  obtain ⟨gA, hgA⟩ := (inferInstance : IsCyclic A).exists_generator
  obtain ⟨gB, hgB⟩ := (inferInstance : IsCyclic B).exists_generator
  obtain ⟨f0, hf0⟩ : ∃ f0 : Zhat1, ev f0 = gA := gA.2
  obtain ⟨u0, hu0U, hu0⟩ : ∃ u0 ∈ U, ev u0 = gB := gB.2
  have hA : ∀ f : Zhat1, ∃ i : ℤ, ev f = ev f0 ^ i := fun f => by
    obtain ⟨i, hi⟩ := hgA ⟨ev f, f, rfl⟩
    exact ⟨i, by rw [hf0, ← Subgroup.coe_zpow]; exact (congrArg Subtype.val hi).symm⟩
  have hB : ∀ z ∈ U, ∃ j : ℤ, ev z = ev u0 ^ j := fun z hz => by
    obtain ⟨j, hj⟩ := hgB ⟨ev z, z, hz, rfl⟩
    exact ⟨j, by rw [hu0, ← Subgroup.coe_zpow]; exact (congrArg Subtype.val hj).symm⟩
  obtain ⟨k, hk⟩ := hA u0
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  set N := Int.gcd k M
  have hNpos : 0 < N := Int.gcd_pos_of_ne_zero_right k hMz
  obtain ⟨k', hk'⟩ : (N : ℤ) ∣ k := Int.gcd_dvd_left ..
  obtain ⟨m', hm'⟩ : (N : ℤ) ∣ (M : ℤ) := Int.gcd_dvd_right ..
  have bez : (N : ℤ) = k * Int.gcdA k M + M * Int.gcdB k M := Int.gcd_eq_gcd_ab k M
  have hcan : ∀ a b : Zhat1, a * b⁻¹ * b = a := fun a b => inv_mul_cancel_right a b
  refine ⟨N, hNpos, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hB z hz
    have h1 : ev (z * ((f0 ^ (k' * j)) ^ (N : ℤ))⁻¹) = 1 := by
      rw [map_mul, map_inv ev, map_zpow ev, map_zpow ev, hj, hk, mul_inv_eq_one,
        ← zpow_mul, ← zpow_mul]
      congr 1; linear_combination j * hk'
    obtain ⟨g, hg⟩ := ker_pow (z * ((f0 ^ (k' * j)) ^ (N : ℤ))⁻¹) M hM h1
    refine ⟨g ^ m' * f0 ^ (k' * j), ?_⟩
    have h2 : z = g ^ M * (f0 ^ (k' * j)) ^ (N : ℤ) := by rw [← hg, hcan]
    rw [h2, ← zpow_natCast (g ^ m' * f0 ^ (k' * j)) N, mul_zpow (g ^ m') (f0 ^ (k' * j)),
      ← zpow_mul g, mul_comm m', ← hm', zpow_natCast]
  · rintro ⟨y, rfl⟩
    obtain ⟨i, hi⟩ := hA y
    have h1 : ev (y ^ N * (u0 ^ (i * Int.gcdA k M))⁻¹) = 1 := by
      rw [map_mul, map_inv ev, map_pow ev, map_zpow ev, hi, hk, mul_inv_eq_one, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, bez, mul_add, zpow_add,
        show ev f0 ^ (i * (M * Int.gcdB k M)) = 1 by
          rw [mul_left_comm, zpow_mul, zpow_natCast, hevM, one_zpow],
        mul_one]
      congr 1; ring
    have hker' : ∀ f : Zhat1, ev f = 1 → f ∈ U := hker
    have h2 := U.mul_mem (hker' _ h1) (U.zpow_mem hu0U (i * Int.gcdA k M))
    rwa [hcan] at h2

private lemma kernel_open (H : Subgroup G) (hH : IsOpen (H : Set G)) :
    ∃ N : ℕ, 0 < N ∧ ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N := by
  let U : Subgroup Zhat1 := H.comap SemidirectProduct.inl
  have hU : IsOpen (U : Set Zhat1) :=
    hH.preimage (continuous_induced_rng.2 (continuous_id.prodMk continuous_const))
  obtain ⟨M, hM, hker⟩ := zhat_basis U hU
  exact zhat_open_subgroup U M hM hker

private lemma pow_iff_eval (N : ℕ) (hN : 0 < N) (z : Zhat1) :
    (∃ y : Zhat1, z = y ^ N) ↔ z (eOf (1 / N)) = 1 :=
  ⟨by rintro ⟨y, rfl⟩; rw [MonoidHom.pow_apply, ← map_pow, eN_pow N hN, map_one], ker_pow z N hN⟩

private lemma gamma_exists (H : Subgroup G) (K : IntermediateField ℚ Qbar)
    (himg : ∀ σ : GalQ, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup)
    (N : ℕ) (hN : 0 < N) (hker : ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N) :
    ∃ γ : K.fixingSubgroup → Qbarˣ,
      (∀ (σ : K.fixingSubgroup) (w : Zhat1), (⟨w, σ⟩ : G) ∈ H ↔ w (eOf (1 / N)) = γ σ) ∧
      (∀ σ τ : K.fixingSubgroup, γ (σ * τ) = γ σ * actU σ (γ τ)) ∧
      ∀ σ : K.fixingSubgroup, γ σ ^ N = 1 := by
  choose c hcH hcr using fun σ : K.fixingSubgroup => (himg σ).2 σ.2
  have hmemiff : ∀ (σ : K.fixingSubgroup) (w : Zhat1),
      (⟨w, σ⟩ : G) ∈ H ↔ w (eOf (1 / N)) = (c σ).left (eOf (1 / N)) := fun σ w => by
    have key : (⟨w, σ⟩ : G) * (c σ)⁻¹ = SemidirectProduct.inl (w * ((c σ).left)⁻¹) := by
      ext <;> simp [hcr σ]
    have h1 : (⟨w, σ⟩ : G) ∈ H ↔ (⟨w, σ⟩ : G) * (c σ)⁻¹ ∈ H :=
      ⟨fun h => H.mul_mem h (H.inv_mem (hcH σ)),
       fun h => by simpa [inv_mul_cancel_right] using H.mul_mem h (hcH σ)⟩
    rw [h1, key, hker, pow_iff_eval N hN, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
  refine ⟨fun σ => (c σ).left (eOf (1 / N)), hmemiff, fun σ τ => ?_, fun σ => ?_⟩
  · have h3 : c σ * c τ = (⟨(c σ).left * galAct (σ : GalQ) (c τ).left,
        ((σ * τ : K.fixingSubgroup) : GalQ)⟩ : G) := by ext <;> simp [hcr σ, hcr τ]
    have h4 := (hmemiff (σ * τ) _).1 (h3 ▸ H.mul_mem (hcH σ) (hcH τ))
    exact h4.symm
  · show (c σ).left (eOf (1 / N)) ^ N = 1
    rw [← map_pow, eN_pow N hN, map_one]

private lemma cont_iff {X : Type} [TopologicalSpace X] (F : X → Zhat1) :
    Continuous F ↔ ∀ x, @Continuous X Qbar _ ⊥ (fun a => ((F a x : Qbarˣ) : Qbar)) := by
  let tQ : TopologicalSpace Qbar := ⊥
  rw [continuous_induced_rng, continuous_pi_iff]; rfl

private lemma cont_eval (x : Multiplicative QmodZ) :
    @Continuous Zhat1 Qbar _ ⊥ (fun f => ((f x : Qbarˣ) : Qbar)) :=
  (cont_iff id).1 continuous_id x

private lemma cont_gal_eval (a : Qbar) : @Continuous GalQ Qbar _ ⊥ (fun σ => σ a) := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  rw [continuous_discrete_rng]
  intro b; rw [isOpen_iff_mem_nhds]; intro σ0 hσ0
  have h1 := (Homeomorph.mulLeft σ0).isOpenMap _
    (stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Qbar) a)
  refine Filter.mem_of_superset (h1.mem_nhds ⟨1, one_mem _, mul_one σ0⟩) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  show (σ0 * τ) a = b
  rw [AlgEquiv.mul_apply, show τ a = a from hτ]
  exact hσ0

private lemma hilbert90 (K : IntermediateField ℚ Qbar) (hK : FiniteDimensional ℚ K)
    (γ : K.fixingSubgroup → Qbarˣ)
    (hcoc : ∀ σ τ : K.fixingSubgroup, γ (σ * τ) = γ σ * actU σ (γ τ))
    (hopen : ∀ ζ : Qbarˣ, IsOpen (γ ⁻¹' {ζ})) :
    ∃ β : Qbarˣ, ∀ σ : K.fixingSubgroup, γ σ = actU σ β * β⁻¹ := by
  classical
  have hγ1 : γ 1 = 1 := by
    have h := hcoc 1 1
    rw [mul_one, show actU (1 : K.fixingSubgroup) (γ 1) = γ 1 from Units.ext rfl] at h
    simpa using (congrArg (fun x => (γ 1)⁻¹ * x) h).symm
  let Γ1 : Subgroup K.fixingSubgroup :=
    { carrier := {σ | γ σ = 1}
      one_mem' := hγ1
      mul_mem' := fun {σ τ} hσ hτ => by
        show γ (σ * τ) = 1
        rw [hcoc, show γ σ = 1 from hσ, show γ τ = 1 from hτ, map_one, mul_one]
      inv_mem' := fun {σ} hσ => by
        show γ σ⁻¹ = 1
        have h := hcoc σ⁻¹ σ
        rw [inv_mul_cancel, hγ1, show γ σ = 1 from hσ, map_one, mul_one] at h
        exact h.symm }
  have hΓ1open : IsOpen (Γ1 : Set K.fixingSubgroup) := hopen 1
  have hright : ∀ τ ρ : K.fixingSubgroup, ρ ∈ Γ1 → γ (τ * ρ) = γ τ := fun τ ρ hρ => by
    rw [hcoc, show γ ρ = 1 from hρ, map_one, mul_one]
  have hΓclosed : IsClosed (K.fixingSubgroup : Set GalQ) :=
    IntermediateField.fixingSubgroup_isClosed K
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 hΓclosed.isCompact
  have : Finite (K.fixingSubgroup ⧸ Γ1) := Subgroup.quotient_finite_of_isOpen Γ1 hΓ1open
  cases nonempty_fintype (K.fixingSubgroup ⧸ Γ1)
  let Γ1' : Subgroup GalQ := Γ1.map K.fixingSubgroup.subtype
  have hΓ1'closed : IsClosed (Γ1' : Set GalQ) := by
    convert hΓclosed.isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen Γ1 hΓ1open) using 1
    ext x; simp [Γ1']
  have hfix : (IntermediateField.fixedField Γ1').fixingSubgroup = Γ1' :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Γ1', hΓ1'closed⟩
  let χ : (K.fixingSubgroup ⧸ Γ1) → (IntermediateField.fixedField Γ1' →* Qbar) := fun q =>
    { toFun := fun a => ((Quotient.out q : K.fixingSubgroup) : GalQ) (a : Qbar)
      map_one' := by simp
      map_mul' := fun _ _ => by simp }
  have hχinj : Function.Injective χ := fun q q' h => by
    have h2 : (((Quotient.out q)⁻¹ * Quotient.out q' : K.fixingSubgroup) : GalQ) ∈ Γ1' := by
      rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h3 : ((Quotient.out q : K.fixingSubgroup) : GalQ) x =
          ((Quotient.out q' : K.fixingSubgroup) : GalQ) x :=
        congrArg (fun f : IntermediateField.fixedField Γ1' →* Qbar => f ⟨x, hx⟩) h
      show ((Quotient.out q : K.fixingSubgroup) : GalQ).symm
        (((Quotient.out q' : K.fixingSubgroup) : GalQ) x) = x
      rw [← h3]; exact AlgEquiv.symm_apply_apply _ x
    obtain ⟨ρ, hρ, hρe⟩ := h2
    rw [Subtype.ext hρe] at hρ
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 hρ
  have hli := (linearIndependent_monoidHom (IntermediateField.fixedField Γ1') Qbar).comp χ hχinj
  rw [Fintype.linearIndependent_iff] at hli
  have hex : ∃ a : IntermediateField.fixedField Γ1',
      ∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a ≠ 0 := by
    by_contra hne; simp only [not_exists, not_not] at hne
    exact Units.ne_zero _ (hli (fun q => (γ (Quotient.out q) : Qbar)) (by
      funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; exact hne a)
      (QuotientGroup.mk 1))
  obtain ⟨a, hb⟩ := hex
  have hequiv : ∀ σ : K.fixingSubgroup,
      (σ : GalQ) (∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a) =
        (((γ σ)⁻¹ : Qbarˣ) : Qbar) * ∑ q, ((γ (Quotient.out q) : Qbarˣ) : Qbar) * χ q a := fun σ => by
    rw [map_sum, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun (q : K.fixingSubgroup ⧸ Γ1) _ => ?_)
      (Equiv.sum_comp (MulAction.toPerm σ : Equiv.Perm (K.fixingSubgroup ⧸ Γ1))
        (fun i => (((γ σ)⁻¹ : Qbarˣ) : Qbar) * (((γ (Quotient.out i) : Qbarˣ) : Qbar) * χ i a)))
    set q' : K.fixingSubgroup ⧸ Γ1 := σ • q
    set ρ : K.fixingSubgroup := (Quotient.out q')⁻¹ * (σ * Quotient.out q)
    have hρ : ρ ∈ Γ1 := QuotientGroup.eq.1 (by
      show QuotientGroup.mk (Quotient.out (σ • q)) = QuotientGroup.mk (σ * Quotient.out q)
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl)
    have hστ : σ * Quotient.out q = Quotient.out q' * ρ := (mul_inv_cancel_left _ _).symm
    have e1 : γ (σ * Quotient.out q) = γ (Quotient.out q') := hστ ▸ hright _ _ hρ
    have e2 : (σ : GalQ) (χ q a) = χ q' a := by
      change ((σ * Quotient.out q : K.fixingSubgroup) : GalQ) (a : Qbar) = _
      rw [hστ]
      exact congrArg ((Quotient.out q' : K.fixingSubgroup) : GalQ)
        (a.2 ⟨(ρ : GalQ), ⟨ρ, hρ, rfl⟩⟩)
    have e3 : (σ : GalQ) (γ (Quotient.out q) : Qbar) =
        (((γ σ)⁻¹ : Qbarˣ) : Qbar) * (γ (Quotient.out q') : Qbar) := by
      have h := hcoc σ (Quotient.out q); rw [e1] at h
      exact congrArg Units.val (show actU σ (γ (Quotient.out q)) = (γ σ)⁻¹ * γ (Quotient.out q') by
        rw [h, inv_mul_cancel_left])
    rw [map_mul, e3, e2, mul_assoc]; rfl
  refine ⟨(Units.mk0 _ hb)⁻¹, fun σ => Units.ext ?_⟩
  simp only [actU, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, inv_inv, Units.val_inv_eq_inv_val,
    Units.val_mk0, map_inv₀, hequiv σ, mul_inv, mul_assoc, inv_mul_cancel₀ hb, mul_one]

private lemma root_system (β : Qbarˣ) (N : ℕ) (hN : 0 < N) :
    ∃ B : Multiplicative ℚ →* Qbarˣ, B (Multiplicative.ofAdd ((1 : ℚ) / N)) = β := by
  classical
  have hN' : ((1 : ℚ) / N) ≠ 0 := by positivity
  have hsurj : ∀ {n : ℤ}, n ≠ 0 → Function.Surjective (fun a : Additive Qbarˣ => n • a) := by
    intro n hn a
    have hnat : 0 < n.natAbs := Int.natAbs_pos.2 hn
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Qbarˣ) : Qbar) hnat
    have hz0 : z ≠ 0 := fun h => (Units.ne_zero _) (by rw [h, zero_pow hnat.ne'] at hz; exact hz.symm)
    have hu : Units.mk0 z hz0 ^ n.natAbs = Additive.toMul a := Units.ext (by simpa using hz)
    rcases Int.natAbs_eq n with h | h
    · exact ⟨Additive.ofMul (Units.mk0 z hz0), by
        show Additive.ofMul (Units.mk0 z hz0 ^ n) = a; rw [h, zpow_natCast, hu]; rfl⟩
    · exact ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, by
        show Additive.ofMul ((Units.mk0 z hz0)⁻¹ ^ n) = a
        rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hu]; rfl⟩
  let _ : DivisibleBy (Additive Qbarˣ) ℤ := divisibleByOfSMulRightSurj _ _ hsurj
  have hinj : Function.Injective (zmultiplesHom ℚ ((1 : ℚ) / N)) := fun a b hab => by
    simpa [zmultiplesHom_apply, hN.ne'] using hab
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Qbarˣ)).extension_property_addMonoidHom
    (zmultiplesHom ℚ ((1 : ℚ) / N)) hinj (zmultiplesHom (Additive Qbarˣ) (Additive.ofMul β))
  refine ⟨AddMonoidHom.toMultiplicativeLeft h, ?_⟩
  have h1 : h ((1 : ℚ) / N) = Additive.ofMul β := by
    simpa [zmultiplesHom_apply] using congrArg (fun F : ℤ →+ Additive Qbarˣ => F 1) hh
  show Additive.toMul (h ((1 : ℚ) / N)) = β
  rw [h1]; rfl

private lemma kummer_section (H : Subgroup G) (hH : IsOpen (H : Set G)) (K : IntermediateField ℚ Qbar)
    (hK : FiniteDimensional ℚ K)
    (himg : ∀ σ : GalQ, (∃ x ∈ H, x.right = σ) ↔ σ ∈ K.fixingSubgroup)
    (N : ℕ) (hN : 0 < N) (hker : ∀ z : Zhat1, SemidirectProduct.inl z ∈ H ↔ ∃ y : Zhat1, z = y ^ N) :
    ∃ d : K.fixingSubgroup → Zhat1, Continuous d ∧
      (∀ σ τ : K.fixingSubgroup, d (σ * τ) = d σ * galActK K σ (d τ)) ∧
      ∀ σ : K.fixingSubgroup, (⟨d σ, σ⟩ : G) ∈ H := by
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := gamma_exists H K himg N hN hker
  have hopen : ∀ ζ : Qbarˣ, IsOpen (γ ⁻¹' {ζ}) := fun ζ => by
    have hpairG : Continuous (fun x : G => (x.left, x.right)) := continuous_induced_dom
    have hev : Continuous (fun x : G => ((x.left (eOf (1 / N)) : Qbarˣ) : Qbar)) :=
      (cont_eval _).comp (continuous_fst.comp hpairG)
    have hS : IsOpen ((H : Set G) ∩ (fun x : G => ((x.left (eOf (1 / N)) : Qbarˣ) : Qbar)) ⁻¹' {(ζ : Qbar)}) :=
      hH.inter ((isOpen_discrete _).preimage hev)
    convert (isOpenMap_snd _ (isOpenMap_pair _ hS)).preimage continuous_subtype_val
      (f := fun σ : K.fixingSubgroup => (σ : GalQ)) using 1
    ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · intro hσ
      obtain ⟨x, hxH, hxr⟩ := (himg σ).2 σ.2
      have hx : x = (⟨x.left, σ⟩ : G) := SemidirectProduct.ext rfl hxr
      exact ⟨(x.left, x.right), ⟨x, ⟨hxH, by rw [hx] at hxH; rw [(hγ1 σ x.left).1 hxH, hσ]⟩, rfl⟩, hxr⟩
    · rintro ⟨_, ⟨x, ⟨hxH, hxζ⟩, rfl⟩, hxr⟩
      have hx : x = (⟨x.left, σ⟩ : G) := SemidirectProduct.ext rfl hxr
      rw [hx] at hxH
      exact Units.ext ((hγ1 σ x.left).1 hxH ▸ hxζ)
  obtain ⟨β, hβ⟩ := hilbert90 K hK γ hγ2 hopen
  obtain ⟨B, hB⟩ := root_system β N hN
  have hfix : ∀ σ : K.fixingSubgroup,
      actU σ (B (Multiplicative.ofAdd (1 : ℚ))) = B (Multiplicative.ofAdd (1 : ℚ)) := fun σ => by
    have hB1 : B (Multiplicative.ofAdd (1 : ℚ)) = β ^ N := by
      rw [show (Multiplicative.ofAdd (1 : ℚ)) = (Multiplicative.ofAdd ((1 : ℚ) / N)) ^ N by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one_div_cancel hN'], map_pow, hB]
    rw [hB1, map_pow, show actU σ β = γ σ * β by rw [hβ σ, inv_mul_cancel_right],
      mul_pow, hγ3, one_mul]
  let φ : K.fixingSubgroup → (Multiplicative ℚ →* Qbarˣ) := fun σ => (actU σ).comp B * B⁻¹
  have hφker : ∀ σ : K.fixingSubgroup,
      AddSubgroup.zmultiples (1 : ℚ) ≤ (MonoidHom.toAdditiveRight (φ σ)).ker := fun σ =>
    AddSubgroup.zmultiples_le.2 (by
      rw [AddMonoidHom.mem_ker]
      show Additive.ofMul (actU σ (B (Multiplicative.ofAdd 1)) * (B (Multiplicative.ofAdd 1))⁻¹) = 0
      rw [hfix, mul_inv_cancel]; rfl)
  let d : K.fixingSubgroup → Zhat1 := fun σ => AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift _ (MonoidHom.toAdditiveRight (φ σ)) (hφker σ))
  have hd : ∀ (σ : K.fixingSubgroup) (q : ℚ),
      d σ (eOf q) = actU σ (B (Multiplicative.ofAdd q)) * (B (Multiplicative.ofAdd q))⁻¹ :=
    fun _ _ => rfl
  have hsurj : ∀ x : Multiplicative QmodZ, ∃ q : ℚ, x = eOf q := fun x => by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
    exact ⟨q, by rw [eOf, hq]; rfl⟩
  refine ⟨d, (cont_iff d).2 fun x => ?_, fun σ τ => MonoidHom.ext fun x => ?_, fun σ => ?_⟩
  · obtain ⟨q, rfl⟩ := hsurj x
    refine ((continuous_of_discreteTopology
        (f := fun a : Qbar => a * (((B (Multiplicative.ofAdd q))⁻¹ : Qbarˣ) : Qbar))).comp
      ((cont_gal_eval _).comp continuous_subtype_val)).congr fun σ => by rw [hd, Units.val_mul]; rfl
  · obtain ⟨q, rfl⟩ := hsurj x
    rw [MonoidHom.mul_apply, hd, hd]
    show _ = _ * actU σ (d τ (eOf q))
    rw [hd, map_mul, map_inv,
      show actU (σ * τ : K.fixingSubgroup) (B (Multiplicative.ofAdd q)) =
        actU σ (actU τ (B (Multiplicative.ofAdd q))) from Units.ext rfl,
      mul_comm (actU σ (B (Multiplicative.ofAdd q))), mul_assoc, mul_inv_cancel_comm_assoc, mul_comm]
  · rw [hγ1]; exact (hd σ _).trans (by rw [hB, hβ])

private lemma pow_inj (N : ℕ) (hN : 0 < N) (z w : Zhat1) (h : z ^ N = w ^ N) : z = w :=
  MonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := exists_root x N hN
    rw [map_pow, map_pow]
    simpa [MonoidHom.pow_apply] using congrArg (fun f : Zhat1 => f y) h

private lemma iso_of_structure (H : Subgroup G) (K : IntermediateField ℚ Qbar) (N : ℕ) (hN : 0 < N)
    (d : K.fixingSubgroup → Zhat1) (hd : Continuous d)
    (hcoc : ∀ σ τ : K.fixingSubgroup, d (σ * τ) = d σ * galActK K σ (d τ))
    (hmem : ∀ x : G, x ∈ H ↔ ∃ hx : x.right ∈ K.fixingSubgroup, ∃ z : Zhat1,
      x.left = z ^ N * d ⟨x.right, hx⟩) :
    ∃ e : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ₜ* H,
      ∀ x, ((e x : G)).right = (x.right : GalQ) := by
  classical
  let tQ : TopologicalSpace Qbar := ⊥
  have : DiscreteTopology Qbar := ⟨rfl⟩
  have hmemf : ∀ x : Zhat1 ⋊[galActK K] K.fixingSubgroup,
      (⟨x.left ^ N * d x.right, (x.right : GalQ)⟩ : G) ∈ H := fun x => (hmem _).2 ⟨x.right.2, x.left, rfl⟩
  have hfst : ∀ h : H, (h : G).right ∈ K.fixingSubgroup := fun h => ((hmem h).1 h.2).fst
  choose zf hzf using fun h : H => ((hmem h).1 h.2).snd
  let e0 : (Zhat1 ⋊[galActK K] K.fixingSubgroup) ≃ H :=
    { toFun := fun x => ⟨_, hmemf x⟩
      invFun := fun h => ⟨zf h, ⟨(h : G).right, hfst h⟩⟩
      left_inv := fun x => SemidirectProduct.ext
        (pow_inj N hN _ _ (mul_right_cancel (hzf ⟨_, hmemf x⟩))).symm rfl
      right_inv := fun h => Subtype.ext (SemidirectProduct.ext (hzf h).symm rfl) }
  have hmul : ∀ x y : Zhat1 ⋊[galActK K] K.fixingSubgroup, e0 (x * y) = e0 x * e0 y := fun x y => by
    apply Subtype.ext; refine SemidirectProduct.ext ?_ rfl
    show (x * y).left ^ N * d (x * y).right =
      (x.left ^ N * d x.right) * galAct (x.right : GalQ) (y.left ^ N * d y.right)
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, hcoc, mul_pow,
      map_mul (galAct (x.right : GalQ)), map_pow (galAct (x.right : GalQ)) y.left N]
    exact mul_mul_mul_comm (x.left ^ N) _ _ _
  have hpair : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => (x.left, x.right)) :=
    continuous_induced_dom
  have hpairG : Continuous (fun x : G => (x.left, x.right)) := continuous_induced_dom
  have hleft : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => x.left) :=
    continuous_fst.comp hpair
  have hright : Continuous (fun x : Zhat1 ⋊[galActK K] K.fixingSubgroup => x.right) :=
    continuous_snd.comp hpair
  have hσ : Continuous (fun h : H => (⟨(h : G).right, hfst h⟩ : K.fixingSubgroup)) :=
    Continuous.subtype_mk ((continuous_snd.comp hpairG).comp continuous_subtype_val) _
  have hc1 : Continuous e0 := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    refine Continuous.prodMk ((cont_iff _).2 fun q => ?_) (continuous_subtype_val.comp hright)
    exact ((continuous_of_discreteTopology (f := fun p : Qbar × Qbar => p.1 ^ N * p.2)).comp
      (((cont_eval q).comp hleft).prodMk ((cont_eval q).comp (hd.comp hright)))).congr fun x => by
        simp [MonoidHom.mul_apply, MonoidHom.pow_apply]
  have hc2 : Continuous e0.symm := by
    refine continuous_induced_rng.2 (Continuous.prodMk ((cont_iff _).2 fun q => ?_) hσ)
    obtain ⟨y, hy⟩ := exists_root q N hN
    exact ((continuous_of_discreteTopology (f := fun p : Qbar × Qbar => p.1 * p.2⁻¹)).comp
      ((((cont_eval y).comp ((continuous_fst.comp hpairG).comp continuous_subtype_val))).prodMk
        ((cont_eval y).comp (hd.comp hσ)))).congr fun h => by
      show (((h : G).left y : Qbarˣ) : Qbar) * ((d ⟨(h : G).right, hfst h⟩ y : Qbarˣ) : Qbar)⁻¹ =
        ((zf h q : Qbarˣ) : Qbar)
      rw [hzf h, ← hy, map_pow, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  exact ⟨{ toMulEquiv := { e0 with map_mul' := hmul }, continuous_toFun := hc1, continuous_invFun := hc2 },
    fun _ => rfl⟩

end OMA.P_mo_158896

open OMA.S_mo_158896 in
theorem OMA.solution : type_of% @OMA.S_mo_158896.main := by
  intro H hH
  obtain ⟨K, hK, himg⟩ := OMA.P_mo_158896.image_open H hH
  obtain ⟨N, hN, hker⟩ := OMA.P_mo_158896.kernel_open H hH
  obtain ⟨d, hd, hcoc, hdH⟩ := OMA.P_mo_158896.kummer_section H hH K hK himg N hN hker
  refine ⟨K, hK, OMA.P_mo_158896.iso_of_structure H K N hN d hd hcoc fun x => ?_⟩
  have key : ∀ hx : x.right ∈ K.fixingSubgroup,
      x * (⟨d ⟨x.right, hx⟩, x.right⟩ : G)⁻¹ = SemidirectProduct.inl (x.left * (d ⟨x.right, hx⟩)⁻¹) :=
    fun _ => by ext <;> simp
  refine ⟨fun hxH => ?_, fun ⟨hx, z, hz⟩ => ?_⟩
  · have hx := (himg x.right).1 ⟨x, hxH, rfl⟩
    obtain ⟨y, hy⟩ := (hker _).1 (key hx ▸ H.mul_mem hxH (H.inv_mem (hdH ⟨x.right, hx⟩)))
    exact ⟨hx, y, by rw [← hy]; ext a; simp⟩
  · have h1 : SemidirectProduct.inl (x.left * (d ⟨x.right, hx⟩)⁻¹) ∈ H :=
      (hker _).2 ⟨z, by rw [hz]; ext a; simp⟩
    have h2 := H.mul_mem (key hx ▸ h1) (hdH ⟨x.right, hx⟩)
    rwa [inv_mul_cancel_right] at h2
