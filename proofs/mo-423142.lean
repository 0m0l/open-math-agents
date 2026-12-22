import OMAStatements.S_mo_423142

open OMA.S_mo_423142

/-! ### Part 1: Uniqueness of the supporting ideal -/

private lemma smul_mk {R : Type} [CommRing R] (I : Ideal R) (a x : R) :
    a • Ideal.Quotient.mk I x = Ideal.Quotient.mk I (a * x) :=
  rfl

private lemma annIdeal_eq_of_equiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (r : ℕ) (hr : 1 ≤ r) (he : Nonempty (M ≃ₗ[R] (Fin r → R ⧸ I))) :
    I = annIdeal R M := by
  obtain ⟨e⟩ := he
  ext a
  constructor
  · intro ha m
    apply e.injective
    rw [map_smul, map_zero]
    ext j
    change a • (e m j) = 0
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e m j)
    rw [← hx, smul_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right x ha
  · intro ha
    let v : Fin r → R ⧸ I := fun _ => Ideal.Quotient.mk I 1
    have hv : a • v = 0 := by
      have hm : a • e.symm v = 0 := ha (e.symm v)
      have h1 := congrArg e hm
      simpa using h1
    have h0 := congrFun hv ⟨0, hr⟩
    change a • Ideal.Quotient.mk I (1 : R) = 0 at h0
    rw [smul_mk, mul_one, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0

/-! ### Part 2: Exact Fitting / entry-ideal criterion -/

private lemma annIdeal_le_entryIdeal {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (hr : 1 ≤ r) (π : (Fin r → R) →ₗ[R] M) :
    annIdeal R M ≤ entryIdeal (LinearMap.ker π) := by
  intro a ha
  let v : Fin r → R := fun _ => a
  have hv : v ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker]
    have hveq : v = a • (fun _ : Fin r => (1 : R)) := by ext i; simp [v]
    rw [hveq, map_smul]
    exact ha _
  exact Ideal.subset_span ⟨v, hv, ⟨0, hr⟩, rfl⟩

private lemma free_of_entryIdeal_le_annIdeal {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (hsurj : Function.Surjective π)
    (hle : entryIdeal (LinearMap.ker π) ≤ annIdeal R M) :
    Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) := by
  let I := annIdeal R M
  let φ : Fin r → (R ⧸ I) →ₗ[R] M := fun i =>
    I.liftQ (LinearMap.toSpanSingleton R M (π (Pi.single i 1))) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact ha _)
  let f : (Fin r → R ⧸ I) →ₗ[R] M :=
    { toFun := fun w => ∑ i : Fin r, φ i (w i)
      map_add' := fun w₁ w₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum] }
  have hf_mk : ∀ v : Fin r → R, f (fun i => Ideal.Quotient.mk I (v i)) = π v := by
    intro v
    have hv : v = ∑ i : Fin r, v i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc f (fun i => Ideal.Quotient.mk I (v i))
        = ∑ i : Fin r, v i • π (Pi.single i (1 : R)) := rfl
      _ = π (∑ i : Fin r, v i • Pi.single i (1 : R)) := by
            rw [map_sum]; simp [map_smul]
      _ = π v := by rw [← hv]
  have hf_surj : Function.Surjective f := by
    intro m
    obtain ⟨v, rfl⟩ := hsurj m
    exact ⟨fun i => Ideal.Quotient.mk I (v i), hf_mk v⟩
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hex : ∀ i : Fin r, ∃ a : R, Ideal.Quotient.mk I a = w i :=
      fun i => Ideal.Quotient.mk_surjective (w i)
    choose v hv using hex
    have hweq : (fun i => Ideal.Quotient.mk I (v i)) = w := funext hv
    have hker : v ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, ← hf_mk v, hweq, hw]
    ext i
    rw [← hv i]
    change Ideal.Quotient.mk I (v i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span ⟨v, hker, i, rfl⟩)
  exact ⟨(LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

private lemma presentation_of_equiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (hr : 1 ≤ r) (e : M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) :
    ∃ π : (Fin r → R) →ₗ[R] M,
      Function.Surjective π ∧ entryIdeal (LinearMap.ker π) = annIdeal R M := by
  let I := annIdeal R M
  let q : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) :=
    { toFun := fun v i => Ideal.Quotient.mk I (v i)
      map_add' := fun v₁ v₂ => by ext i; simp
      map_smul' := fun c v => by
        ext i
        change Ideal.Quotient.mk I (c * v i) = c • Ideal.Quotient.mk I (v i)
        rfl }
  let π : (Fin r → R) →ₗ[R] M := e.symm.toLinearMap.comp q
  have hsurj : Function.Surjective π := by
    intro m
    have hex : ∀ i : Fin r, ∃ a : R, Ideal.Quotient.mk I a = (e m) i :=
      fun i => Ideal.Quotient.mk_surjective ((e m) i)
    choose v hv using hex
    refine ⟨v, ?_⟩
    change e.symm (fun i => Ideal.Quotient.mk I (v i)) = m
    have hq : (fun i => Ideal.Quotient.mk I (v i)) = e m := funext hv
    rw [hq, e.symm_apply_apply]
  refine ⟨π, hsurj, le_antisymm ?_ (annIdeal_le_entryIdeal hr π)⟩
  rw [entryIdeal, Ideal.span_le]
  rintro a ⟨v, hv, i, rfl⟩
  rw [LinearMap.mem_ker] at hv
  have hqv : q v = 0 := by
    have h1 := congrArg e hv
    simpa [π] using h1
  have hqi := congrFun hqv i
  exact Ideal.Quotient.eq_zero_iff_mem.mp hqi

private lemma part2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (r : ℕ) (hr : 1 ≤ r) :
    (IsFreeOverSubscheme R M r ↔ Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M))) ∧
    (IsFreeOverSubscheme R M r ↔
      ∃ π : (Fin r → R) →ₗ[R] M,
        Function.Surjective π ∧ entryIdeal (LinearMap.ker π) = annIdeal R M) := by
  have h1 : IsFreeOverSubscheme R M r ↔ Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) := by
    constructor
    · rintro ⟨I, he⟩
      rwa [annIdeal_eq_of_equiv I r hr he] at he
    · intro he
      exact ⟨annIdeal R M, he⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · rintro ⟨e⟩
    exact presentation_of_equiv hr e
  · rintro ⟨π, hsurj, hentry⟩
    exact free_of_entryIdeal_le_annIdeal π hsurj hentry.le

/-! ### Part 3: Reduced subvariety and constant fiber-rank criterion -/

private lemma hasConstFiberRank_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (hsurj : Function.Surjective π) :
    HasConstFiberRank π ↔ entryIdeal (LinearMap.ker π) ≤ (annIdeal R M).radical := by
  rw [HasConstFiberRank, Ideal.radical_eq_sInf, le_sInf_iff]
  constructor
  · rintro ⟨_, hP⟩ P ⟨hle, hprime⟩
    rw [entryIdeal, Ideal.span_le]
    rintro a ⟨v, hv, i, rfl⟩
    exact hP P hprime hle v hv i
  · intro h
    refine ⟨hsurj, fun P hprime hle v hv i => ?_⟩
    exact h P ⟨hle, hprime⟩ (Ideal.subset_span ⟨v, hv, i, rfl⟩)

private lemma isFreeOverReducedSubvariety_iff {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] (r : ℕ) (hr : 1 ≤ r) :
    IsFreeOverReducedSubvariety R M r ↔
      (annIdeal R M).radical = annIdeal R M ∧
        ∃ π : (Fin r → R) →ₗ[R] M, HasConstFiberRank π := by
  constructor
  · rintro ⟨I, hrad, he⟩
    have hI : I = annIdeal R M := annIdeal_eq_of_equiv I r hr he
    subst hI
    obtain ⟨e⟩ := he
    obtain ⟨π, hsurj, hentry⟩ := presentation_of_equiv hr e
    refine ⟨hrad, π, ?_⟩
    rw [hasConstFiberRank_iff π hsurj, hrad, hentry]
  · rintro ⟨hrad, π, hconst⟩
    have hle : entryIdeal (LinearMap.ker π) ≤ annIdeal R M := by
      rw [← hrad]
      exact (hasConstFiberRank_iff π hconst.1).mp hconst
    exact ⟨annIdeal R M, hrad, free_of_entryIdeal_le_annIdeal π hconst.1 hle⟩

/-! ### Part 4: Sharp non-reduced counterexample `ZMod 4 × ZMod 2` over `ℤ` -/

private lemma annIdeal_zmod4_zmod2 :
    annIdeal ℤ (ZMod 4 × ZMod 2) = Ideal.span {(4 : ℤ)} := by
  ext a
  rw [Ideal.mem_span_singleton]
  constructor
  · intro ha
    have h1 := ha ((1 : ZMod 4), (0 : ZMod 2))
    have h2 : (a : ZMod 4) = 0 := by
      have := congrArg Prod.fst h1
      simpa [zsmul_eq_mul] using this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).mp h2
  · rintro ⟨k, rfl⟩ ⟨x, y⟩
    ext
    · change ((4 * k : ℤ) • x) = 0
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      have h4 : (4 : ZMod 4) = 0 := by decide
      simp [h4]
    · change ((4 * k : ℤ) • y) = 0
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat]
      have h4 : (4 : ZMod 2) = 0 := by decide
      simp [h4]

private lemma exists_constFiberRank_zmod4_zmod2 :
    ∃ π : (Fin 2 → ℤ) →ₗ[ℤ] (ZMod 4 × ZMod 2), HasConstFiberRank π := by
  let π : (Fin 2 → ℤ) →ₗ[ℤ] (ZMod 4 × ZMod 2) :=
    { toFun := fun v => ((v 0 : ZMod 4), (v 1 : ZMod 2))
      map_add' := fun v₁ v₂ => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp [zsmul_eq_mul] }
  refine ⟨π, ?_, ?_⟩
  · rintro ⟨x, y⟩
    refine ⟨![(x.val : ℤ), (y.val : ℤ)], ?_⟩
    ext <;> simp [π]
  · intro P hprime hle v hv i
    have h4 : (4 : ℤ) ∈ P := hle (by rw [annIdeal_zmod4_zmod2]; exact Ideal.subset_span rfl)
    have h2 : (2 : ℤ) ∈ P := by
      have h22 : (2 : ℤ) * 2 ∈ P := by simpa using h4
      exact (hprime.mem_or_mem h22).elim id id
    rw [LinearMap.mem_ker] at hv
    fin_cases i
    · change v 0 ∈ P
      have hv0 : (v 0 : ZMod 4) = 0 := congrArg Prod.fst hv
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) 4).mp hv0
      rw [hk]
      exact P.mul_mem_right k h4
    · change v 1 ∈ P
      have hv1 : (v 1 : ZMod 2) = 0 := congrArg Prod.snd hv
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) 2).mp hv1
      rw [hk]
      exact P.mul_mem_right k h2

private lemma not_isFreeOverSubscheme_zmod4_zmod2 (r : ℕ) :
    ¬ IsFreeOverSubscheme ℤ (ZMod 4 × ZMod 2) r := by
  rintro ⟨I, ⟨e⟩⟩
  rcases r with _ | r
  · have h0 : e ((0 : ZMod 4), (1 : ZMod 2)) = e (0, 0) := Subsingleton.elim _ _
    have h1 := congrArg Prod.snd (e.injective h0)
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  · have hI : I = Ideal.span {(4 : ℤ)} :=
      (annIdeal_eq_of_equiv I (r + 1) (Nat.succ_pos r) ⟨e⟩).trans annIdeal_zmod4_zmod2
    let m : ZMod 4 × ZMod 2 := (0, 1)
    have h2m : (2 : ℤ) • m = 0 := by
      ext
      · change ((2 : ℤ) • (0 : ZMod 4)) = 0; simp
      · change ((2 : ℤ) • (1 : ZMod 2)) = 0; decide
    have h2em : (2 : ℤ) • e m = 0 := by rw [← map_smul, h2m, map_zero]
    have hdiv : ∀ i : Fin (r + 1), ∃ w : ℤ ⧸ I, (2 : ℤ) • w = e m i := by
      intro i
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e m i)
      have h2x : (2 : ℤ) * x ∈ I := by
        have hi := congrFun h2em i
        change (2 : ℤ) • e m i = 0 at hi
        rw [← hx, smul_mk, Ideal.Quotient.eq_zero_iff_mem] at hi
        exact hi
      rw [hI, Ideal.mem_span_singleton] at h2x
      obtain ⟨k, hk⟩ := h2x
      have hxk : x = 2 * k := by omega
      refine ⟨Ideal.Quotient.mk I k, ?_⟩
      rw [← hx, smul_mk, hxk]
    choose w hw using hdiv
    have h2w : (2 : ℤ) • w = e m := funext hw
    let n : ZMod 4 × ZMod 2 := e.symm w
    have h2n : (2 : ℤ) • n = m := by
      change (2 : ℤ) • e.symm w = m
      rw [← map_smul, h2w, e.symm_apply_apply]
    have hsnd : (2 : ℤ) • n.2 = (1 : ZMod 2) := congrArg Prod.snd h2n
    have hzero : (2 : ℤ) • n.2 = 0 := by
      rw [zsmul_eq_mul]
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hzero] at hsnd
    exact (by decide : (0 : ZMod 2) ≠ 1) hsnd

theorem OMA.solution : type_of% @OMA.S_mo_423142.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, annIdeal_zmod4_zmod2, exists_constFiberRank_zmod4_zmod2,
    not_isFreeOverSubscheme_zmod4_zmod2⟩
  · intro R M _ _ _ I r hr he
    exact annIdeal_eq_of_equiv I r hr he
  · intro R M _ _ _ r hr
    exact part2 r hr
  · intro R M _ _ _ r π hsurj
    exact hasConstFiberRank_iff π hsurj
  · intro R M _ _ _ r hr
    exact isFreeOverReducedSubvariety_iff r hr
