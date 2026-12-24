import OMAStatements.S_mo_479462

open OMA.S_mo_479462

open scoped nonZeroDivisors Real Matrix

namespace OMA.P_mo_479462

open NumberField

lemma addSubgroup_int_eq_zmultiples (S : AddSubgroup ℤ) :
    S = AddSubgroup.zmultiples (S.index : ℤ) := by
  let I : Ideal ℤ := AddSubgroup.toIntSubmodule S
  have hI : I = Ideal.span {Submodule.IsPrincipal.generator I} :=
    (Submodule.IsPrincipal.span_singleton_generator I).symm
  have hS : S = AddSubgroup.zmultiples (Submodule.IsPrincipal.generator I) := by
    ext x
    change x ∈ I ↔ _
    conv_lhs => rw [hI]
    rw [Ideal.mem_span_singleton, AddSubgroup.mem_zmultiples_iff, dvd_iff_exists_eq_mul_left]
    simp only [smul_eq_mul]
    exact exists_congr fun _ ↦ eq_comm
  rw [hS, Int.index_zmultiples, Int.zmultiples_natAbs]

lemma index_prod_inl_snd (H : AddSubgroup (ℤ × ℤ)) :
    (H.comap (AddMonoidHom.inl ℤ ℤ)).index * (H.map (AddMonoidHom.snd ℤ ℤ)).index = H.index := by
  have hker : (AddMonoidHom.snd ℤ ℤ).ker = (AddMonoidHom.inl ℤ ℤ).range := by
    ext ⟨x, y⟩
    change y = 0 ↔ ∃ a : ℤ, (a, (0 : ℤ)) = (x, y)
    exact ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, h⟩ ↦ (congrArg Prod.snd h).symm⟩
  have hmap : (H.map (AddMonoidHom.snd ℤ ℤ)).index = (H ⊔ (AddMonoidHom.snd ℤ ℤ).ker).index := by
    rw [AddSubgroup.index_map, AddMonoidHom.range_eq_top_of_surjective _ Prod.snd_surjective,
      AddSubgroup.index_top, mul_one]
  have hrel : (H.comap (AddMonoidHom.inl ℤ ℤ)).index =
      H.relIndex (H ⊔ (AddMonoidHom.snd ℤ ℤ).ker) := by
    rw [AddSubgroup.index_comap, ← hker, sup_comm, AddSubgroup.relIndex_sup_right]
  rw [hmap, hrel, AddSubgroup.relIndex_mul_index le_sup_left]

lemma closure_pair_eq_of_index_pos (H : AddSubgroup (ℤ × ℤ)) (hpos : 0 < H.index) :
    ∃ c : ℕ, c < (H.comap (AddMonoidHom.inl ℤ ℤ)).index ∧
      H = AddSubgroup.closure
        {(((H.comap (AddMonoidHom.inl ℤ ℤ)).index : ℤ), (0 : ℤ)),
         ((c : ℤ), ((H.map (AddMonoidHom.snd ℤ ℤ)).index : ℤ))} := by
  let d := (H.comap (AddMonoidHom.inl ℤ ℤ)).index
  let a := (H.map (AddMonoidHom.snd ℤ ℤ)).index
  have hda : d * a = H.index := index_prod_inl_snd H
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_right (hda.symm ▸ hpos)
  have hmap_eq : H.map (AddMonoidHom.snd ℤ ℤ) = AddSubgroup.zmultiples (a : ℤ) :=
    addSubgroup_int_eq_zmultiples _
  have hcomap_eq : H.comap (AddMonoidHom.inl ℤ ℤ) = AddSubgroup.zmultiples (d : ℤ) :=
    addSubgroup_int_eq_zmultiples _
  have ha_mem : (a : ℤ) ∈ H.map (AddMonoidHom.snd ℤ ℤ) := by
    rw [hmap_eq]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨⟨x, y⟩, hxy, hy⟩ := AddSubgroup.mem_map.mp ha_mem
  change y = (a : ℤ) at hy
  subst hy
  have hd0_mem : ((d : ℤ), (0 : ℤ)) ∈ H := by
    change (d : ℤ) ∈ H.comap (AddMonoidHom.inl ℤ ℤ)
    rw [hcomap_eq]
    exact AddSubgroup.mem_zmultiples _
  let c : ℕ := (x % (d : ℤ)).toNat
  have hd_int_pos : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
  have hc_nonneg : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x (ne_of_gt hd_int_pos)
  have hc_lt_int : x % (d : ℤ) < d := Int.emod_lt_of_pos x hd_int_pos
  have hc_coe : (c : ℤ) = x % (d : ℤ) := Int.toNat_of_nonneg hc_nonneg
  have hc_lt : c < d := Int.ofNat_lt.mp (hc_coe.symm ▸ hc_lt_int)
  have hca_mem : ((c : ℤ), (a : ℤ)) ∈ H := by
    have hsub : (x, (a : ℤ)) - (x / (d : ℤ)) • ((d : ℤ), (0 : ℤ)) = ((c : ℤ), (a : ℤ)) := by
      ext
      · rw [Prod.fst_sub, Prod.smul_fst, zsmul_eq_mul, Int.cast_id, hc_coe]
        dsimp only
        have hdiv := Int.emod_def x (d : ℤ)
        linarith
      · rw [Prod.snd_sub, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
        dsimp only
        ring
    rw [← hsub]
    exact H.sub_mem hxy (H.zsmul_mem hd0_mem _)
  refine ⟨c, hc_lt, le_antisymm ?_ ((AddSubgroup.closure_le H).mpr ?_)⟩
  · rintro ⟨u, v⟩ huv
    have hv_mem : v ∈ AddSubgroup.zmultiples (a : ℤ) := by
      rw [← hmap_eq]
      exact AddSubgroup.mem_map.mpr ⟨(u, v), huv, rfl⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hv_mem
    rw [smul_eq_mul] at hk
    have hu_mem : u - k * (c : ℤ) ∈ AddSubgroup.zmultiples (d : ℤ) := by
      rw [← hcomap_eq]
      change (u - k * (c : ℤ), (0 : ℤ)) ∈ H
      have heq : (u, v) - k • ((c : ℤ), (a : ℤ)) = (u - k * (c : ℤ), (0 : ℤ)) := by
        ext
        · rw [Prod.fst_sub, Prod.smul_fst, zsmul_eq_mul, Int.cast_id]
        · rw [Prod.snd_sub, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
          dsimp only
          linarith
      rw [← heq]
      exact H.sub_mem huv (H.zsmul_mem hca_mem k)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hu_mem
    rw [smul_eq_mul] at hm
    have heq : (u, v) = m • ((d : ℤ), (0 : ℤ)) + k • ((c : ℤ), (a : ℤ)) := by
      ext
      · rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, zsmul_eq_mul, zsmul_eq_mul,
          Int.cast_id, Int.cast_id]
        dsimp only
        linarith
      · rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd, zsmul_eq_mul, zsmul_eq_mul,
          Int.cast_id, Int.cast_id]
        dsimp only
        linarith
    rw [heq]
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_insert _ _)) m)
      (AddSubgroup.zsmul_mem _
        (AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))) k)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hd0_mem
    · exact hca_mem

lemma addSubgroup_prod_le_finite_and_card (B : ℕ) :
    Finite {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ B} ∧
      Nat.card {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ B} ≤ B * B := by
  let S := {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ B}
  let cOf (H : S) : ℕ := (closure_pair_eq_of_index_pos H.1 H.2.1).choose
  let φ : S → Fin B × Fin B := fun H ↦
    let d := (H.1.comap (AddMonoidHom.inl ℤ ℤ)).index
    let a := (H.1.map (AddMonoidHom.snd ℤ ℤ)).index
    have hda : d * a = H.1.index := index_prod_inl_snd H.1
    have hd_pos : 0 < d := Nat.pos_of_mul_pos_right (hda.symm ▸ H.2.1)
    have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (hda.symm ▸ H.2.1)
    have hc_lt : cOf H < d := (closure_pair_eq_of_index_pos H.1 H.2.1).choose_spec.1
    have hda_le : d * a ≤ B := hda ▸ H.2.2
    have hd_le : d ≤ B := le_trans (Nat.le_mul_of_pos_right d ha_pos) hda_le
    have hy_lt : (a - 1) * d + cOf H < B := by
      have h1 : (a - 1) * d + cOf H < (a - 1) * d + d := Nat.add_lt_add_left hc_lt _
      have h2 : (a - 1) * d + d = d * a := by
        rw [← add_one_mul (a - 1) d, show a - 1 + 1 = a from by omega, mul_comm]
      exact lt_of_lt_of_le (h2 ▸ h1) hda_le
    (⟨d - 1, by omega⟩, ⟨(a - 1) * d + cOf H, hy_lt⟩)
  have hφ_inj : Function.Injective φ := by
    intro H₁ H₂ hEq
    have h1 := congrArg (fun p : Fin B × Fin B ↦ p.1.val) hEq
    have h2 := congrArg (fun p : Fin B × Fin B ↦ p.2.val) hEq
    dsimp only [φ] at h1 h2
    set d₁ := (H₁.1.comap (AddMonoidHom.inl ℤ ℤ)).index
    set d₂ := (H₂.1.comap (AddMonoidHom.inl ℤ ℤ)).index
    set a₁ := (H₁.1.map (AddMonoidHom.snd ℤ ℤ)).index
    set a₂ := (H₂.1.map (AddMonoidHom.snd ℤ ℤ)).index
    have hd₁_pos : 0 < d₁ :=
      Nat.pos_of_mul_pos_right ((index_prod_inl_snd H₁.1).symm ▸ H₁.2.1)
    have hd₂_pos : 0 < d₂ :=
      Nat.pos_of_mul_pos_right ((index_prod_inl_snd H₂.1).symm ▸ H₂.2.1)
    have hd_eq : d₁ = d₂ := by omega
    have hc₁_lt : cOf H₁ < d₁ := (closure_pair_eq_of_index_pos H₁.1 H₁.2.1).choose_spec.1
    have hc₂_lt : cOf H₂ < d₂ := (closure_pair_eq_of_index_pos H₂.1 H₂.2.1).choose_spec.1
    rw [← hd_eq] at hc₂_lt h2
    have ha_eq : a₁ - 1 = a₂ - 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : a₁ - 1 + 1 ≤ a₂ - 1 := hlt
        have : (a₁ - 1) * d₁ + cOf H₁ < (a₂ - 1) * d₁ + cOf H₂ := by nlinarith
        omega
      · have hle : a₂ - 1 + 1 ≤ a₁ - 1 := hgt
        have : (a₂ - 1) * d₁ + cOf H₂ < (a₁ - 1) * d₁ + cOf H₁ := by nlinarith
        omega
    have ha₁_pos : 0 < a₁ :=
      Nat.pos_of_mul_pos_left ((index_prod_inl_snd H₁.1).symm ▸ H₁.2.1)
    have ha₂_pos : 0 < a₂ :=
      Nat.pos_of_mul_pos_left ((index_prod_inl_snd H₂.1).symm ▸ H₂.2.1)
    have ha_eq' : a₁ = a₂ := by omega
    have hc_eq : cOf H₁ = cOf H₂ := by
      rw [ha_eq] at h2
      omega
    apply Subtype.ext
    rw [(closure_pair_eq_of_index_pos H₁.1 H₁.2.1).choose_spec.2,
      (closure_pair_eq_of_index_pos H₂.1 H₂.2.1).choose_spec.2]
    change AddSubgroup.closure {((d₁ : ℤ), (0 : ℤ)), ((cOf H₁ : ℤ), (a₁ : ℤ))} =
      AddSubgroup.closure {((d₂ : ℤ), (0 : ℤ)), ((cOf H₂ : ℤ), (a₂ : ℤ))}
    rw [hd_eq, ha_eq', hc_eq]
  haveI : Finite S := Finite.of_injective φ hφ_inj
  refine ⟨inferInstance, ?_⟩
  calc Nat.card S ≤ Nat.card (Fin B × Fin B) := Nat.card_le_card_of_injective φ hφ_inj
    _ = B * B := by simp

end OMA.P_mo_479462

theorem OMA.solution : type_of% @OMA.S_mo_479462.main := by
  intro p hp hp4 K _ _ hdim ⟨x, hx⟩
  have hnrReal : NumberField.InfinitePlace.nrRealPlaces K = 0 := by
    classical
    rw [NumberField.InfinitePlace.nrRealPlaces, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_⟩
    let φ := NumberField.InfinitePlace.embedding_of_isReal hw
    have h1 : 0 ≤ (φ x) ^ 2 := sq_nonneg _
    have h2 : (φ x) ^ 2 = -(p : ℝ) := by
      rw [← map_pow, hx, map_neg, map_natCast]
    have h3 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    linarith
  have hnrComplex : NumberField.InfinitePlace.nrComplexPlaces K = 1 := by
    have hplaces := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  let m : ℕ := (p + 1) / 4
  have hm : 4 * m = p + 1 := by omega
  let ω : K := (1 + x) / 2
  have hω_sq : ω ^ 2 = ω - (m : K) := by
    have hmK : (4 : K) * (m : K) = (p : K) + 1 := by exact_mod_cast hm
    have h4 : (4 : K) * (ω ^ 2 - (ω - (m : K))) = 0 := by
      dsimp only [ω]
      calc (4 : K) * (((1 + x) / 2) ^ 2 - ((1 + x) / 2 - (m : K)))
          = x ^ 2 + (p : K) + (4 * (m : K) - ((p : K) + 1)) := by ring
        _ = 0 := by rw [hx, hmK]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  have hω_int : IsIntegral ℤ ω := by
    refine ⟨Polynomial.X ^ 2 - (Polynomial.X - Polynomial.C (m : ℤ)), ?_, ?_⟩
    · refine Polynomial.monic_X_pow_sub ?_
      have hdeg1 : (Polynomial.X : Polynomial ℤ).degree < (2 : ℕ) :=
        Polynomial.degree_X_le.trans_lt (by decide)
      have hdeg2 : (Polynomial.C (m : ℤ) : Polynomial ℤ).degree < (2 : ℕ) :=
        Polynomial.degree_C_le.trans_lt (by decide)
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hdeg1 hdeg2)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast, Int.cast_natCast]
      linear_combination hω_sq
  let ω₀ : NumberField.RingOfIntegers K := ⟨ω, hω_int⟩
  have hli : LinearIndependent ℚ ![(1 : K), ω] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hc
    by_cases hc1 : c 1 = 0
    · have hc0 : c 0 = 0 := by
        rw [hc1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hc
        exact (algebraMap ℚ K).injective (hc.trans (map_zero _).symm)
      fin_cases i <;> assumption
    · exfalso
      have hc1K : algebraMap ℚ K (c 1) ≠ 0 := by
        intro h0
        exact hc1 ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
      rw [Algebra.smul_def, mul_one, Algebra.smul_def] at hc
      have hω_rat : ω = algebraMap ℚ K (-(c 0 / c 1)) := by
        rw [map_neg, map_div₀, ← neg_div]
        refine (eq_div_iff hc1K).mpr ?_
        rw [mul_comm]
        linear_combination hc
      let q : ℚ := 2 * (-(c 0 / c 1)) - 1
      have hxq : x = algebraMap ℚ K q := by
        simp only [q, map_sub, map_mul, map_ofNat, map_one, ← hω_rat, ω]
        ring
      have hq2 : q ^ 2 = -(p : ℚ) := by
        apply (algebraMap ℚ K).injective
        rw [map_pow, ← hxq, hx, map_neg, map_natCast]
      have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
      linarith [sq_nonneg q]
  let bQ : Module.Basis (Fin 2) ℚ K :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [hdim, Fintype.card_fin])
  have hbQ0 : bQ 0 = 1 := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have hbQ1 : bQ 1 = ω := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have htr1 : Algebra.trace ℚ K (1 : K) = 2 := by
    have h := Algebra.trace_algebraMap_of_basis bQ 1
    simpa only [map_one, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using h
  have htrω : Algebra.trace ℚ K ω = 1 := by
    rw [Algebra.trace_eq_matrix_trace bQ ω, Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.diag_apply,
      Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
      hbQ0, hbQ1, mul_one, ← hbQ1, Module.Basis.repr_self]
    have hω_mul : bQ 1 * bQ 1 = (-(m : ℚ)) • bQ 0 + (1 : ℚ) • bQ 1 := by
      rw [hbQ0, hbQ1, ← pow_two, hω_sq, Algebra.smul_def, mul_one, one_smul,
        map_neg, map_natCast]
      ring
    rw [hω_mul, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  have htrω2 : Algebra.trace ℚ K (ω * ω) = 1 - 2 * (m : ℚ) := by
    have hω_mul : ω * ω = ω - (m : ℚ) • (1 : K) := by
      rw [← pow_two, hω_sq, Algebra.smul_def, mul_one, map_natCast]
    rw [hω_mul, map_sub, map_smul, htrω, htr1]
    ring
  have hdiscr_v : Algebra.discr ℚ ![(1 : K), ω] = -(p : ℚ) := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, mul_one, htr1, htrω, htrω2]
    have hmQ : (4 : ℚ) * (m : ℚ) = (p : ℚ) + 1 := by exact_mod_cast hm
    linarith
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)) = 2 := by
    rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis K),
      NumberField.RingOfIntegers.rank, hdim]
  let eIdx := Fintype.equivFinOfCardEq hcard_idx
  let b₀ : Module.Basis (Fin 2) ℤ (NumberField.RingOfIntegers K) :=
    (NumberField.RingOfIntegers.basis K).reindex eIdx
  let bQ₀ : Module.Basis (Fin 2) ℚ K :=
    (NumberField.integralBasis K).reindex eIdx
  let P : Matrix (Fin 2) (Fin 2) ℤ := fun i j ↦ b₀.repr (if j = 0 then 1 else ω₀) i
  have hvec : bQ₀ ᵥ* (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) = ![(1 : K), ω] := by
    ext j
    have hbQ₀_apply : ∀ i : Fin 2, bQ₀ i = algebraMap (NumberField.RingOfIntegers K) K (b₀ i) :=
      fun i ↦ by simp [bQ₀, b₀]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hbQ₀_apply]
    have hsum : ∑ i : Fin 2, algebraMap (NumberField.RingOfIntegers K) K (b₀ i) *
        algebraMap ℚ K (algebraMap ℤ ℚ (P i j)) =
        algebraMap (NumberField.RingOfIntegers K) K (∑ i : Fin 2, P i j • b₀ i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, mul_comm,
        ← IsScalarTower.algebraMap_apply ℤ ℚ K, ← IsScalarTower.algebraMap_apply ℤ _ K]
    rw [hsum]
    have hrepr : ∑ i : Fin 2, P i j • b₀ i = (if j = 0 then 1 else ω₀) := b₀.sum_repr _
    rw [hrepr]
    fin_cases j <;> rfl
  have hdiscr_dvd : P.det ^ 2 * NumberField.discr K = -(p : ℤ) := by
    have hQ : Algebra.discr ℚ ![(1 : K), ω] =
        (P.map (algebraMap ℤ ℚ)).det ^ 2 * Algebra.discr ℚ bQ₀ := by
      rw [← hvec, Algebra.discr_of_matrix_vecMul]
    have hbQ₀ : Algebra.discr ℚ bQ₀ = (NumberField.discr K : ℚ) := by
      dsimp only [bQ₀]
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
    have hdet : (P.map (algebraMap ℤ ℚ)).det = (P.det : ℚ) :=
      (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    rw [hdiscr_v, hbQ₀, hdet] at hQ
    exact Int.cast_injective (α := ℚ) (by simpa [eq_comm] using hQ)
  have hdiscr_le : (NumberField.discr K).natAbs ≤ p := by
    have hnat : P.det.natAbs ^ 2 * (NumberField.discr K).natAbs = p := by
      have := congrArg Int.natAbs hdiscr_dvd
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using this
    have hPne : P.det.natAbs ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hnat
      exact hp.ne_zero hnat.symm
    rw [← hnat]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hPne)
  let M_K : ℝ := (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
    ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ (Module.finrank ℚ K) *
      Real.sqrt |(NumberField.discr K : ℝ)|)
  let B : ℕ := Nat.floor M_K
  have hclass_le : NumberField.classNumber K ≤
      Nat.card {I : (Ideal (NumberField.RingOfIntegers K))⁰ //
        Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≤ B} := by
    let g : ClassGroup (NumberField.RingOfIntegers K) →
        {I : (Ideal (NumberField.RingOfIntegers K))⁰ //
          Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≤ B} := fun C ↦
      let hEx := NumberField.exists_ideal_in_class_of_norm_le C
      ⟨hEx.choose, Nat.le_floor hEx.choose_spec.2⟩
    have hg_inj : Function.Injective g := by
      intro C₁ C₂ hEq
      have hI : (g C₁).1 = (g C₂).1 := congrArg Subtype.val hEq
      have hc₁ := (NumberField.exists_ideal_in_class_of_norm_le C₁).choose_spec.1
      have hc₂ := (NumberField.exists_ideal_in_class_of_norm_le C₂).choose_spec.1
      rw [← hc₁, ← hc₂]
      exact congrArg ClassGroup.mk0 hI
    have hfin : Finite {I : (Ideal (NumberField.RingOfIntegers K))⁰ //
        Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≤ B} :=
      Ideal.finite_setOfPred_absNorm_le₀ B
    rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective g hg_inj
  let eAdd : NumberField.RingOfIntegers K ≃+ ℤ × ℤ :=
    { toFun := fun z ↦ (b₀.repr z 0, b₀.repr z 1)
      invFun := fun u ↦ u.1 • b₀ 0 + u.2 • b₀ 1
      left_inv := fun z ↦ by
        have h := b₀.sum_repr z
        rw [Fin.sum_univ_two] at h
        exact h
      right_inv := fun ⟨u, v⟩ ↦ by
        ext <;> (dsimp only; simp only [map_add, map_smul, map_zsmul, b₀.repr_self,
          Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_apply,
          smul_eq_mul, Fin.isValue]; simp)
      map_add' := fun z₁ z₂ ↦ by
        ext <;> simp }
  have ⟨hfinH, hcardH⟩ := OMA.P_mo_479462.addSubgroup_prod_le_finite_and_card B
  have hideal_le : Nat.card {I : (Ideal (NumberField.RingOfIntegers K))⁰ //
      Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≤ B} ≤
      Nat.card {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ B} := by
    let ψ : {I : (Ideal (NumberField.RingOfIntegers K))⁰ //
        Ideal.absNorm (I : Ideal (NumberField.RingOfIntegers K)) ≤ B} →
        {H : AddSubgroup (ℤ × ℤ) // 0 < H.index ∧ H.index ≤ B} := fun I ↦
      ⟨(I.1 : Ideal (NumberField.RingOfIntegers K)).toAddSubgroup.map eAdd.toAddMonoidHom, by
        rw [AddSubgroup.index_map_of_bijective eAdd.bijective, ← Ideal.absNorm_eq_index]
        exact ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.1, I.2⟩⟩
    have hψ_inj : Function.Injective ψ := by
      intro I₁ I₂ hEq
      have hSub : (ψ I₁).1 = (ψ I₂).1 := congrArg Subtype.val hEq
      dsimp only [ψ] at hSub
      apply Subtype.ext
      apply Subtype.ext
      ext z
      have hz := SetLike.ext_iff.mp hSub (eAdd z)
      simpa [AddSubgroup.mem_map] using hz
    exact Nat.card_le_card_of_injective ψ hψ_inj
  have hBB_lt : B * B < p := by
    have hM_le : M_K ≤ (2 / Real.pi) * Real.sqrt p := by
      dsimp only [M_K]
      rw [hnrComplex, hdim, pow_one]
      have hfac : ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 2 := by norm_num
      rw [hfac]
      have hsq : Real.sqrt |(NumberField.discr K : ℝ)| ≤ Real.sqrt p := by
        apply Real.sqrt_le_sqrt
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hdiscr_le
      have hpi : 0 ≤ 4 / Real.pi := by positivity
      calc (4 / Real.pi) * (1 / 2 * Real.sqrt |(NumberField.discr K : ℝ)|)
          = (2 / Real.pi) * Real.sqrt |(NumberField.discr K : ℝ)| := by ring
        _ ≤ (2 / Real.pi) * Real.sqrt p := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_real
    have hB_lt : (B : ℝ) < (2 / 3) * Real.sqrt p := by
      have hfloor : (B : ℝ) ≤ M_K := Nat.floor_le (by positivity)
      have hpi_lt : 2 / Real.pi < 2 / 3 := by
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.pi_gt_three
      have hM_lt : (2 / Real.pi) * Real.sqrt p < (2 / 3) * Real.sqrt p :=
        mul_lt_mul_of_pos_right hpi_lt hsqrt_pos
      linarith
    have hB_nonneg : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hB2_lt : (B : ℝ) ^ 2 < ((2 / 3) * Real.sqrt p) ^ 2 := by
      nlinarith
    have hrhs : ((2 / 3) * Real.sqrt p) ^ 2 = (4 / 9 : ℝ) * p := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hp_real)]
      norm_num
    rw [hrhs] at hB2_lt
    have hB2_lt_p : (B : ℝ) ^ 2 < p := by linarith
    exact_mod_cast (show ((B * B : ℕ) : ℝ) < p by push_cast; linarith)
  have hclass_lt : NumberField.classNumber K < p :=
    lt_of_le_of_lt (hclass_le.trans (hideal_le.trans hcardH))
      hBB_lt
  exact Nat.not_dvd_of_pos_of_lt (NumberField.classNumber_pos K) hclass_lt
