import OMAStatements.S_mo_362157

open IsLocalRing Subgroup
open scoped Padic MatrixGroups commutatorElement NNReal Topology

noncomputable section

private theorem finiteField_aut_comm {k : Type*} [Field k] [Finite k]
    (a b : RingAut k) : a * b = b * a := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := kˣ)
  let a' : kˣ →* kˣ := Units.map a.toMonoidHom
  let b' : kˣ →* kˣ := Units.map b.toMonoidHom
  obtain ⟨i, hi⟩ := hu (a' u)
  obtain ⟨j, hj⟩ := hu (b' u)
  have h : a' (b' u) = b' (a' u) := by
    rw [← hj, ← hi, map_zpow, map_zpow, ← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm i j]
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨n, hn⟩ := hu (Units.mk0 x hx)
  have hn' : a' (b' (Units.mk0 x hx)) = b' (a' (Units.mk0 x hx)) := by
    rw [← hn, map_zpow, map_zpow, map_zpow, map_zpow, h]
  exact congrArg Units.val hn'

section Filtration

variable {R D : Type*} [CommRing R] [IsLocalRing R] [Group D]

private theorem preserves_pow (a : RingAut R) {k : ℕ} {x : R}
    (hx : x ∈ (maximalIdeal R) ^ k) : a x ∈ (maximalIdeal R) ^ k := by
  have h := Ideal.mem_map_of_mem a.toRingHom hx
  rwa [Ideal.map_pow, IsLocalRing.map_maximalIdeal_of_surjective _ a.surjective] at h

/-- The difference from the identity raises each ideal power by at least `n`. -/
private def shifts (ρ : D →* RingAut R) (n : ℕ) : Subgroup D where
  carrier := {g | ∀ (k : ℕ) (x : R), x ∈ (maximalIdeal R) ^ k → ρ g x - x ∈ (maximalIdeal R) ^ (k + n)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb k x hx
    rw [map_mul]
    change ρ a (ρ b x) - x ∈ (maximalIdeal R) ^ (k + n)
    have h := ((maximalIdeal R) ^ (k + n)).add_mem (ha k (ρ b x) (preserves_pow (ρ b) hx)) (hb k x hx)
    rwa [sub_add_sub_cancel] at h
  inv_mem' := by
    intro a ha k x hx
    have h := ((maximalIdeal R) ^ (k + n)).neg_mem (ha k (ρ a⁻¹ x) (preserves_pow (ρ a⁻¹) hx))
    have hadd : ρ a (ρ a⁻¹ x) = x := by
      change (ρ a * ρ a⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    change ρ a⁻¹ x - x ∈ (maximalIdeal R) ^ (k + n)
    rwa [hadd, neg_sub] at h

private theorem commutator_mem_shifts (ρ : D →* RingAut R) (n : ℕ) (a b : D)
    (h : ∀ (k : ℕ) (x : R), x ∈ (maximalIdeal R) ^ k →
      ρ a (ρ b x) - ρ b (ρ a x) ∈ (maximalIdeal R) ^ (k + n)) :
    ⁅a, b⁆ ∈ shifts ρ n := by
  intro k x hx
  have h' := h k (ρ ((b * a)⁻¹) x) (preserves_pow (ρ ((b * a)⁻¹)) hx)
  change ((ρ a * ρ b) * ρ ((b * a)⁻¹)) x - ((ρ b * ρ a) * ρ ((b * a)⁻¹)) x ∈ _ at h'
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one] at h'
  simpa only [commutatorElement_def, mul_inv_rev, ← mul_assoc, RingAut.one_apply] using h'

private theorem commutator_shifts (ρ : D →* RingAut R) {n : ℕ} (hn : 1 ≤ n) :
    ⁅shifts ρ n, shifts ρ n⁆ ≤ shifts ρ (n + 1) := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  apply commutator_mem_shifts
  intro k x hx
  change ∀ (j : ℕ) (y : R), y ∈ (maximalIdeal R) ^ j → ρ a y - y ∈ (maximalIdeal R) ^ (j + n) at ha
  change ∀ (j : ℕ) (y : R), y ∈ (maximalIdeal R) ^ j → ρ b y - y ∈ (maximalIdeal R) ^ (j + n) at hb
  have h := ((maximalIdeal R) ^ ((k + n) + n)).sub_mem
    (ha (k + n) _ (hb k x hx)) (hb (k + n) _ (ha k x hx))
  rw [map_sub, map_sub] at h
  convert Ideal.pow_le_pow_right (show k + (n + 1) ≤ (k + n) + n by omega) h using 1
  ring

/-- Congruence on the residue field makes the actions on each graded piece commute. -/
private theorem commutator_residue_shifts (ρ : D →* RingAut R) (π : R)
    (hπ : (maximalIdeal R) = Ideal.span {π})
    (hres : ∀ (g : D) (x : R), residue R (ρ g x) = residue R x) :
    commutator D ≤ shifts ρ 1 := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  apply commutator_mem_shifts
  intro k x hx
  have hspan : (maximalIdeal R) ^ k = Ideal.span {π ^ k} := by rw [hπ, Ideal.span_singleton_pow]
  have hp : π ^ k ∈ (maximalIdeal R) ^ k := hspan ▸ Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ : π ^ k ∣ ρ a (π ^ k) :=
    Ideal.mem_span_singleton.mp (hspan ▸ preserves_pow (ρ a) hp)
  obtain ⟨v, hv⟩ : π ^ k ∣ ρ b (π ^ k) :=
    Ideal.mem_span_singleton.mp (hspan ▸ preserves_pow (ρ b) hp)
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (hspan ▸ hx)
  have h : u * ρ a (v * ρ b z) - v * ρ b (u * ρ a z) ∈ (maximalIdeal R) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := (maximalIdeal R)) _ _).mp
    change residue R _ = residue R _
    simp only [map_mul, hres]
    ring
  have hab : ρ a (ρ b (π ^ k * z)) = π ^ k * (u * ρ a (v * ρ b z)) := by
    rw [map_mul (ρ b), hv, mul_assoc, map_mul (ρ a), hu, mul_assoc]
  have hba : ρ b (ρ a (π ^ k * z)) = π ^ k * (v * ρ b (u * ρ a z)) := by
    rw [map_mul (ρ a), hu, mul_assoc, map_mul (ρ b), hv, mul_assoc]
  rw [pow_succ]
  rw [hab, hba, ← mul_sub]
  exact Ideal.mul_mem_mul hp h

end Filtration

section DiscreteValuationRing

variable {R D : Type*} [CommRing R] [Group D]

/-- A perfect group acting on a DVR with finite residue field acts trivially. -/
private theorem perfect_trivial_dvr [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] (ρ : D →* RingAut R) (hperfect : commutator D = ⊤) :
    ∀ g : D, ρ g = 1 := by
  let f := (ResidueField.mapAut (R := R)).comp ρ
  have hker : commutator D ≤ f.ker := by
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact finiteField_aut_comm _ _
  have hres (g : D) (x : R) : residue R (ρ g x) = residue R x := by
    have hg : f g = 1 := hker (hperfect ▸ Subgroup.mem_top g)
    exact congrArg (fun e : RingAut (ResidueField R) => e (residue R x)) hg
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hshifts (n : ℕ) : (⊤ : Subgroup D) ≤ shifts ρ (n + 1) := by
    induction n with
    | zero =>
      rw [← hperfect]
      exact commutator_residue_shifts ρ π hπ.maximalIdeal_eq hres
    | succ n ih =>
      rw [← hperfect, commutator_def]
      exact (Subgroup.commutator_mono ih ih).trans (commutator_shifts ρ (by omega))
  intro g
  ext x
  change ρ g x = x
  apply sub_eq_zero.mp
  apply (inferInstance : IsHausdorff (maximalIdeal R) R).haus
  intro n
  have hs : g ∈ shifts ρ (n + 1) := hshifts n (Subgroup.mem_top g)
  have h : ρ g x - x ∈ (maximalIdeal R) ^ (n + 1) := by
    simpa only [Nat.zero_add] using hs 0 x (by simp)
  simpa only [SModEq.zero, ← Ideal.one_eq_top, smul_eq_mul, mul_one] using
    Ideal.pow_le_pow_right n.le_succ h

private theorem finite_group_solvable_of_dvr [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [Finite D] (ρ : D →* RingAut R) (hinj : Function.Injective ρ) :
    Group.IsSolvable D := by
  apply Group.isSolvable_iff_commutator_lt.mpr
  intro H hH
  refine lt_of_le_of_ne H.commutator_le_self fun heq => hH ?_
  have hperfect : commutator H = ⊤ := by
    apply (Subgroup.map_injective H.subtype_injective)
    rw [H.map_subtype_commutator, ← MonoidHom.range_eq_map, H.range_subtype, heq]
  apply le_antisymm _ bot_le
  intro g hg
  have h := perfect_trivial_dvr (ρ.comp H.subtype) hperfect ⟨g, hg⟩
  exact Subgroup.mem_bot.mpr (hinj (by simpa using h))

end DiscreteValuationRing

section Valuation

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private def integerAut (v : Valuation F ℝ≥0)
    (hv : ∀ (σ : F ≃ₐ[K] F) (x : F), v (σ x) = v x) :
    (F ≃ₐ[K] F) →* RingAut v.integer where
  toFun σ :=
    { toFun := fun x => ⟨σ x, by change v (σ x) ≤ 1; rw [hv]; exact x.property⟩
      invFun := fun x => ⟨σ.symm x, by change v (σ.symm x) ≤ 1; rw [hv]; exact x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : F) (y : F))
      map_add' := fun x y => Subtype.ext (map_add σ (x : F) (y : F)) }
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem integerAut_injective (v : Valuation F ℝ≥0)
    (hv : ∀ (σ : F ≃ₐ[K] F) (x : F), v (σ x) = v x) :
    Function.Injective (integerAut v hv) := by
  intro a b h
  ext x
  have hOn (y : F) (hy : v y ≤ 1) : a y = b y :=
    congrArg Subtype.val (DFunLike.congr_fun h (⟨y, hy⟩ : v.integer))
  by_cases hx : v x ≤ 1
  · exact hOn x hx
  · have hy : v x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hx))
    simpa only [map_inv₀, inv_inj] using hOn x⁻¹ hy

end Valuation

/-- The extended p-adic norm yields a compact valuation ring on a finite extension. -/
private theorem padic_finite_aut_solvable (p : ℕ) [hp : Fact p.Prime] {L : Type*}
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] : Group.IsSolvable (L ≃ₐ[ℚ_[p]] L) := by
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  let : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := L))
  let : Valued L ℝ≥0 := NormedField.toValued
  let v : Valuation L ℝ≥0 := Valued.v
  let : v.RankLeOne := inferInstanceAs (NormedField.valuation (K := L)).RankLeOne
  have hvp : ‖(p : L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), norm_algebraMap']
    exact Padic.norm_p_lt_one
  let : v.RankOne := Valuation.RankLeOne.rankOne_of_exists v (by
    refine ⟨(p : L), ?_, ?_⟩
    · rw [← map_natCast (algebraMap ℚ_[p] L), ne_eq, map_eq_zero, Nat.cast_eq_zero]
      exact hp.out.ne_zero
    · intro h
      have h' : ‖(p : L)‖ = 1 := congrArg NNReal.toReal h
      exact hvp.ne h')
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : CompactSpace v.integer := isCompact_iff_compactSpace.mp (by
    have heq : (v.integer : Set L) = Metric.closedBall 0 1 := by
      ext x
      change ‖x‖₊ ≤ 1 ↔ dist x 0 ≤ 1
      rw [dist_zero_right]
      exact NNReal.coe_le_coe.symm
    rw [heq]
    exact isCompact_closedBall _ _)
  have hv : ∀ (σ : L ≃ₐ[ℚ_[p]] L) (x : L), v (σ x) = v x := by
    intro σ x
    apply NNReal.eq
    exact (spectralNorm_eq_of_equiv σ x).symm
  have hLocal := (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := L) (Γ₀ := ℝ≥0)).mp (inferInstance : CompactSpace v.integer)
  let : IsDiscreteValuationRing v.integer := hLocal.2.1
  let : Finite (ResidueField v.integer) := hLocal.2.2
  exact finite_group_solvable_of_dvr (integerAut v hv) (integerAut_injective v hv)

/-- A continuous discrete quotient factors through a finite Galois subextension. -/
private theorem continuous_quotient_solvable (p : ℕ) [Fact p.Prime] {K E : Type*}
    [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field E] [Algebra K E] [IsGalois K E] {D : Type*} [Group D]
    [TopologicalSpace D] [DiscreteTopology D] (f : (E ≃ₐ[K] E) →* D)
    (hf : Continuous f) (hfs : Function.Surjective f) : Group.IsSolvable D := by
  have hopen : IsOpen (f.ker : Set (E ≃ₐ[K] E)) :=
    (isOpen_discrete ({1} : Set D)).preimage hf
  obtain ⟨L, hfin, hnormal, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K E _).mp
      (hopen.mem_nhds (f.ker.one_mem))
  let r : (E ≃ₐ[K] E) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hrs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective E
  have hle : r.ker ≤ f.ker := by rwa [show r.ker = L.fixingSubgroup from L.restrictNormalHom_ker]
  let g := r.liftOfSurjective hrs ⟨f, hle⟩
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := hfs y
    exact ⟨r x, by simp [g]⟩
  let : Algebra ℚ_[p] E := ((algebraMap K E).comp (algebraMap ℚ_[p] K)).toAlgebra
  let : IsScalarTower ℚ_[p] K E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] K L
  let : Group.IsSolvable (L ≃ₐ[ℚ_[p]] L) := padic_finite_aut_solvable p
  let : Group.IsSolvable (L ≃ₐ[K] L) :=
    Group.isSolvable_of_isSolvable_injective (AlgEquiv.restrictScalarsHom_injective ℚ_[p])
  exact Group.isSolvable_of_surjective hgs

private theorem continuous_padic_reduction (p : ℕ) [Fact p.Prime] :
    Continuous (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
  apply continuous_of_continuousAt_zero (PadicInt.toZMod : ℤ_[p] →+* ZMod p).toAddMonoidHom
  rw [ContinuousAt, map_zero, nhds_discrete (ZMod p), Filter.tendsto_pure]
  have hset : {x : ℤ_[p] | PadicInt.toZMod x = 0} = {x : ℤ_[p] | ‖x‖ < 1} := by
    ext x
    change PadicInt.toZMod x = 0 ↔ ‖x‖ < 1
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
  change {x : ℤ_[p] | PadicInt.toZMod x = 0} ∈ 𝓝 0
  rw [hset]
  exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)

private theorem sl2_map_surjective {R F : Type*} [CommRing R] [Field F] (f : R →+* F)
    (hf : Function.Surjective f) : Function.Surjective (Matrix.SpecialLinearGroup.map (n := Fin 2) f) := by
  apply Matrix.SL2.transvection_induction
  · intro i j hij c
    obtain ⟨a, rfl⟩ := hf c
    refine ⟨Matrix.SpecialLinearGroup.transvection hij a, ?_⟩
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.transvection_coe,
      map_add, map_one, RingHom.mapMatrix_apply, Matrix.map_single]
  · intro A B
    rintro ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨X * Y, map_mul _ _ _⟩

private theorem not_solvable_sl2_five : ¬ Group.IsSolvable (SL(2, ZMod 5)) := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Nontrivial (SL(2, ZMod 5)) := by
    refine ⟨⟨Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1, 1, ?_⟩⟩
    intro heq
    have h01 := congrArg (fun A : SL(2, ZMod 5) => A 0 1) heq
    have hone : (1 : ZMod 5) = 0 := by
      simpa only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.single_apply_same,
        zero_add] using h01
    exact (by decide : (1 : ZMod 5) ≠ 0) hone
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (SL(2, ZMod 5))
  rw [Matrix.SL2.commutator_eq_top (a := (2 : ZMod 5)) (by decide) (by decide)] at hlt
  exact (lt_irrefl _) hlt

private theorem not_realizable_sl2_five [Fact (Nat.Prime 5)] {K E : Type*}
    [Field K] [Algebra ℚ_[5] K] (hK : FiniteDimensional ℚ_[5] K)
    [Field E] [Algebra K E] [IsGalois K E]
    (e : (E ≃ₐ[K] E) ≃ₜ* (⊤ : OpenSubgroup (SL(2, ℤ_[5])))) : False := by
  let r := Matrix.SpecialLinearGroup.map (n := Fin 2) (PadicInt.toZMod (p := 5))
  let f := r.comp ((⊤ : OpenSubgroup (SL(2, ℤ_[5]))).toSubgroup.subtype.comp e.toMulEquiv.toMonoidHom)
  have hfc : Continuous f :=
    (continuous_padic_reduction 5).specialLinearGroup_map.comp (continuous_subtype_val.comp e.continuous)
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := sl2_map_surjective (PadicInt.toZMod (p := 5))
      (ZMod.ringHom_surjective _) y
    refine ⟨e.symm ⟨x, trivial⟩, ?_⟩
    change r (e (e.symm ⟨x, trivial⟩)).1 = r x
    rw [e.apply_symm_apply]
  exact not_solvable_sl2_five (continuous_quotient_solvable 5 f hfc hfs)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362157.main) := by
  intro h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨E, hE, eAlg, eGal, ⟨e⟩⟩ := h 5 (ULift ℚ_[5])
    (ULift.algEquiv (R := ℚ_[5]) (A := ℚ_[5])).symm.toLinearEquiv.finiteDimensional ⊤
  exact not_realizable_sl2_five
    (ULift.algEquiv (R := ℚ_[5]) (A := ℚ_[5])).symm.toLinearEquiv.finiteDimensional e
