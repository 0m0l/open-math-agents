import OMAStatements.S_mo_386701

namespace OMA.S_mo_386701.Proof

open MeasureTheory ValuativeRel Filter Topology Set Function
open scoped ENNReal NNReal Pointwise WithZero

section LocalFieldBasics

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma one_lt_card_residueField : 1 < Nat.card 𝓀[F] :=
  Finite.one_lt_card

private lemma card_residueField_pos : 0 < (Nat.card 𝓀[F] : ℝ) := by
  exact_mod_cast (lt_trans zero_lt_one (one_lt_card_residueField (F := F)))

private lemma one_lt_card_residueField_real : 1 < (Nat.card 𝓀[F] : ℝ) := by
  exact_mod_cast one_lt_card_residueField (F := F)

private lemma card_residueField_ne_zero : (Nat.card 𝓀[F] : ℝ) ≠ 0 :=
  (card_residueField_pos (F := F)).ne'

private lemma zpow_sum_of_ne_zero {x : ℝ} (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

private lemma normalizedAbs_zero : normalizedAbs F 0 = 0 := by
  simp [normalizedAbs]

private lemma normalizedAbs_of_ne_zero {x : F} (hx : x ≠ 0) :
    normalizedAbs F x = (Nat.card 𝓀[F] : ℝ) ^
      WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F x)) := by
  simp [normalizedAbs, hx]

private lemma normalizedAbs_pos {x : F} (hx : x ≠ 0) : 0 < normalizedAbs F x := by
  rw [normalizedAbs_of_ne_zero hx]
  exact zpow_pos (card_residueField_pos (F := F)) _

private lemma normalizedAbs_nonneg (x : F) : 0 ≤ normalizedAbs F x := by
  by_cases hx : x = 0
  · simp [hx, normalizedAbs_zero]
  · exact (normalizedAbs_pos hx).le

private lemma normalizedAbs_one : normalizedAbs F 1 = 1 := by
  rw [normalizedAbs_of_ne_zero one_ne_zero]
  simp

private lemma normalizedAbs_mul (x y : F) :
    normalizedAbs F (x * y) = normalizedAbs F x * normalizedAbs F y := by
  by_cases hx : x = 0
  · simp [hx, normalizedAbs_zero]
  by_cases hy : y = 0
  · simp [hy, normalizedAbs_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [normalizedAbs_of_ne_zero hxy, normalizedAbs_of_ne_zero hx, normalizedAbs_of_ne_zero hy]
  rw [map_mul, map_mul]
  have hvx : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F x) ≠ 0 := by
    simp [hx]
  have hvy : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F y) ≠ 0 := by
    simp [hy]
  rw [WithZero.log_mul hvx hvy, zpow_add₀ (card_residueField_ne_zero (F := F))]

private lemma normalizedAbs_neg (x : F) : normalizedAbs F (-x) = normalizedAbs F x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [normalizedAbs_of_ne_zero (neg_ne_zero.mpr hx), normalizedAbs_of_ne_zero hx,
    Valuation.map_neg]

private lemma normalizedAbs_inv (x : F) : normalizedAbs F x⁻¹ = (normalizedAbs F x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, normalizedAbs_zero]
  have h := normalizedAbs_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, normalizedAbs_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma normalizedAbs_div (x y : F) :
    normalizedAbs F (x / y) = normalizedAbs F x / normalizedAbs F y := by
  rw [div_eq_mul_inv, normalizedAbs_mul, normalizedAbs_inv, div_eq_mul_inv]

private lemma normalizedAbs_pow (x : F) (n : ℕ) : normalizedAbs F (x ^ n) = normalizedAbs F x ^ n := by
  induction n with
  | zero => simp [normalizedAbs_one]
  | succ k ih => rw [pow_succ, pow_succ, normalizedAbs_mul, ih]

private lemma normalizedAbs_zpow (x : F) (n : ℤ) : normalizedAbs F (x ^ n) = normalizedAbs F x ^ n := by
  cases n with
  | ofNat k => simp [normalizedAbs_pow]
  | negSucc k => simp [zpow_negSucc, normalizedAbs_inv, normalizedAbs_pow]

private lemma normalizedAbs_prod {ι : Type*} (s : Finset ι) (f : ι → F) :
    normalizedAbs F (∏ i ∈ s, f i) = ∏ i ∈ s, normalizedAbs F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normalizedAbs_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, normalizedAbs_mul, ih]

private lemma normalizedAbs_le_iff {x y : F} :
    normalizedAbs F x ≤ normalizedAbs F y ↔ valuation F x ≤ valuation F y := by
  by_cases hx : x = 0
  · subst hx
    simp [normalizedAbs_zero, normalizedAbs_nonneg]
  by_cases hy : y = 0
  · subst hy
    simp only [normalizedAbs_zero, map_zero, le_zero_iff]
    constructor
    · intro h
      exfalso
      exact not_le_of_gt (normalizedAbs_pos hx) h
    · intro h
      exfalso
      exact hx ((Valuation.zero_iff _).mp h)
  rw [normalizedAbs_of_ne_zero hx, normalizedAbs_of_ne_zero hy]
  rw [zpow_le_zpow_iff_right₀ (one_lt_card_residueField_real (F := F))]
  have hvx : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F x) ≠ 0 := by
    simp [hx]
  have hvy : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F y) ≠ 0 := by
    simp [hy]
  rw [WithZero.log_le_log hvx hvy]
  exact map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)

private lemma normalizedAbs_lt_iff {x y : F} :
    normalizedAbs F x < normalizedAbs F y ↔ valuation F x < valuation F y := by
  rw [lt_iff_not_ge, lt_iff_not_ge, normalizedAbs_le_iff]

private lemma normalizedAbs_le_one_iff {x : F} :
    normalizedAbs F x ≤ 1 ↔ x ∈ 𝒪[F] := by
  rw [← normalizedAbs_one (F := F), normalizedAbs_le_iff, map_one]
  rfl

private lemma normalizedAbs_add_le (x y : F) :
    normalizedAbs F (x + y) ≤ max (normalizedAbs F x) (normalizedAbs F y) := by
  rcases le_total (valuation F x) (valuation F y) with h | h
  · rw [le_max_iff]
    right
    rw [normalizedAbs_le_iff]
    exact (Valuation.map_add_le_max' (valuation F) x y).trans (max_le h le_rfl)
  · rw [le_max_iff]
    left
    rw [normalizedAbs_le_iff]
    exact (Valuation.map_add_le_max' (valuation F) x y).trans (max_le le_rfl h)

private lemma normalizedAbs_add_eq_of_lt {x y : F} (h : normalizedAbs F y < normalizedAbs F x) :
    normalizedAbs F (x + y) = normalizedAbs F x := by
  apply le_antisymm
  · exact (normalizedAbs_add_le x y).trans (max_le le_rfl h.le)
  · have h1 : normalizedAbs F x ≤ max (normalizedAbs F (x + y)) (normalizedAbs F (-y)) := by
      simpa using normalizedAbs_add_le (x + y) (-y)
    rw [normalizedAbs_neg] at h1
    rcases le_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le_of_gt h)

private lemma valueGroupWithZeroIsoInt_uniformizer {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t}) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F (t : F)) =
      WithZero.exp (-1 : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  have ht_not_unit : ¬ IsUnit t := ht_irr.not_isUnit
  have hvt_lt_one : valuation F (t : F) < 1 := by
    have hle : valuation F (t : F) ≤ 1 := t.2
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply ht_not_unit
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mpr heq
  have het_ne : e (valuation F (t : F)) ≠ 0 := by simp [e, ht_ne]
  have het_lt : e (valuation F (t : F)) < 1 := by
    rw [← map_one e]
    exact e.strictMono hvt_lt_one
  have hlog_lt : WithZero.log (e (valuation F (t : F))) < 0 := by
    have h1 : WithZero.log (1 : ℤᵐ⁰) = 0 := WithZero.log_one
    rw [← h1, WithZero.log_lt_log het_ne one_ne_zero]
    exact het_lt
  obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (K := F) (e.symm (WithZero.exp (-1 : ℤ)))
  have hvy_lt_one : valuation F y < 1 := by
    rw [hy, ← map_one e.symm]
    apply e.symm.strictMono
    show WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ)
    rw [WithZero.exp_lt_exp]
    omega
  have hy_mem : y ∈ 𝒪[F] := hvy_lt_one.le
  have hy_not_unit : ¬ IsUnit (⟨y, hy_mem⟩ : 𝒪[F]) := by
    intro hu
    have := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mp hu
    exact hvy_lt_one.ne this
  have hy_max : (⟨y, hy_mem⟩ : 𝒪[F]) ∈ IsLocalRing.maximalIdeal 𝒪[F] :=
    (IsLocalRing.mem_maximalIdeal _).mpr hy_not_unit
  rw [ht, Ideal.mem_span_singleton] at hy_max
  obtain ⟨r, hr⟩ := hy_max
  have hy_eq : y = (t : F) * (r : F) := congrArg Subtype.val hr
  have hle_t : valuation F y ≤ valuation F (t : F) := by
    rw [hy_eq, map_mul]
    calc valuation F (t : F) * valuation F (r : F)
        ≤ valuation F (t : F) * 1 := mul_le_mul_right r.2 _
      _ = valuation F (t : F) := mul_one _
  have hexp_le : WithZero.exp (-1 : ℤ) ≤ e (valuation F (t : F)) := by
    have := (map_le_map_iff e).mpr hle_t
    simpa [hy, e] using this
  have hlog_ge : -1 ≤ WithZero.log (e (valuation F (t : F))) := by
    have := (WithZero.log_le_log (by simp) het_ne).mpr hexp_le
    simpa using this
  have hlog_eq : WithZero.log (e (valuation F (t : F))) = -1 := by omega
  rw [← WithZero.exp_log het_ne, hlog_eq]

private lemma normalizedAbs_uniformizer {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t}) :
    normalizedAbs F (t : F) = (Nat.card 𝓀[F] : ℝ)⁻¹ := by
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  rw [normalizedAbs_of_ne_zero ht_ne, valueGroupWithZeroIsoInt_uniformizer ht,
    WithZero.log_exp, zpow_neg_one]

private lemma normalizedAbs_unit_eq_one (u : 𝒪[F]ˣ) : normalizedAbs F (u.1 : F) = 1 := by
  have hu_val : valuation F (u.1 : F) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mp u.isUnit
  have hu_ne : (u.1 : F) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hu_val
    exact zero_ne_one hu_val
  rw [normalizedAbs_of_ne_zero hu_ne, hu_val, map_one, WithZero.log_one, zpow_zero]

private lemma exists_zpow_mul_unit {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t}) {x : F} (hx : x ≠ 0) :
    ∃ (k : ℤ) (u : 𝒪[F]ˣ), x = (t : F) ^ k * (u : F) := by
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let k : ℤ := -WithZero.log (e (valuation F x))
  have hvx_ne : e (valuation F x) ≠ 0 := by simp [e, hx]
  have hval : valuation F ((t : F) ^ (-k) * x) = 1 := by
    apply e.injective
    change e (valuation F ((t : F) ^ (-k) * x)) = e 1
    have het : e (valuation F (t : F)) = WithZero.exp (-1 : ℤ) :=
      valueGroupWithZeroIsoInt_uniformizer ht
    have hmul : e (valuation F ((t : F) ^ (-k) * x)) =
        e (valuation F (t : F)) ^ (-k) * e (valuation F x) := by
      simp [map_mul, map_zpow₀]
    rw [hmul, map_one, het, ← WithZero.exp_log hvx_ne]
    simp [k, ← WithZero.exp_zsmul]
  have hmem : (t : F) ^ (-k) * x ∈ 𝒪[F] := le_of_eq hval
  have hu : IsUnit (⟨(t : F) ^ (-k) * x, hmem⟩ : 𝒪[F]) :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation F))).mpr hval
  refine ⟨k, hu.unit, ?_⟩
  change x = (t : F) ^ k * ((t : F) ^ (-k) * x)
  rw [← mul_assoc, ← zpow_add₀ ht_ne, add_neg_cancel, zpow_zero, one_mul]

private lemma t2Space_localField : T2Space F := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  rw [Filter.disjoint_iff]
  have hne : valuation F (x - y) ≠ 0 := by simp [sub_ne_zero.mpr hxy]
  let γ : (ValueGroupWithZero F)ˣ := Units.mk0 (valuation F (x - y)) hne
  refine ⟨{ z | valuation F (z - x) < γ },
    (IsValuativeTopology.mem_nhds_iff').mpr ⟨γ, Subset.rfl⟩,
    { z | valuation F (z - y) < γ },
    (IsValuativeTopology.mem_nhds_iff').mpr ⟨γ, Subset.rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hdiff : x - y = (z - y) + -(z - x) := by ring
  have hle : valuation F (x - y) ≤ max (valuation F (z - y)) (valuation F (z - x)) := by
    rw [hdiff]
    have h1 : valuation F (z - y + -(z - x)) ≤ max (valuation F (z - y)) (valuation F (-(z - x))) :=
      Valuation.map_add_le_max' (valuation F) (z - y) (-(z - x))
    rw [Valuation.map_neg] at h1
    exact h1
  exact not_lt_of_ge hle (max_lt hzy hzx)

private lemma isOpen_integer : IsOpen (𝒪[F] : Set F) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [IsValuativeTopology.mem_nhds_iff']
  refine ⟨1, fun z hz => ?_⟩
  have hsub : valuation F (z - x) ≤ 1 := le_of_lt hz
  have hz' : z = (z - x) + x := by ring
  rw [hz']
  exact (Valuation.map_add_le_max' (valuation F) (z - x) x).trans (max_le hsub hx)

private lemma isCompact_integer : IsCompact (𝒪[F] : Set F) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F 1

private lemma isOpen_zpow_mul_integer {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t}) (k : ℤ) :
    IsOpen (((t : F) ^ k) • (𝒪[F] : Set F)) := by
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  exact (Homeomorph.mulLeft₀ ((t : F) ^ k) (zpow_ne_zero k ht_ne)).isOpenMap _ isOpen_integer

private lemma isCompact_zpow_mul_integer {t : 𝒪[F]} (k : ℤ) :
    IsCompact (((t : F) ^ k) • (𝒪[F] : Set F)) :=
  isCompact_integer.smul _

private lemma continuous_normalizedAbs : Continuous (normalizedAbs F) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht_irr⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht_irr
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  rw [Filter.Eventually, IsValuativeTopology.mem_nhds_iff']
  by_cases hx : x = 0
  · subst hx
    have hq_inv_lt : (Nat.card 𝓀[F] : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_card_residueField_real (F := F))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hq_inv_lt
    refine ⟨Units.mk0 (valuation F ((t : F) ^ n)) (by simp [ht_ne]), fun y hy => ?_⟩
    simp only [sub_zero, Units.val_mk0] at hy
    show dist (normalizedAbs F y) (normalizedAbs F 0) < ε
    rw [Real.dist_eq, normalizedAbs_zero, sub_zero, abs_of_nonneg (normalizedAbs_nonneg y)]
    have hlt : normalizedAbs F y < normalizedAbs F ((t : F) ^ n) :=
      normalizedAbs_lt_iff.mpr hy
    rw [normalizedAbs_pow, normalizedAbs_uniformizer ht] at hlt
    exact hlt.trans hn
  · refine ⟨Units.mk0 (valuation F x) (by simp [hx]), fun y hy => ?_⟩
    simp only [Units.val_mk0] at hy
    have hlt : normalizedAbs F (y - x) < normalizedAbs F x :=
      normalizedAbs_lt_iff.mpr hy
    have hy_eq : y = x + (y - x) := by ring
    have habs : normalizedAbs F y = normalizedAbs F x := by
      rw [hy_eq, normalizedAbs_add_eq_of_lt hlt]
    show dist (normalizedAbs F y) (normalizedAbs F x) < ε
    simp [habs, hε]

private lemma secondCountableTopology_localField : SecondCountableTopology F := by
  obtain ⟨t, ht_irr⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht_irr
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  have hcov : ∀ m n : ℤ, ∃ S : Finset F,
      ((t : F) ^ m) • (𝒪[F] : Set F) ⊆ ⋃ x ∈ S, (x +ᵥ (((t : F) ^ n) • (𝒪[F] : Set F))) := by
    intro m n
    have hcomp : IsCompact (((t : F) ^ m) • (𝒪[F] : Set F)) := isCompact_zpow_mul_integer (t := t) m
    have hopen : ∀ x : F, IsOpen (x +ᵥ (((t : F) ^ n) • (𝒪[F] : Set F))) := fun x =>
      (isOpen_zpow_mul_integer ht n).vadd x
    have hsub : ((t : F) ^ m) • (𝒪[F] : Set F) ⊆
        ⋃ x : F, (x +ᵥ (((t : F) ^ n) • (𝒪[F] : Set F))) := by
      intro y _
      exact mem_iUnion.mpr ⟨y, ⟨0, ⟨0, zero_mem _, by simp⟩, by simp⟩⟩
    obtain ⟨S, hS⟩ := hcomp.elim_finite_subcover _ hopen hsub
    exact ⟨S, hS⟩
  choose S hS using hcov
  let B : Set (Set F) := ⋃ (m : ℤ) (n : ℤ) (x ∈ S m n), {x +ᵥ (((t : F) ^ n) • (𝒪[F] : Set F))}
  have hB_count : B.Countable :=
    Set.countable_iUnion fun m => Set.countable_iUnion fun n =>
      (S m n).countable_toSet.biUnion fun _ _ => Set.countable_singleton _
  have hB_basis : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro U hU
      simp only [B, mem_iUnion, mem_singleton_iff] at hU
      obtain ⟨m, n, x, _, rfl⟩ := hU
      exact (isOpen_zpow_mul_integer ht n).vadd x
    · intro y U hy hU
      have hnhds : U ∈ 𝓝 y := hU.mem_nhds hy
      rw [IsValuativeTopology.mem_nhds_iff'] at hnhds
      obtain ⟨γ, hγ⟩ := hnhds
      let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
      let n : ℤ := -WithZero.log (e γ.1) + 1
      have htn_lt : valuation F ((t : F) ^ n) < γ.1 := by
        rw [← map_lt_map_iff e]
        have het : e (valuation F (t : F)) = WithZero.exp (-1 : ℤ) :=
          valueGroupWithZeroIsoInt_uniformizer ht
        have hpow : e (valuation F ((t : F) ^ n)) = e (valuation F (t : F)) ^ n := by
          simp [map_zpow₀]
        have hγne : e γ.1 ≠ 0 := by simp [e]
        have htn_ne : e (valuation F ((t : F) ^ n)) ≠ 0 := by
          rw [hpow, het]
          exact zpow_ne_zero n (by simp)
        rw [← WithZero.log_lt_log htn_ne hγne, hpow, het, WithZero.log_zpow, WithZero.log_exp]
        have h1 : n • (-1 : ℤ) = -n := by simp
        change n • (-1 : ℤ) < WithZero.log (e γ.1)
        rw [h1]
        dsimp only [n]
        omega
      have hm_exists : ∃ m : ℤ, y ∈ ((t : F) ^ m) • (𝒪[F] : Set F) := by
        by_cases hy0 : y = 0
        · exact ⟨0, ⟨0, zero_mem _, by simp [hy0]⟩⟩
        · obtain ⟨k, u, rfl⟩ := exists_zpow_mul_unit ht hy0
          exact ⟨k, ⟨u.1, u.1.2, rfl⟩⟩
      obtain ⟨m, hm⟩ := hm_exists
      have hmem_cov := hS m n hm
      simp only [mem_iUnion, exists_prop] at hmem_cov
      obtain ⟨x, hxS, hyx⟩ := hmem_cov
      refine ⟨x +ᵥ (((t : F) ^ n) • (𝒪[F] : Set F)), ?_, hyx, ?_⟩
      · simp only [B, mem_iUnion, mem_singleton_iff]
        exact ⟨m, n, x, hxS, rfl⟩
      · intro z hz
        apply hγ
        rcases hyx with ⟨w1, ⟨r1, hr1, rfl⟩, rfl⟩
        rcases hz with ⟨w2, ⟨r2, hr2, rfl⟩, rfl⟩
        show valuation F ((x + (t : F) ^ n * r2) - (x + (t : F) ^ n * r1)) < γ.1
        have hdiff : (x + (t : F) ^ n * r2) - (x + (t : F) ^ n * r1) = (t : F) ^ n * (r2 - r1) := by
          ring
        rw [hdiff, map_mul]
        have hr_sub : r2 - r1 ∈ 𝒪[F] := sub_mem hr2 hr1
        calc valuation F ((t : F) ^ n) * valuation F (r2 - r1)
            ≤ valuation F ((t : F) ^ n) * 1 := mul_le_mul_right hr_sub _
          _ = valuation F ((t : F) ^ n) := mul_one _
          _ < γ.1 := htn_lt
  exact ⟨⟨B, hB_count, hB_basis.eq_generateFrom⟩⟩

private def matrixEquivPi (d : ℕ) : (Fin d × Fin d → F) ≃ₜ+ Matrix (Fin d) (Fin d) F where
  toFun f := Matrix.of (fun i j => f (i, j))
  invFun M p := M p.1 p.2
  left_inv f := by ext ⟨i, j⟩; rfl
  right_inv M := by ext i j; rfl
  map_add' f g := by ext i j; rfl
  continuous_toFun := continuous_matrix fun i j => continuous_apply (i, j)
  continuous_invFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

private lemma locallyCompactSpace_matrix (d : ℕ) : LocallyCompactSpace (Matrix (Fin d) (Fin d) F) :=
  (matrixEquivPi (F := F) d).toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

private lemma secondCountableTopology_matrix (d : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin d) F) := by
  let _ : SecondCountableTopology F := secondCountableTopology_localField
  exact (matrixEquivPi (F := F) d).toHomeomorph.symm.isInducing.secondCountableTopology

private lemma t2Space_matrix (d : ℕ) : T2Space (Matrix (Fin d) (Fin d) F) := by
  let _ : T2Space F := t2Space_localField
  exact (matrixEquivPi (F := F) d).toHomeomorph.symm.isEmbedding.t2Space

private lemma isOpenEmbedding_unitsVal (d : ℕ) :
    IsOpenEmbedding (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) := by
  have : T2Space F := t2Space_localField
  let U : Set (Matrix (Fin d) (Fin d) F) := { M | M.det ≠ 0 }
  have hU_open : IsOpen U := isOpen_compl_singleton.preimage continuous_id.matrix_det
  let e : Matrix.GeneralLinearGroup (Fin d) F ≃ₜ U :=
    { toFun := fun g => ⟨g.1, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)⟩
      invFun := fun M => Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2
      left_inv := fun g => by ext i j; rfl
      right_inv := fun M => by ext i j; rfl
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := by
        rw [Units.continuous_iff]
        refine ⟨continuous_subtype_val, ?_⟩
        have hinv : (fun M : U => (↑(Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2)⁻¹ :
            Matrix (Fin d) (Fin d) F)) = fun M : U => (M.1.det)⁻¹ • M.1.adjugate := by
          funext M
          have hmul : M.1 * (↑(Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2)⁻¹ :
              Matrix (Fin d) (Fin d) F) = 1 :=
            congrArg Units.val (mul_inv_cancel (Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2))
          have hinv_eq : (↑(Matrix.GeneralLinearGroup.mkOfDetNeZero M.1 M.2)⁻¹ :
              Matrix (Fin d) (Fin d) F) = M.1⁻¹ :=
            (Matrix.inv_eq_right_inv hmul).symm
          rw [hinv_eq, Matrix.inv_def, Ring.inverse_eq_inv']
        rw [hinv]
        have hdet : Continuous (fun M : U => M.1.det) :=
          continuous_id.matrix_det.comp continuous_subtype_val
        have hadj : Continuous (fun M : U => M.1.adjugate) :=
          continuous_id.matrix_adjugate.comp continuous_subtype_val
        exact (hdet.inv₀ (fun M => M.2)).smul hadj }
  have hcomp : (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) =
      Subtype.val ∘ e := rfl
  rw [hcomp]
  exact hU_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private lemma borelSpace_gl (d : ℕ)
    [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
    [BorelSpace (Matrix (Fin d) (Fin d) F)] :
    BorelSpace (Matrix.GeneralLinearGroup (Fin d) F) := by
  constructor
  have h_ind := (isOpenEmbedding_unitsVal (F := F) d).isInducing
  change MeasurableSpace.comap Units.val _ = borel (Matrix.GeneralLinearGroup (Fin d) F)
  rw [BorelSpace.measurable_eq (α := Matrix (Fin d) (Fin d) F),
    ← borel_comap (f := (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F))]
  congr 1
  exact h_ind.eq_induced.symm

end LocalFieldBasics

section AdditiveHaar

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma isOpen_matrixBox {d : ℕ} {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t})
    (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ) :
    IsOpen (matrixBox a (t : F) α) := by
  let eM := matrixEquivPi (F := F) d
  have hopen_pi : IsOpen (Set.univ.pi (fun p : Fin d × Fin d =>
      a p.1 p.2 +ᵥ (((t : F) ^ α p.1 p.2) • (𝒪[F] : Set F)))) :=
    isOpen_set_pi Set.finite_univ fun p _ => (isOpen_zpow_mul_integer ht (α p.1 p.2)).vadd _
  have heq : matrixBox a (t : F) α =
      eM '' Set.univ.pi (fun p : Fin d × Fin d =>
        a p.1 p.2 +ᵥ (((t : F) ^ α p.1 p.2) • (𝒪[F] : Set F))) := by
    ext M
    simp only [matrixBox, mem_ofPred_eq, mem_image, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro hM
      refine ⟨eM.symm M, fun p => ?_, eM.apply_symm_apply M⟩
      obtain ⟨r, hr⟩ := hM p.1 p.2
      refine ⟨(t : F) ^ α p.1 p.2 * r, ⟨r, r.2, rfl⟩, ?_⟩
      change a p.1 p.2 + (t : F) ^ α p.1 p.2 * (r : F) = M p.1 p.2
      exact hr.symm
    · rintro ⟨f, hf, rfl⟩ i j
      rcases hf (i, j) with ⟨_, ⟨r, hr, rfl⟩, h⟩
      exact ⟨⟨r, hr⟩, by simpa [eM, matrixEquivPi, vadd_eq_add, smul_eq_mul] using h.symm⟩
  rw [heq]
  exact eM.toHomeomorph.isOpenMap _ hopen_pi

private lemma distribHaarChar_localField {t : 𝒪[F]}
    (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t})
    {x : F} (hx : x ≠ 0) :
    (distribHaarChar F (Units.mk0 x hx) : ℝ) = normalizedAbs F x := by
  let _ : SecondCountableTopology F := secondCountableTopology_localField
  let _ : T2Space F := t2Space_localField
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts F :=
    ⟨⟨(𝒪[F] : Set F), isCompact_integer⟩, by
      rw [isOpen_integer.interior_eq]
      exact ⟨0, zero_mem _⟩⟩
  let μF : Measure F := Measure.addHaarMeasure K₀
  have hμF_self : μF (𝒪[F] : Set F) = 1 := Measure.addHaarMeasure_self
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  have hchar_t : distribHaarChar F (Units.mk0 (t : F) ht_ne) = (Nat.card 𝓀[F] : ℝ≥0)⁻¹ := by
    let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
    let π : 𝒪[F] →+* 𝓀[F] := IsLocalRing.residue 𝒪[F]
    have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let rep : 𝓀[F] → 𝒪[F] := Function.surjInv hπ_surj
    have hrep : ∀ c : 𝓀[F], π (rep c) = c := Function.surjInv_eq hπ_surj
    let S : 𝓀[F] → Set F := fun c => (rep c : F) +ᵥ ((t : F) • (𝒪[F] : Set F))
    have hUnion : (𝒪[F] : Set F) = ⋃ c : 𝓀[F], S c := by
      ext y
      constructor
      · intro hy
        refine mem_iUnion.mpr ⟨π ⟨y, hy⟩, ?_⟩
        have hsub : (⟨y, hy⟩ : 𝒪[F]) - rep (π ⟨y, hy⟩) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          change π (⟨y, hy⟩ - rep (π ⟨y, hy⟩)) = 0
          rw [map_sub, hrep, sub_self]
        rw [ht, Ideal.mem_span_singleton] at hsub
        obtain ⟨r, hr⟩ := hsub
        refine ⟨(t : F) * (r : F), ⟨(r : F), r.2, rfl⟩, ?_⟩
        have hval : y - (rep (π ⟨y, hy⟩) : F) = (t : F) * (r : F) := congrArg Subtype.val hr
        simp only [vadd_eq_add]
        rw [← hval]
        ring
      · intro hy
        obtain ⟨c, hc⟩ := mem_iUnion.mp hy
        rcases hc with ⟨w, ⟨r, hr, rfl⟩, rfl⟩
        exact add_mem (rep c).2 (mul_mem t.2 hr)
    have hDisj : Pairwise (Disjoint on S) := by
      intro c₁ c₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      apply hne
      rcases hy₁ with ⟨_, ⟨r₁, hr₁, rfl⟩, rfl⟩
      rcases hy₂ with ⟨_, ⟨r₂, hr₂, rfl⟩, hy_eq⟩
      have hdiff : (rep c₁ : F) - (rep c₂ : F) = (t : F) * (r₂ - r₁) := by
        simp only [vadd_eq_add, smul_eq_mul] at hy_eq
        have h1 : (rep c₂ : F) + (t : F) * r₂ = (rep c₁ : F) + (t : F) * r₁ := hy_eq
        have h2 : (rep c₁ : F) - (rep c₂ : F) =
            ((rep c₂ : F) + (t : F) * r₂) - (rep c₂ : F) - (t : F) * r₁ := by
          rw [h1]; ring
        rw [h2]; ring
      have hmem : rep c₁ - rep c₂ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        rw [ht, Ideal.mem_span_singleton]
        refine ⟨⟨r₂ - r₁, sub_mem hr₂ hr₁⟩, ?_⟩
        exact Subtype.ext hdiff
      have h0 : π (rep c₁ - rep c₂) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      rw [map_sub, hrep, hrep, sub_eq_zero] at h0
      exact h0
    have hMeas : ∀ c : 𝓀[F], MeasurableSet (S c) := fun c => by
      have h1 := ((isOpen_zpow_mul_integer ht 1).vadd (rep c : F)).measurableSet
      simpa [S, zpow_one] using h1
    have hμ_eq : ∀ c : 𝓀[F], μF (S c) = μF ((t : F) • (𝒪[F] : Set F)) := fun c => by
      simp only [S]
      exact measure_vadd μF (rep c : F) _
    have hsum : μF (𝒪[F] : Set F) = (Fintype.card 𝓀[F] : ℝ≥0∞) * μF ((t : F) • (𝒪[F] : Set F)) := by
      conv_lhs => rw [hUnion]
      rw [measure_iUnion hDisj hMeas]
      simp [hμ_eq]
    rw [hμF_self, ← Nat.card_eq_fintype_card] at hsum
    have hq_ne0 : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (lt_trans zero_lt_one (one_lt_card_residueField (F := F))).ne'
    have hq_ne0_nn : (Nat.card 𝓀[F] : ℝ≥0) ≠ 0 := by
      exact_mod_cast (lt_trans zero_lt_one (one_lt_card_residueField (F := F))).ne'
    have hq_ne_top : (Nat.card 𝓀[F] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hmeas_t : μF ((t : F) • (𝒪[F] : Set F)) = ((Nat.card 𝓀[F] : ℝ≥0)⁻¹ : ℝ≥0∞) := by
      have h1 : (Nat.card 𝓀[F] : ℝ≥0∞) * μF ((t : F) • (𝒪[F] : Set F)) = 1 := hsum.symm
      calc μF ((t : F) • (𝒪[F] : Set F))
          = (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ * ((Nat.card 𝓀[F] : ℝ≥0∞) * μF ((t : F) • (𝒪[F] : Set F))) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hq_ne0 hq_ne_top, one_mul]
        _ = (Nat.card 𝓀[F] : ℝ≥0∞)⁻¹ * 1 := by rw [h1]
        _ = ((Nat.card 𝓀[F] : ℝ≥0)⁻¹ : ℝ≥0∞) := by
            rw [mul_one, ENNReal.coe_natCast]
    apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μF) (s := (𝒪[F] : Set F))
      (by simp [hμF_self]) (by simp [hμF_self])
    simpa [hμF_self, Units.smul_def] using hmeas_t
  have hchar_unit : ∀ u : 𝒪[F]ˣ,
      distribHaarChar F (Units.map 𝒪[F].subtype.toMonoidHom u) = 1 := by
    intro u
    apply distribHaarChar_eq_of_measure_smul_eq_mul (μ := μF) (s := (𝒪[F] : Set F))
      (by simp [hμF_self]) (by simp [hμF_self])
    have hsmul : (Units.map 𝒪[F].subtype.toMonoidHom u) • (𝒪[F] : Set F) = (𝒪[F] : Set F) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact mul_mem u.1.2 hz
      · intro hy
        refine ⟨((u⁻¹ : 𝒪[F]ˣ) : F) * y, mul_mem (u⁻¹ : 𝒪[F]ˣ).1.2 hy, ?_⟩
        change (u.1 : F) * (((u⁻¹ : 𝒪[F]ˣ) : F) * y) = y
        rw [← mul_assoc]
        have hu : (u.1 : F) * ((u⁻¹ : 𝒪[F]ˣ) : F) = 1 := by
          exact_mod_cast u.mul_inv
        rw [hu, one_mul]
    rw [hsmul, hμF_self]
    simp
  obtain ⟨k, u, hxu⟩ := exists_zpow_mul_unit ht hx
  have hmk : Units.mk0 x hx =
      (Units.mk0 (t : F) ht_ne) ^ k * Units.map 𝒪[F].subtype.toMonoidHom u := by
    ext
    simpa [Units.val_zpow_eq_zpow_val] using hxu
  rw [hmk, map_mul, map_zpow, hchar_t, hchar_unit, mul_one]
  rw [hxu, normalizedAbs_mul, normalizedAbs_zpow, normalizedAbs_uniformizer ht,
    normalizedAbs_unit_eq_one, mul_one]
  push_cast
  rfl

private lemma measure_matrixBox_eq {d : ℕ}
    [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
    [BorelSpace (Matrix (Fin d) (Fin d) F)]
    {t : 𝒪[F]} (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t})
    (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
    (hμM : μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1)
    (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ) :
    μM (matrixBox a (t : F) α) =
      ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ (∑ i, ∑ j, α i j)) := by
  let _ : SecondCountableTopology F := secondCountableTopology_localField
  let _ : T2Space F := t2Space_localField
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) F) := locallyCompactSpace_matrix d
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) F) := secondCountableTopology_matrix d
  let _ : T2Space (Matrix (Fin d) (Fin d) F) := t2Space_matrix d
  let K₀ : TopologicalSpace.PositiveCompacts F :=
    ⟨⟨(𝒪[F] : Set F), isCompact_integer⟩, by
      rw [isOpen_integer.interior_eq]
      exact ⟨0, zero_mem _⟩⟩
  let μF : Measure F := Measure.addHaarMeasure K₀
  have hμF_self : μF (𝒪[F] : Set F) = 1 := Measure.addHaarMeasure_self
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  have hμF_ball : ∀ (c : F) (k : ℤ),
      μF { y | ∃ r : 𝒪[F], y = c + (t : F) ^ k * (r : F) } =
        ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ k) := by
    intro c k
    have hset : { y : F | ∃ r : 𝒪[F], y = c + (t : F) ^ k * (r : F) } =
        c +ᵥ ((Units.mk0 ((t : F) ^ k) (zpow_ne_zero k ht_ne)) • (𝒪[F] : Set F)) := by
      ext y
      simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        Units.smul_def, Units.val_mk0, smul_eq_mul, mem_smul_set]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨r.1, r.2, by ring⟩
      · rintro ⟨r, hr, h⟩
        refine ⟨⟨r, hr⟩, ?_⟩
        have h1 : y = c + (-c + y) := by ring
        rw [h1, ← h]
    rw [hset, measure_vadd, ← distribHaarChar_mul μF, hμF_self, mul_one]
    have hch := distribHaarChar_localField ht (zpow_ne_zero k ht_ne)
    rw [normalizedAbs_zpow, normalizedAbs_uniformizer ht] at hch
    rw [← hch, ENNReal.ofReal_coe_nnreal]
  let eM : (Fin d × Fin d → F) ≃ₜ+ Matrix (Fin d) (Fin d) F := matrixEquivPi d
  let μProd : Measure (Fin d × Fin d → F) := Measure.pi (fun _ => μF)
  let μM0 : Measure (Matrix (Fin d) (Fin d) F) := μProd.map eM
  have _ : μM0.IsAddHaarMeasure := eM.isAddHaarMeasure_map μProd
  have hμM0_box : ∀ (b : Matrix (Fin d) (Fin d) F) (β : Fin d → Fin d → ℤ),
      μM0 (matrixBox b (t : F) β) =
        ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ (∑ i, ∑ j, β i j)) := by
    intro b β
    have hpre : eM ⁻¹' matrixBox b (t : F) β =
        Set.univ.pi (fun p : Fin d × Fin d =>
          { y : F | ∃ r : 𝒪[F], y = b p.1 p.2 + (t : F) ^ β p.1 p.2 * (r : F) }) := by
      ext f
      simp [matrixBox, eM, matrixEquivPi, Set.mem_pi]
    have hmeas_box : MeasurableSet (matrixBox b (t : F) β) := (isOpen_matrixBox ht b β).measurableSet
    have heM_meas : Measurable (eM : (Fin d × Fin d → F) → Matrix (Fin d) (Fin d) F) :=
      eM.continuous.measurable
    rw [Measure.map_apply heM_meas hmeas_box, hpre, Measure.pi_pi]
    simp_rw [hμF_ball]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ =>
      zpow_nonneg (inv_nonneg.mpr (card_residueField_pos (F := F)).le) _)]
    congr 1
    rw [Fintype.prod_prod_type]
    have hpos : (Nat.card 𝓀[F] : ℝ)⁻¹ ≠ 0 := inv_ne_zero (card_residueField_ne_zero (F := F))
    rw [zpow_sum_of_ne_zero hpos]
    congr 1
    ext i
    rw [zpow_sum_of_ne_zero hpos]
  have hbox0 : matrixBox (0 : Matrix (Fin d) (Fin d) F) (t : F) (fun _ _ => 0) =
      { M | ∀ i j, M i j ∈ 𝒪[F] } := by
    ext M
    simp [matrixBox]
  have hμM0_one : μM0 { M | ∀ i j, M i j ∈ 𝒪[F] } = 1 := by
    rw [← hbox0, hμM0_box]
    simp
  have hμ_eq : μM = μM0 := by
    have hsmul := Measure.isAddLeftInvariant_eq_smul_of_regular μM μM0
    have hval := congrArg (fun m : Measure (Matrix (Fin d) (Fin d) F) =>
      m { M | ∀ i j, M i j ∈ 𝒪[F] }) hsmul
    simp only [hμM, hμM0_one, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hval
    have hc : Measure.addHaarScalarFactor μM μM0 = 1 := by
      exact_mod_cast hval.symm
    rw [hsmul, hc, one_smul]
  rw [hμ_eq, hμM0_box]

end AdditiveHaar

section MatrixScaling

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma measure_mul_left_image {d : ℕ}
    [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
    [BorelSpace (Matrix (Fin d) (Fin d) F)]
    {t : 𝒪[F]} (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t})
    (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
    (hμM : μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1)
    (g : Matrix.GeneralLinearGroup (Fin d) F) (S : Set (Matrix (Fin d) (Fin d) F)) :
    μM ((g.1 * ·) '' S) = ENNReal.ofReal (normalizedAbs F g.1.det ^ d) * μM S := by
  let _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) F) := locallyCompactSpace_matrix d
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) F) := secondCountableTopology_matrix d
  let _ : T2Space (Matrix (Fin d) (Fin d) F) := t2Space_matrix d
  have ht_irr : Irreducible t := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mpr ht
  have ht_ne : (t : F) ≠ 0 := fun h0 => ht_irr.ne_zero (Subtype.ext h0)
  have hdet_ne : g.1.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
  have hchar_g : (distribHaarChar (Matrix (Fin d) (Fin d) F) g : ℝ) = normalizedAbs F g.1.det ^ d := by
    suffices H : ∀ (M : Matrix (Fin d) (Fin d) F) (hM : M.det ≠ 0),
        (distribHaarChar (Matrix (Fin d) (Fin d) F)
          (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM) : ℝ) = normalizedAbs F M.det ^ d by
      have hge : g = Matrix.GeneralLinearGroup.mkOfDetNeZero g.1 hdet_ne := by ext i j; rfl
      rw [hge]
      exact H g.1 hdet_ne
    intro M hM
    let P : Matrix (Fin d) (Fin d) F → Prop := fun N =>
      ∀ hN : N.det ≠ 0,
        (distribHaarChar (Matrix (Fin d) (Fin d) F)
          (Matrix.GeneralLinearGroup.mkOfDetNeZero N hN) : ℝ) = normalizedAbs F N.det ^ d
    have hPM : P M := by
      refine Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM ?_ ?_ ?_
      · intro D hD hD'
        have hDi_ne : ∀ i : Fin d, D i ≠ 0 := by
          intro i hi
          apply hD
          rw [Matrix.det_diagonal]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hi
        have hex : ∀ i : Fin d, ∃ (k : ℤ) (u : 𝒪[F]ˣ), D i = (t : F) ^ k * (u : F) :=
          fun i => exists_zpow_mul_unit ht (hDi_ne i)
        choose k u hDu using hex
        let S₀ : Set (Matrix (Fin d) (Fin d) F) := { N | ∀ i j, N i j ∈ 𝒪[F] }
        have hsmul : (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD') • S₀ =
            matrixBox (0 : Matrix (Fin d) (Fin d) F) (t : F) (fun i _ => k i) := by
          ext N
          constructor
          · rintro ⟨A, hA, rfl⟩ i j
            refine ⟨⟨(u i : F) * A i j, mul_mem (u i).1.2 (hA i j)⟩, ?_⟩
            change (Matrix.diagonal D * A) i j = 0 + (t : F) ^ k i * ((u i : F) * A i j)
            rw [Matrix.diagonal_mul, hDu i]
            ring
          · intro hN
            refine ⟨Matrix.diagonal (fun i => (D i)⁻¹) * N, ?_, ?_⟩
            · intro i j
              rw [Matrix.diagonal_mul]
              obtain ⟨r, hr⟩ := hN i j
              simp only [Matrix.zero_apply, zero_add] at hr
              have hval : (D i)⁻¹ * N i j = (u i : F)⁻¹ * (r : F) := by
                rw [hr, hDu i, mul_inv]
                have h1 : ((t : F) ^ k i)⁻¹ * (u i : F)⁻¹ * ((t : F) ^ k i * (r : F)) =
                    (u i : F)⁻¹ * (((t : F) ^ k i)⁻¹ * (t : F) ^ k i) * (r : F) := by ring
                rw [h1, inv_mul_cancel₀ (zpow_ne_zero (k i) ht_ne), mul_one]
              rw [hval]
              have hinv_mem : (u i : F)⁻¹ ∈ 𝒪[F] := by
                have hinv_eq : (u i : F)⁻¹ = ((u i)⁻¹ : 𝒪[F]ˣ).1 := by
                  apply inv_eq_of_mul_eq_one_right
                  exact_mod_cast (u i).mul_inv
                rw [hinv_eq]
                exact ((u i)⁻¹ : 𝒪[F]ˣ).1.2
              exact mul_mem hinv_mem r.2
            · change Matrix.diagonal D * (Matrix.diagonal (fun i => (D i)⁻¹) * N) = N
              rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
              have h1 : Matrix.diagonal (fun i => D i * (D i)⁻¹) = (1 : Matrix (Fin d) (Fin d) F) := by
                ext i j
                by_cases hij : i = j
                · subst hij; simp [hDi_ne i]
                · simp [hij]
              rw [h1, Matrix.one_mul]
        have hmeas_smul : μM ((Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hD') • S₀) =
            ENNReal.ofReal (normalizedAbs F (Matrix.diagonal D).det ^ d) * μM S₀ := by
          rw [hsmul, hμM, mul_one, measure_matrixBox_eq ht μM hμM]
          congr 1
          rw [Matrix.det_diagonal, normalizedAbs_prod]
          have habs : ∀ i : Fin d, normalizedAbs F (D i) = (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k i := fun i => by
            rw [hDu i, normalizedAbs_mul, normalizedAbs_zpow, normalizedAbs_uniformizer ht,
              normalizedAbs_unit_eq_one, mul_one]
          simp_rw [habs]
          have hpos : (Nat.card 𝓀[F] : ℝ)⁻¹ ≠ 0 := inv_ne_zero (card_residueField_ne_zero (F := F))
          rw [← Finset.prod_pow]
          have hsum : ∑ i : Fin d, ∑ _j : Fin d, k i = ∑ i : Fin d, k i * (d : ℤ) := by
            simp [Finset.sum_const, mul_comm]
          rw [hsum, zpow_sum_of_ne_zero hpos]
          congr 1
          ext i
          rw [zpow_mul, zpow_natCast]
        have hchar := distribHaarChar_eq_of_measure_smul_eq_mul (μ := μM) (s := S₀)
          (by simp [S₀, hμM]) (by simp [S₀, hμM])
          (r := Real.toNNReal (normalizedAbs F (Matrix.diagonal D).det ^ d)) (by
            rw [ENNReal.ofReal] at hmeas_smul
            exact hmeas_smul)
        rw [hchar, Real.coe_toNNReal _ (pow_nonneg (normalizedAbs_nonneg _) _)]
      · intro τ hτ
        have hdet1 : τ.toMatrix.det = 1 := τ.det
        rw [hdet1, normalizedAbs_one, one_pow]
        have hm_exists : ∃ m : ℤ, (t : F) ^ m * τ.c ∈ 𝒪[F] := by
          by_cases hc : τ.c = 0
          · exact ⟨0, by simp [hc]⟩
          · obtain ⟨k, u, hcu⟩ := exists_zpow_mul_unit ht hc
            refine ⟨-k, ?_⟩
            rw [hcu, ← mul_assoc, ← zpow_add₀ ht_ne, neg_add_cancel, zpow_zero, one_mul]
            exact u.1.2
        obtain ⟨m, hm⟩ := hm_exists
        let α : Fin d → Fin d → ℤ := fun r _ => if r = τ.j then m else 0
        let B : Set (Matrix (Fin d) (Fin d) F) := matrixBox (0 : Matrix (Fin d) (Fin d) F) (t : F) α
        have hμB : μM B = ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ (∑ i, ∑ j, α i j)) :=
          measure_matrixBox_eq ht μM hμM 0 α
        have hμB_ne0 : μM B ≠ 0 := by
          rw [hμB, ne_eq, ENNReal.ofReal_eq_zero, not_le]
          exact zpow_pos (inv_pos.mpr (card_residueField_pos (F := F))) _
        have hμB_ne_top : μM B ≠ ∞ := by
          rw [hμB]
          exact ENNReal.ofReal_ne_top
        have hmul_mem : ∀ (c : F) (hc : (t : F) ^ m * c ∈ 𝒪[F]) (N : Matrix (Fin d) (Fin d) F),
            N ∈ B → Matrix.transvection τ.i τ.j c * N ∈ B := by
          intro c hc N hN r s
          change ∃ z : 𝒪[F], (Matrix.transvection τ.i τ.j c * N) r s = 0 + (t : F) ^ α r s * (z : F)
          by_cases hri : r = τ.i
          · subst hri
            rw [Matrix.transvection_mul_apply_same]
            have hαi : α τ.i s = 0 := by simp [α, τ.hij]
            have hαj : α τ.j s = m := by simp [α]
            obtain ⟨r1, hr1⟩ := hN τ.i s
            obtain ⟨r2, hr2⟩ := hN τ.j s
            simp only [Matrix.zero_apply, zero_add, hαi, zpow_zero, one_mul] at hr1 ⊢
            simp only [Matrix.zero_apply, zero_add, hαj] at hr2
            rw [hr1, hr2]
            have hterm : c * ((t : F) ^ m * (r2 : F)) = ((t : F) ^ m * c) * (r2 : F) := by ring
            rw [hterm]
            refine ⟨⟨(r1 : F) + ((t : F) ^ m * c) * (r2 : F), add_mem r1.2 (mul_mem hc r2.2)⟩, by ring⟩
          · simpa [Matrix.transvection_mul_apply_of_ne, hri] using hN r s
        have hsmulB : (Matrix.GeneralLinearGroup.mkOfDetNeZero τ.toMatrix hτ) • B = B := by
          ext N
          constructor
          · rintro ⟨A, hA, rfl⟩
            exact hmul_mem τ.c hm A hA
          · intro hN
            have hm_neg : (t : F) ^ m * (-τ.c) ∈ 𝒪[F] := by
              have : (t : F) ^ m * (-τ.c) = -((t : F) ^ m * τ.c) := by ring
              rw [this]
              exact neg_mem hm
            refine ⟨Matrix.transvection τ.i τ.j (-τ.c) * N, hmul_mem (-τ.c) hm_neg N hN, ?_⟩
            change τ.toMatrix * (Matrix.transvection τ.i τ.j (-τ.c) * N) = N
            rw [← Matrix.mul_assoc]
            have hinv : τ.toMatrix * Matrix.transvection τ.i τ.j (-τ.c) = 1 := by
              have h := Matrix.transvection_mul_transvection_same (i := τ.i) (j := τ.j) τ.hij τ.c (-τ.c)
              simpa [Matrix.TransvectionStruct.toMatrix] using h
            rw [hinv, Matrix.one_mul]
        have hchar := distribHaarChar_eq_of_measure_smul_eq_mul (μ := μM) (s := B) hμB_ne0 hμB_ne_top
          (r := 1) (by rw [hsmulB]; simp)
        simp [hchar]
      · intro A B hA hB hPA hPB hAB
        have hmk : Matrix.GeneralLinearGroup.mkOfDetNeZero (A * B) hAB =
            Matrix.GeneralLinearGroup.mkOfDetNeZero A hA *
            Matrix.GeneralLinearGroup.mkOfDetNeZero B hB := by
          ext i j; rfl
        rw [hmk, map_mul, NNReal.coe_mul, hPA hA, hPB hB, Matrix.det_mul, normalizedAbs_mul, mul_pow]
    exact hPM hM
  have h1 := distribHaarChar_mul μM g S
  change μM (g • S) = _
  rw [← h1, ← hchar_g, ENNReal.ofReal_coe_nnreal]

private lemma measure_transpose_image {d : ℕ}
    [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
    [BorelSpace (Matrix (Fin d) (Fin d) F)]
    (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
    (hμM : μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1)
    (S : Set (Matrix (Fin d) (Fin d) F)) :
    μM (Matrix.transpose '' S) = μM S := by
  let _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) F) := locallyCompactSpace_matrix d
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) F) := secondCountableTopology_matrix d
  let _ : T2Space (Matrix (Fin d) (Fin d) F) := t2Space_matrix d
  let φ : Matrix (Fin d) (Fin d) F ≃ₜ+ Matrix (Fin d) (Fin d) F :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      map_add' := Matrix.transpose_add
      continuous_toFun := continuous_id.matrix_transpose
      continuous_invFun := continuous_id.matrix_transpose }
  have hS0 : φ ⁻¹' { M | ∀ i j, M i j ∈ 𝒪[F] } = { M | ∀ i j, M i j ∈ 𝒪[F] } := by
    ext M
    exact ⟨fun h i j => h j i, fun h i j => h j i⟩
  have hchar : addEquivAddHaarChar φ = 1 := by
    have h := addEquivAddHaarChar_smul_preimage μM (X := { M | ∀ i j, M i j ∈ 𝒪[F] }) φ
    rw [hS0, hμM] at h
    simp only [ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hpre := addEquivAddHaarChar_smul_preimage μM (X := S) φ
  rw [hchar, one_smul] at hpre
  have himg : Matrix.transpose '' S = φ ⁻¹' S := by
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      simpa [φ] using hN
    · intro hM
      exact ⟨Matrix.transpose M, hM, Matrix.transpose_transpose M⟩
  rw [himg, hpre]

private lemma measure_mul_right_image {d : ℕ}
    [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
    [BorelSpace (Matrix (Fin d) (Fin d) F)]
    {t : 𝒪[F]} (ht : IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t})
    (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
    (hμM : μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1)
    (g : Matrix.GeneralLinearGroup (Fin d) F) (S : Set (Matrix (Fin d) (Fin d) F)) :
    μM ((· * g.1) '' S) = ENNReal.ofReal (normalizedAbs F g.1.det ^ d) * μM S := by
  have hdetT : (Matrix.transpose g.1).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
  let gT : Matrix.GeneralLinearGroup (Fin d) F :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transpose g.1) hdetT
  have himg : (· * g.1) '' S =
      Matrix.transpose '' ((gT.1 * ·) '' (Matrix.transpose '' S)) := by
    ext M
    constructor
    · rintro ⟨N, hN, rfl⟩
      refine ⟨gT.1 * Matrix.transpose N, ⟨Matrix.transpose N, ⟨N, hN, rfl⟩, rfl⟩, ?_⟩
      change Matrix.transpose (Matrix.transpose g.1 * Matrix.transpose N) = N * g.1
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    · rintro ⟨_, ⟨_, ⟨N, hN, rfl⟩, rfl⟩, rfl⟩
      refine ⟨N, hN, ?_⟩
      change N * g.1 = Matrix.transpose (Matrix.transpose g.1 * Matrix.transpose N)
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [himg, measure_transpose_image μM hμM, measure_mul_left_image ht μM hμM gT,
    measure_transpose_image μM hμM]
  change ENNReal.ofReal (normalizedAbs F (Matrix.transpose g.1).det ^ d) * μM S = _
  rw [Matrix.det_transpose]

end MatrixScaling

section GLHaarAndBoxes

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma gl_factor_prod_pos (d : ℕ) :
    0 < ∏ k ∈ Finset.Icc 1 d, (1 - (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k) := by
  apply Finset.prod_pos
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hq : 1 < (Nat.card 𝓀[F] : ℝ) := one_lt_card_residueField_real (F := F)
  have hqinv : (Nat.card 𝓀[F] : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hpow : (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr (card_residueField_pos (F := F)).le) hqinv (by omega)
  linarith

private lemma card_GL_mul_inv_pow_eq (d : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin d) 𝓀[F]) : ℝ) *
      (Nat.card 𝓀[F] : ℝ)⁻¹ ^ (d * d) =
    ∏ k ∈ Finset.Icc 1 d, (1 - (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k) := by
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  rw [Matrix.card_GL_field d, Nat.card_eq_fintype_card]
  have hqpos : 0 < (Fintype.card 𝓀[F] : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_residueField_pos (F := F)
  have hqne : (Fintype.card 𝓀[F] : ℝ) ≠ 0 := hqpos.ne'
  have hq1 : 1 ≤ Fintype.card 𝓀[F] := by
    rw [← Nat.card_eq_fintype_card]
    exact (one_lt_card_residueField (F := F)).le
  push_cast
  have hpow : (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ (d * d) =
      ∏ _i : Fin d, ((Fintype.card 𝓀[F] : ℝ)⁻¹ ^ d) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hpow, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin d,
      ((Fintype.card 𝓀[F] ^ d - Fintype.card 𝓀[F] ^ (i : ℕ) : ℕ) : ℝ) *
        (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ d =
      1 - (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ (d - (i : ℕ)) := by
    intro i
    have hle : Fintype.card 𝓀[F] ^ (i : ℕ) ≤ Fintype.card 𝓀[F] ^ d :=
      Nat.pow_le_pow_right hq1 i.2.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_mul]
    have h1 : (Fintype.card 𝓀[F] : ℝ) ^ d * (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ d = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hqne, one_pow]
    have h2 : (Fintype.card 𝓀[F] : ℝ) ^ (i : ℕ) * (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ d =
        (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ (d - (i : ℕ)) := by
      have hpow_d : (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ d =
          (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ (i : ℕ) * (Fintype.card 𝓀[F] : ℝ)⁻¹ ^ (d - (i : ℕ)) := by
        rw [← pow_add, Nat.add_sub_of_le i.2.le]
      rw [hpow_d, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hqne, one_pow, one_mul]
    rw [h1, h2]
  simp_rw [hterm]
  refine Finset.prod_bij (fun (i : Fin d) _ => d - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    refine ⟨⟨d - k, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    rfl

private lemma normalizedAbs_det_eq_of_mem_matrixBox {d : ℕ}
    {t : 𝒪[F]}
    {a : Matrix (Fin d) (Fin d) F} {α : Fin d → Fin d → ℤ}
    (hA : matrixBox a (t : F) α ⊆
      Set.range (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F))
    {M : Matrix (Fin d) (Fin d) F} (hM : M ∈ matrixBox a (t : F) α) :
    normalizedAbs F M.det = normalizedAbs F a.det := by
  classical
  have hdet_ne : ∀ N ∈ matrixBox a (t : F) α, N.det ≠ 0 := by
    intro N hN
    obtain ⟨g, hg⟩ := hA hN
    rw [← hg]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
  suffices H : ∀ (n : ℕ) (N : Matrix (Fin d) (Fin d) F),
      N ∈ matrixBox a (t : F) α →
      (Finset.univ.filter (fun p : Fin d × Fin d => N p.1 p.2 ≠ a p.1 p.2)).card = n →
      normalizedAbs F N.det = normalizedAbs F a.det from
    H _ M hM rfl
  intro n
  induction n with
  | zero =>
    intro N _ hcard
    have hEq : N = a := by
      ext i j
      by_contra hne
      have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin d × Fin d => N p.1 p.2 ≠ a p.1 p.2) := by
        simp [hne]
      have hpos : 0 < (Finset.univ.filter (fun p : Fin d × Fin d => N p.1 p.2 ≠ a p.1 p.2)).card :=
        Finset.card_pos.mpr ⟨(i, j), hmem⟩
      omega
    rw [hEq]
  | succ k ih =>
    intro N hN hcard
    have hnonempty : (Finset.univ.filter (fun p : Fin d × Fin d => N p.1 p.2 ≠ a p.1 p.2)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨⟨i₀, j₀⟩, hp⟩ := hnonempty
    have hne0 : N i₀ j₀ ≠ a i₀ j₀ := (Finset.mem_filter.mp hp).2
    let N' : Matrix (Fin d) (Fin d) F :=
      Matrix.of fun i j => if i = i₀ ∧ j = j₀ then a i₀ j₀ else N i j
    have hN'_mem : N' ∈ matrixBox a (t : F) α := by
      intro i j
      by_cases hij : i = i₀ ∧ j = j₀
      · rcases hij with ⟨rfl, rfl⟩
        exact ⟨0, by simp [N']⟩
      · simpa [N', hij] using hN i j
    have hcard' : (Finset.univ.filter (fun p : Fin d × Fin d => N' p.1 p.2 ≠ a p.1 p.2)).card = k := by
      have hfilt : Finset.univ.filter (fun p : Fin d × Fin d => N' p.1 p.2 ≠ a p.1 p.2) =
          (Finset.univ.filter (fun p : Fin d × Fin d => N p.1 p.2 ≠ a p.1 p.2)).erase (i₀, j₀) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hij : i = i₀ ∧ j = j₀
        · simp [N', hij]
        · simp [N', hij]
      rw [hfilt, Finset.card_erase_of_mem hp, hcard]
      omega
    have hIH : normalizedAbs F N'.det = normalizedAbs F a.det := ih N' hN'_mem hcard'
    rw [← hIH]
    let c : F := (Matrix.updateRow N' i₀ (Pi.single j₀ 1)).det
    have hdet_upd : ∀ δ : F,
        (Matrix.updateRow N' i₀ (N' i₀ + δ • Pi.single j₀ 1)).det = N'.det + δ * c := by
      intro δ
      rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    have hupd_mem : ∀ r : 𝒪[F],
        Matrix.updateRow N' i₀ (N' i₀ + ((t : F) ^ α i₀ j₀ * (r : F)) • Pi.single j₀ 1) ∈
          matrixBox a (t : F) α := by
      intro r i j
      by_cases hi : i = i₀
      · subst i
        rw [Matrix.updateRow_self]
        by_cases hj : j = j₀
        · subst j
          refine ⟨r, ?_⟩
          simp [N', Pi.single_eq_same]
        · have hrow : (N' i₀ + ((t : F) ^ α i₀ j₀ * (r : F)) • (Pi.single j₀ (1 : F) : Fin d → F)) j =
              N i₀ j := by
            simp [N', hj, Pi.single_eq_of_ne]
          rw [hrow]
          exact hN i₀ j
      · rw [Matrix.updateRow_ne hi]
        simpa [N', hi] using hN i j
    let s : F := (t : F) ^ α i₀ j₀ * c
    have hN'_det_ne : N'.det ≠ 0 := hdet_ne N' hN'_mem
    have hs_lt : normalizedAbs F s < normalizedAbs F N'.det := by
      by_contra hge
      push Not at hge
      have hs_ne : s ≠ 0 := by
        intro h0
        rw [h0, normalizedAbs_zero] at hge
        exact not_le_of_gt (normalizedAbs_pos hN'_det_ne) hge
      let z : F := -N'.det / s
      have hz_abs : normalizedAbs F z ≤ 1 := by
        rw [show z = -N'.det / s from rfl, normalizedAbs_div, normalizedAbs_neg]
        exact (div_le_one (normalizedAbs_pos hs_ne)).mpr hge
      have hz_mem : z ∈ 𝒪[F] := normalizedAbs_le_one_iff.mp hz_abs
      have hzero : (Matrix.updateRow N' i₀
          (N' i₀ + ((t : F) ^ α i₀ j₀ * z) • Pi.single j₀ 1)).det = 0 := by
        rw [hdet_upd]
        have h1 : (t : F) ^ α i₀ j₀ * z * c = z * s := by dsimp only [s]; ring
        rw [h1]
        dsimp only [z]
        rw [div_mul_cancel₀ _ hs_ne, add_neg_cancel]
      exact hdet_ne _ (hupd_mem ⟨z, hz_mem⟩) hzero
    obtain ⟨r₁, hr₁⟩ := hN i₀ j₀
    have hN_eq : N = Matrix.updateRow N' i₀
        (N' i₀ + ((t : F) ^ α i₀ j₀ * (r₁ : F)) • Pi.single j₀ 1) := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        rw [Matrix.updateRow_self]
        by_cases hj : j = j₀
        · subst hj
          simp [N', hr₁, Pi.single_eq_same]
        · simp [N', hj, Pi.single_eq_of_ne]
      · rw [Matrix.updateRow_ne hi]
        simp [N', hi]
    rw [hN_eq, hdet_upd]
    have hterm_eq : (t : F) ^ α i₀ j₀ * (r₁ : F) * c = (r₁ : F) * s := by dsimp only [s]; ring
    rw [hterm_eq]
    apply normalizedAbs_add_eq_of_lt
    rw [normalizedAbs_mul]
    have hr₁_le : normalizedAbs F (r₁ : F) ≤ 1 := normalizedAbs_le_one_iff.mpr r₁.2
    calc normalizedAbs F (r₁ : F) * normalizedAbs F s
        ≤ 1 * normalizedAbs F s := mul_le_mul_of_nonneg_right hr₁_le (normalizedAbs_nonneg s)
      _ = normalizedAbs F s := one_mul _
      _ < normalizedAbs F N'.det := hs_lt

private lemma main_theorem :
    ∀ (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (d : ℕ)
      [MeasurableSpace (Matrix (Fin d) (Fin d) F)]
      [BorelSpace (Matrix (Fin d) (Fin d) F)]
      (t : 𝒪[F]),
      IsLocalRing.maximalIdeal 𝒪[F] = Ideal.span {t} →
      ∀ (μM : Measure (Matrix (Fin d) (Fin d) F)) [μM.IsAddHaarMeasure]
        (μ : Measure (Matrix.GeneralLinearGroup (Fin d) F)) [μ.IsHaarMeasure],
        μM { M | ∀ i j, M i j ∈ 𝒪[F] } = 1 →
        μ (Set.range (Matrix.GeneralLinearGroup.map 𝒪[F].subtype)) = 1 →
        (∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
          μM (matrixBox a (t : F) α) =
            ENNReal.ofReal ((Nat.card (IsLocalRing.ResidueField ↥𝒪[F]) : ℝ)⁻¹ ^
              (∑ i, ∑ j, α i j))) ∧
        μ.IsMulRightInvariant ∧
        (∀ (S : Set (Matrix.GeneralLinearGroup (Fin d) F)),
          MeasurableSet S →
          μ S = glNormalizationConst F d *
            ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM) ∧
        (∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
          matrixBox a (t : F) α ⊆
            Set.range (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) →
          μ (Units.val ⁻¹' matrixBox a (t : F) α) =
            glNormalizationConst F d * ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) *
              μM (matrixBox a (t : F) α)) := by
  intro F _ _ _ _ d _ _ t ht μM _ μ _ hμM hμ
  let _ : LocallyCompactSpace (Matrix (Fin d) (Fin d) F) := locallyCompactSpace_matrix d
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) F) := secondCountableTopology_matrix d
  let _ : T2Space (Matrix (Fin d) (Fin d) F) := t2Space_matrix d
  have hOE : IsOpenEmbedding (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) :=
    isOpenEmbedding_unitsVal d
  let _ : LocallyCompactSpace (Matrix.GeneralLinearGroup (Fin d) F) := hOE.locallyCompactSpace
  let _ : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin d) F) :=
    hOE.isInducing.secondCountableTopology
  let _ : T2Space (Matrix.GeneralLinearGroup (Fin d) F) := hOE.isEmbedding.t2Space
  have _ : BorelSpace (Matrix.GeneralLinearGroup (Fin d) F) := borelSpace_gl d
  have hME : MeasurableEmbedding
      (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) :=
    hOE.measurableEmbedding
  have hPart1 : ∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
      μM (matrixBox a (t : F) α) =
        ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ (∑ i, ∑ j, α i j)) :=
    fun a α => measure_matrixBox_eq ht μM hμM a α
  let μGL : Measure (Matrix.GeneralLinearGroup (Fin d) F) := μM.comap Units.val
  let densM : Matrix (Fin d) (Fin d) F → ℝ≥0∞ :=
    fun M => ENNReal.ofReal ((normalizedAbs F M.det)⁻¹ ^ d)
  let dens : Matrix.GeneralLinearGroup (Fin d) F → ℝ≥0∞ := fun g => densM g.1
  let ν : Measure (Matrix.GeneralLinearGroup (Fin d) F) := μGL.withDensity dens
  have hdet_ne : ∀ g : Matrix.GeneralLinearGroup (Fin d) F, g.1.det ≠ 0 := fun g =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)
  have hdens_real_cont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin d) F =>
      (normalizedAbs F g.1.det)⁻¹ ^ d) := by
    have h1 : Continuous (fun g : Matrix.GeneralLinearGroup (Fin d) F => normalizedAbs F g.1.det) :=
      continuous_normalizedAbs.comp (continuous_id.matrix_det.comp Units.continuous_val)
    exact (h1.inv₀ (fun g => (normalizedAbs_pos (hdet_ne g)).ne')).pow d
  have hdens_cont : Continuous dens := ENNReal.continuous_ofReal.comp hdens_real_cont
  have hdens_meas : Measurable dens := hdens_cont.measurable
  have hdens_pos : ∀ g : Matrix.GeneralLinearGroup (Fin d) F, 0 < dens g := fun g => by
    simp only [dens, densM, ENNReal.ofReal_pos]
    exact pow_pos (inv_pos.mpr (normalizedAbs_pos (hdet_ne g))) d
  have hμGL_map_left : ∀ h : Matrix.GeneralLinearGroup (Fin d) F,
      μGL.map (h * ·) = ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d) • μGL := by
    intro h
    ext S hS
    rw [Measure.map_apply (continuous_const_mul h).measurable hS, Measure.smul_apply,
      smul_eq_mul, hME.comap_apply, hME.comap_apply]
    have himg : Units.val '' ((h * ·) ⁻¹' S) = (h⁻¹.1 * ·) '' (Units.val '' S) := by
      ext M
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨(h * g).1, ⟨h * g, hg, rfl⟩, ?_⟩
        change (h⁻¹ * (h * g)).1 = g.1
        rw [inv_mul_cancel_left]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨h⁻¹ * g, ?_, rfl⟩
        simpa [mul_inv_cancel_left] using hg
    rw [himg, measure_mul_left_image ht μM hμM h⁻¹]
    congr 2
    have hdet_inv : h⁻¹.1.det = (h.1.det)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_left
      rw [← Matrix.det_mul]
      change (h⁻¹ * h).1.det = 1
      simp
    rw [hdet_inv, normalizedAbs_inv]
  have hμGL_map_right : ∀ h : Matrix.GeneralLinearGroup (Fin d) F,
      μGL.map (· * h) = ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d) • μGL := by
    intro h
    ext S hS
    rw [Measure.map_apply (continuous_mul_const h).measurable hS, Measure.smul_apply,
      smul_eq_mul, hME.comap_apply, hME.comap_apply]
    have himg : Units.val '' ((· * h) ⁻¹' S) = (· * h⁻¹.1) '' (Units.val '' S) := by
      ext M
      constructor
      · rintro ⟨g, hg, rfl⟩
        refine ⟨(g * h).1, ⟨g * h, hg, rfl⟩, ?_⟩
        change ((g * h) * h⁻¹).1 = g.1
        rw [mul_inv_cancel_right]
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
        refine ⟨g * h⁻¹, ?_, rfl⟩
        simpa [inv_mul_cancel_right] using hg
    rw [himg, measure_mul_right_image ht μM hμM h⁻¹]
    congr 2
    have hdet_inv : h⁻¹.1.det = (h.1.det)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_left
      rw [← Matrix.det_mul]
      change (h⁻¹ * h).1.det = 1
      simp
    rw [hdet_inv, normalizedAbs_inv]
  have hν_left : ν.IsMulLeftInvariant := by
    constructor
    intro h
    ext S hS
    rw [Measure.map_apply (continuous_const_mul h).measurable hS,
      withDensity_apply _ ((continuous_const_mul h).measurable hS),
      withDensity_apply _ hS]
    have hdens_eq : ∀ g : Matrix.GeneralLinearGroup (Fin d) F,
        dens g = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) * dens (h * g) := by
      intro g
      simp only [dens, densM]
      rw [← ENNReal.ofReal_mul (pow_nonneg (normalizedAbs_nonneg _) d)]
      congr 1
      change (normalizedAbs F g.1.det)⁻¹ ^ d =
        normalizedAbs F h.1.det ^ d * (normalizedAbs F (h.1 * g.1).det)⁻¹ ^ d
      rw [Matrix.det_mul, normalizedAbs_mul, mul_inv, mul_pow, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (normalizedAbs_pos (hdet_ne h)).ne', one_pow, one_mul]
    calc ∫⁻ g in (h * ·) ⁻¹' S, dens g ∂μGL
        = ∫⁻ g in (h * ·) ⁻¹' S, ENNReal.ofReal (normalizedAbs F h.1.det ^ d) * dens (h * g) ∂μGL := by
          congr 1; ext g; exact hdens_eq g
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ∫⁻ g in (h * ·) ⁻¹' S, dens (h * g) ∂μGL :=
          lintegral_const_mul _ (hdens_meas.comp (continuous_const_mul h).measurable)
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ∫⁻ y in S, dens y ∂(μGL.map (h * ·)) := by
          rw [setLIntegral_map hS hdens_meas (continuous_const_mul h).measurable]
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            (ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d) * ∫⁻ y in S, dens y ∂μGL) := by
          rw [hμGL_map_left h, Measure.restrict_smul, lintegral_smul_measure]
          rfl
      _ = (ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d)) * ∫⁻ y in S, dens y ∂μGL := by
          rw [mul_assoc]
      _ = ∫⁻ y in S, dens y ∂μGL := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (normalizedAbs_nonneg _) d), ← mul_pow,
            mul_inv_cancel₀ (normalizedAbs_pos (hdet_ne h)).ne', one_pow, ENNReal.ofReal_one, one_mul]
  have hν_right : ν.IsMulRightInvariant := by
    constructor
    intro h
    ext S hS
    rw [Measure.map_apply (continuous_mul_const h).measurable hS,
      withDensity_apply _ ((continuous_mul_const h).measurable hS),
      withDensity_apply _ hS]
    have hdens_eq : ∀ g : Matrix.GeneralLinearGroup (Fin d) F,
        dens g = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) * dens (g * h) := by
      intro g
      simp only [dens, densM]
      rw [← ENNReal.ofReal_mul (pow_nonneg (normalizedAbs_nonneg _) d)]
      congr 1
      change (normalizedAbs F g.1.det)⁻¹ ^ d =
        normalizedAbs F h.1.det ^ d * (normalizedAbs F (g.1 * h.1).det)⁻¹ ^ d
      rw [Matrix.det_mul, normalizedAbs_mul, mul_comm (normalizedAbs F g.1.det), mul_inv, mul_pow,
        ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (normalizedAbs_pos (hdet_ne h)).ne', one_pow, one_mul]
    calc ∫⁻ g in (· * h) ⁻¹' S, dens g ∂μGL
        = ∫⁻ g in (· * h) ⁻¹' S, ENNReal.ofReal (normalizedAbs F h.1.det ^ d) * dens (g * h) ∂μGL := by
          congr 1; ext g; exact hdens_eq g
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ∫⁻ g in (· * h) ⁻¹' S, dens (g * h) ∂μGL :=
          lintegral_const_mul _ (hdens_meas.comp (continuous_mul_const h).measurable)
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ∫⁻ y in S, dens y ∂(μGL.map (· * h)) := by
          rw [setLIntegral_map hS hdens_meas (continuous_mul_const h).measurable]
      _ = ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            (ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d) * ∫⁻ y in S, dens y ∂μGL) := by
          rw [hμGL_map_right h, Measure.restrict_smul, lintegral_smul_measure]
          rfl
      _ = (ENNReal.ofReal (normalizedAbs F h.1.det ^ d) *
            ENNReal.ofReal ((normalizedAbs F h.1.det)⁻¹ ^ d)) * ∫⁻ y in S, dens y ∂μGL := by
          rw [mul_assoc]
      _ = ∫⁻ y in S, dens y ∂μGL := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (normalizedAbs_nonneg _) d), ← mul_pow,
            mul_inv_cancel₀ (normalizedAbs_pos (hdet_ne h)).ne', one_pow, ENNReal.ofReal_one, one_mul]
  have hν_fin : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    rw [withDensity_apply _ hK.isClosed.measurableSet]
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdens_real_cont.continuousOn
    have hle : ∫⁻ g in K, dens g ∂μGL ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂μGL := by
      refine setLIntegral_mono' hK.isClosed.measurableSet fun g hg => ?_
      apply ENNReal.ofReal_le_ofReal
      exact le_trans (le_abs_self _) (hC g hg)
    calc ∫⁻ g in K, dens g ∂μGL
        ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂μGL := hle
      _ = ENNReal.ofReal C * μGL K := by simp
      _ < ∞ := by
          apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          rw [hME.comap_apply]
          exact (hK.image Units.continuous_val).measure_lt_top
  have hν_open_pos : Measure.IsOpenPosMeasure ν := by
    constructor
    intro U hU hUne hzero
    rw [withDensity_apply _ hU.measurableSet,
      lintegral_eq_zero_iff hdens_meas] at hzero
    have hμGL_zero : μGL U = 0 := by
      have hae : ∀ᵐ g ∂(μGL.restrict U), False := by
        filter_upwards [hzero] with g hg
        exact (hdens_pos g).ne' hg
      have h0 : (μGL.restrict U) Set.univ = 0 := by
        simpa [ae_iff] using hae
      simpa using h0
    rw [hME.comap_apply] at hμGL_zero
    exact (hOE.isOpenMap _ hU).measure_ne_zero μM (hUne.image _) hμGL_zero
  have _ : ν.IsHaarMeasure := ⟨⟩
  let K₀ : Set (Matrix.GeneralLinearGroup (Fin d) F) :=
    Set.range (Matrix.GeneralLinearGroup.map 𝒪[F].subtype)
  have hν_K₀ : ν K₀ = ENNReal.ofReal (∏ k ∈ Finset.Icc 1 d, (1 - (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k)) := by
    classical
    let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
    let π : 𝒪[F] →+* 𝓀[F] := IsLocalRing.residue 𝒪[F]
    have hπ_surj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let rep : 𝓀[F] → 𝒪[F] := Function.surjInv hπ_surj
    have hrep : ∀ c : 𝓀[F], π (rep c) = c := Function.surjInv_eq hπ_surj
    let lift : Matrix.GeneralLinearGroup (Fin d) 𝓀[F] → Matrix (Fin d) (Fin d) F :=
      fun g => Matrix.of fun i j => (rep (g.1 i j) : F)
    let B : Matrix.GeneralLinearGroup (Fin d) 𝓀[F] → Set (Matrix (Fin d) (Fin d) F) :=
      fun g => matrixBox (lift g) (t : F) (fun _ _ => 1)
    have hUnion : Units.val '' K₀ = ⋃ g : Matrix.GeneralLinearGroup (Fin d) 𝓀[F], B g := by
      ext M
      constructor
      · rintro ⟨_, ⟨g₀, rfl⟩, rfl⟩
        have hg₀_unit : IsUnit (g₀.1.map π) := by
          rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
            isUnit_iff_ne_zero, IsLocalRing.residue_ne_zero_iff_isUnit]
          exact (Matrix.isUnit_iff_isUnit_det g₀.1).mp g₀.isUnit
        refine mem_iUnion.mpr ⟨hg₀_unit.unit, ?_⟩
        intro i j
        have hsub : g₀.1 i j - rep (π (g₀.1 i j)) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
          rw [← IsLocalRing.residue_eq_zero_iff]
          change π (g₀.1 i j - rep (π (g₀.1 i j))) = 0
          rw [map_sub, hrep, sub_self]
        rw [ht, Ideal.mem_span_singleton] at hsub
        obtain ⟨r, hr⟩ := hsub
        refine ⟨r, ?_⟩
        have hval : (g₀.1 i j : F) - (rep (π (g₀.1 i j)) : F) = (t : F) * (r : F) :=
          congrArg Subtype.val hr
        change (g₀.1 i j : F) = (rep (π (g₀.1 i j)) : F) + (t : F) ^ (1 : ℤ) * (r : F)
        rw [zpow_one, ← hval]
        ring
      · intro hM
        obtain ⟨g, hg⟩ := mem_iUnion.mp hM
        have hM_int : ∀ i j, M i j ∈ 𝒪[F] := by
          intro i j
          obtain ⟨r, hr⟩ := hg i j
          rw [hr, zpow_one]
          exact add_mem (rep (g.1 i j)).2 (mul_mem t.2 r.2)
        let M₀ : Matrix (Fin d) (Fin d) 𝒪[F] := Matrix.of fun i j => ⟨M i j, hM_int i j⟩
        have hM₀_red : M₀.map π = g.1 := by
          ext i j
          obtain ⟨r, hr⟩ := hg i j
          have hsub : M₀ i j - rep (g.1 i j) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
            rw [ht, Ideal.mem_span_singleton]
            refine ⟨r, Subtype.ext ?_⟩
            change M i j - (rep (g.1 i j) : F) = (t : F) * (r : F)
            rw [hr, zpow_one]
            simp only [lift, Matrix.of_apply]
            ring
          have h0 : π (M₀ i j - rep (g.1 i j)) = 0 :=
            (IsLocalRing.residue_eq_zero_iff _).mpr hsub
          rw [map_sub, hrep, sub_eq_zero] at h0
          exact h0
        have hM₀_unit : IsUnit M₀ := by
          rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit,
            ← isUnit_iff_ne_zero]
          change IsUnit (π M₀.det)
          rw [RingHom.map_det, RingHom.mapMatrix_apply, hM₀_red]
          exact (Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit
        refine ⟨Matrix.GeneralLinearGroup.map 𝒪[F].subtype hM₀_unit.unit, ⟨hM₀_unit.unit, rfl⟩, ?_⟩
        ext i j
        rfl
    have hDisj : Pairwise (Disjoint on B) := by
      intro g₁ g₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro M hM₁ hM₂
      apply hne
      ext i j
      obtain ⟨r₁, hr₁⟩ := hM₁ i j
      obtain ⟨r₂, hr₂⟩ := hM₂ i j
      have hdiff : (rep (g₁.1 i j) : F) - (rep (g₂.1 i j) : F) = (t : F) * ((r₂ : F) - (r₁ : F)) := by
        simp only [lift, Matrix.of_apply, zpow_one] at hr₁ hr₂
        have h1 : (rep (g₁.1 i j) : F) + (t : F) * (r₁ : F) =
            (rep (g₂.1 i j) : F) + (t : F) * (r₂ : F) := hr₁.symm.trans hr₂
        have h2 : (rep (g₁.1 i j) : F) - (rep (g₂.1 i j) : F) =
            ((rep (g₁.1 i j) : F) + (t : F) * (r₁ : F)) - (rep (g₂.1 i j) : F) - (t : F) * (r₁ : F) := by
          ring
        rw [h2, h1]; ring
      have hmem : rep (g₁.1 i j) - rep (g₂.1 i j) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        rw [ht, Ideal.mem_span_singleton]
        exact ⟨r₂ - r₁, Subtype.ext hdiff⟩
      have h0 : π (rep (g₁.1 i j) - rep (g₂.1 i j)) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hmem
      rw [map_sub, hrep, hrep, sub_eq_zero] at h0
      exact h0
    have hK₀_open : IsOpen K₀ := by
      have himg_open : IsOpen (Units.val '' K₀) := by
        rw [hUnion]
        exact isOpen_iUnion fun g => isOpen_matrixBox ht (lift g) (fun _ _ => 1)
      have hpre : K₀ = Units.val ⁻¹' (Units.val '' K₀) :=
        (Set.preimage_image_eq K₀ Units.val_injective).symm
      rw [hpre]
      exact himg_open.preimage Units.continuous_val
    have hdens_K₀ : ∀ g ∈ K₀, dens g = 1 := by
      rintro _ ⟨g₀, rfl⟩
      simp only [dens, densM]
      have hdet_u : (Matrix.GeneralLinearGroup.map 𝒪[F].subtype g₀).1.det =
          ((Matrix.GeneralLinearGroup.det g₀ : 𝒪[F]ˣ).1 : F) := by
        change (g₀.1.map 𝒪[F].subtype).det = (g₀.1.det : F)
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        rfl
      rw [hdet_u, normalizedAbs_unit_eq_one, inv_one, one_pow, ENNReal.ofReal_one]
    rw [withDensity_apply _ hK₀_open.measurableSet]
    have hint1 : ∫⁻ g in K₀, dens g ∂μGL = ∫⁻ _ in K₀, 1 ∂μGL :=
      setLIntegral_congr_fun hK₀_open.measurableSet hdens_K₀
    rw [hint1, setLIntegral_one, hME.comap_apply, hUnion,
      measure_iUnion hDisj (fun g => (isOpen_matrixBox ht (lift g) (fun _ _ => 1)).measurableSet)]
    have hμB : ∀ g : Matrix.GeneralLinearGroup (Fin d) 𝓀[F],
        μM (B g) = ENNReal.ofReal ((Nat.card 𝓀[F] : ℝ)⁻¹ ^ (d * d)) := by
      intro g
      rw [hPart1 (lift g) (fun _ _ => 1)]
      congr 1
      have hsum : (∑ _i : Fin d, ∑ _j : Fin d, (1 : ℤ)) = ((d * d : ℕ) : ℤ) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [hsum, zpow_natCast]
    simp_rw [hμB, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), card_GL_mul_inv_pow_eq d]
  have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 d, (1 - (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k) :=
    gl_factor_prod_pos d
  have hC_mul_νK₀ : glNormalizationConst F d * ν K₀ = 1 := by
    rw [glNormalizationConst, hν_K₀,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hprod_pos.le),
      inv_mul_cancel₀ hprod_pos.ne', ENNReal.ofReal_one]
  have hμ_eq_ν : μ = glNormalizationConst F d • ν := by
    have hsmul := Measure.isMulLeftInvariant_eq_smul_of_regular μ ν
    have hval := congrArg (fun m : Measure (Matrix.GeneralLinearGroup (Fin d) F) => m K₀) hsmul
    rw [hμ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hval
    have hνK₀_ne0 : ν K₀ ≠ 0 := by
      rw [hν_K₀, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact hprod_pos
    have hνK₀_ne_top : ν K₀ ≠ ∞ := by
      rw [hν_K₀]
      exact ENNReal.ofReal_ne_top
    have hc : (Measure.haarScalarFactor μ ν : ℝ≥0∞) = glNormalizationConst F d := by
      calc (Measure.haarScalarFactor μ ν : ℝ≥0∞)
          = (Measure.haarScalarFactor μ ν : ℝ≥0∞) * (ν K₀ * glNormalizationConst F d) := by
            rw [mul_comm (ν K₀), hC_mul_νK₀, mul_one]
        _ = ((Measure.haarScalarFactor μ ν : ℝ≥0∞) * ν K₀) * glNormalizationConst F d := by
            rw [mul_assoc]
        _ = 1 * glNormalizationConst F d := by rw [← hval]
        _ = glNormalizationConst F d := one_mul _
    rw [hsmul]
    ext S _
    rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, hc]
  have hPart2 : μ.IsMulRightInvariant := by
    rw [hμ_eq_ν]
    constructor
    intro h
    rw [Measure.map_smul, hν_right.map_mul_right_eq_self]
  have hPart3 : ∀ (S : Set (Matrix.GeneralLinearGroup (Fin d) F)),
      MeasurableSet S →
      μ S = glNormalizationConst F d *
        ∫⁻ x in (Units.val '' S), ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM := by
    intro S hS
    rw [hμ_eq_ν, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS]
    congr 1
    have hmap_rest : (μGL.restrict S).map Units.val = μM.restrict (Units.val '' S) := by
      rw [hME.restrict_comap, hME.map_comap, Measure.restrict_restrict hME.measurableSet_range,
        inter_eq_right.mpr (image_subset_range _ _)]
    calc ∫⁻ g in S, densM g.1 ∂μGL
        = ∫⁻ x, densM x ∂((μGL.restrict S).map Units.val) := (hME.lintegral_map densM).symm
      _ = ∫⁻ x in Units.val '' S, densM x ∂μM := by rw [hmap_rest]
  have hPart4 : ∀ (a : Matrix (Fin d) (Fin d) F) (α : Fin d → Fin d → ℤ),
      matrixBox a (t : F) α ⊆
        Set.range (Units.val : Matrix.GeneralLinearGroup (Fin d) F → Matrix (Fin d) (Fin d) F) →
      μ (Units.val ⁻¹' matrixBox a (t : F) α) =
        glNormalizationConst F d * ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) *
          μM (matrixBox a (t : F) α) := by
    intro a α hA
    have hA_open : IsOpen (matrixBox a (t : F) α) := isOpen_matrixBox ht a α
    have hpre_meas : MeasurableSet (Units.val ⁻¹' matrixBox a (t : F) α) :=
      (hA_open.preimage Units.continuous_val).measurableSet
    rw [hPart3 _ hpre_meas, Set.image_preimage_eq_iff.mpr hA]
    have hcongr : ∫⁻ x in matrixBox a (t : F) α,
        ENNReal.ofReal ((normalizedAbs F x.det)⁻¹ ^ d) ∂μM =
        ∫⁻ _ in matrixBox a (t : F) α,
        ENNReal.ofReal ((normalizedAbs F a.det)⁻¹ ^ d) ∂μM := by
      refine setLIntegral_congr_fun hA_open.measurableSet fun x hx => ?_
      rw [normalizedAbs_det_eq_of_mem_matrixBox hA hx]
    rw [hcongr, setLIntegral_const, mul_assoc]
  exact ⟨hPart1, hPart2, hPart3, hPart4⟩

end GLHaarAndBoxes

end OMA.S_mo_386701.Proof

theorem OMA.solution : type_of% @OMA.S_mo_386701.main :=
  OMA.S_mo_386701.Proof.main_theorem
