import OMAStatements.S_mo_67085

open scoped NumberField BigOperators IntermediateField nonZeroDivisors ENNReal NNReal
open NumberField Module MeasureTheory OMA.S_mo_67085

namespace OMA_mo_67085

private theorem archProduct {K : Type*} [Field K] [NumberField K]
    (x y : K) :
    (∏ v : InfinitePlace K, (max (v x) (v y)) ^ v.mult) =
      ∏ σ : K →+* ℂ, max ‖σ x‖ ‖σ y‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← InfinitePlace.card_filter_mk_eq]
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  rw [← (Finset.mem_filter.mp hσ).2]
  rfl

private theorem relativeFormula {K : Type*} [Field K] [NumberField K]
    (a b : 𝓞 K) (hb : b ≠ 0) :
    Height.mulHeight₁ ((a : K) / (b : K)) * (Ideal.absNorm (Ideal.span {a, b}) : ℝ) =
      ∏ σ : K →+* ℂ, max ‖σ (a : K)‖ ‖σ (b : K)‖ := by
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb
  have htuple : ![(a : K), (b : K)] ≠ 0 := by
    intro h
    exact hbK (congrFun h 1)
  have htuple' : ![a, b] ≠ 0 := by
    intro h
    exact hb (congrFun h 1)
  have hnorm := NumberField.absNorm_mul_finprod_finitePlace_eq_one htuple'
  have hrange : Set.range ![a, b] = {a, b} := by
    ext z
    simp [or_comm]
  have hcoe (i : Fin 2) : ((![a, b] i : 𝓞 K) : K) = ![(a : K), (b : K)] i := by
    fin_cases i <;> rfl
  rw [hrange] at hnorm
  simp_rw [hcoe] at hnorm
  rw [Height.mulHeight₁_div_eq_mulHeight, NumberField.mulHeight_eq htuple,
    mul_assoc, mul_comm (∏ᶠ v : FinitePlace K, ⨆ i, v (![(a : K), (b : K)] i)),
    hnorm, mul_one, ← archProduct]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact Finite.le_ciSup_of_le 0 le_rfl
  · exact Finite.le_ciSup_of_le 1 le_rfl

private theorem archProduct_extension {F K : Type*}
    [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsScalarTower ℚ F K]
    (g : (F →+* ℂ) → ℝ) :
    (∏ σ : K →+* ℂ, g (σ.comp (algebraMap F K))) =
      (∏ τ : F →+* ℂ, g τ) ^ finrank F K := by
  classical
  rw [← Finset.prod_fiberwise' Finset.univ (fun σ : K →+* ℂ ↦ σ.comp (algebraMap F K)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Finset.prod_const]
  congr 1
  let : Algebra F ℂ := τ.toAlgebra
  let e : {σ : K →+* ℂ // σ.comp (algebraMap F K) = τ} ≃ (K →ₐ[F] ℂ) :=
    { toFun := fun σ ↦ ⟨σ.1, fun x ↦ RingHom.congr_fun σ.2 x⟩
      invFun := fun σ ↦ ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr
    ((Equiv.subtypeEquivRight fun σ ↦ by simp).trans e)).trans (AlgHom.card F K ℂ)

private theorem ideal_pair_ne_bot {K : Type*} [Field K] [NumberField K]
    (a b : 𝓞 K) (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  intro h
  have hm : b ∈ Ideal.span ({a, b} : Set (𝓞 K)) := Ideal.subset_span (by simp)
  exact hb (by simpa [h] using hm)

/-- Extending the field raises both the archimedean product and the ideal norm
to the relative degree. -/
private theorem relativeHeight_extension {F K : Type*}
    [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsScalarTower ℚ F K]
    (x : F) :
    Height.mulHeight₁ (algebraMap F K x) = Height.mulHeight₁ x ^ finrank F K := by
  let : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  let f := algebraMap (𝓞 F) (𝓞 K)
  have hf (c : 𝓞 F) : (f c : K) = algebraMap F K (c : F) := rfl
  have hb' : f b ≠ 0 := fun hzero ↦
    hb₀ (RingOfIntegers.algebraMap.injective F K (by simpa [f] using hzero))
  have hdiv : (f a : K) / (f b : K) = algebraMap F K x := by
    rw [hf, hf, ← map_div₀]
    exact congrArg (algebraMap F K) h
  have hnorm : Ideal.absNorm (Ideal.span {f a, f b}) =
      Ideal.absNorm (Ideal.span {a, b}) ^ finrank F K := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.absNorm_algebraMap (𝓞 F) (𝓞 K)]
    congr 1
    rw [Ideal.map_span, Set.image_pair]
  have horig := relativeFormula a b hb₀
  change Height.mulHeight₁ ((algebraMap (𝓞 F) F) a / (algebraMap (𝓞 F) F) b) * _ = _ at horig
  rw [h] at horig
  have hext := relativeFormula (f a) (f b) hb'
  rw [hdiv, hnorm, Nat.cast_pow] at hext
  simp only [hf] at hext
  change _ = ∏ σ : K →+* ℂ, (fun τ : F →+* ℂ ↦ max ‖τ (a : F)‖ ‖τ (b : F)‖)
    (σ.comp (algebraMap F K)) at hext
  rw [archProduct_extension (K := K) (fun τ ↦ max ‖τ (a : F)‖ ‖τ (b : F)‖),
    ← horig, mul_pow] at hext
  exact mul_right_cancel₀ (pow_ne_zero _ (by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (ideal_pair_ne_bot a b hb₀)))) hext

private theorem absHeight_pow {K : Type*} [Field K] [NumberField K] (x : K) :
    NumberField.absMulHeight₁ x ^ finrank ℚ K = Height.mulHeight₁ x := by
  let F := ℚ⟮x⟯
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hx
  let : NumberField F := {}
  let y : F := IntermediateField.AdjoinSimple.gen ℚ x
  have hdeg : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have hy : 0 ≤ Height.mulHeight₁ y := (Height.one_le_mulHeight₁ y).trans' zero_le_one
  rw [NumberField.absMulHeight₁, dif_pos hx]
  change ((Height.mulHeight₁ y) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank ℚ K = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, ← finrank_mul_finrank ℚ F K, Nat.cast_mul,
    ← mul_assoc, inv_mul_cancel₀ hdeg, one_mul, Real.rpow_natCast,
    ← relativeHeight_extension (K := K) y]
  rfl

private theorem minkowskiBound_inv_ideal {K : Type*} [Field K] [NumberField K]
    (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    let I := Units.mk0 (J : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
    mixedEmbedding.minkowskiBound K I⁻¹ =
      ENNReal.ofReal ((mixedEmbedding.minkowskiBound K 1).toReal / (J.absNorm : ℝ)) := by
  classical
  intro I
  have hn : (0 : ℝ) ≤ (J.absNorm : ℝ)⁻¹ := by positivity
  have hnorm : (FractionalIdeal.absNorm (↑(I⁻¹) : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (J.absNorm : ℝ)⁻¹ := by
    change (FractionalIdeal.absNorm ((J : FractionalIdeal (𝓞 K)⁰ K)⁻¹) : ℝ) = _
    rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm, Rat.cast_inv, Rat.cast_natCast]
  rw [div_eq_inv_mul, ENNReal.ofReal_mul hn,
    ENNReal.ofReal_toReal (mixedEmbedding.minkowskiBound_lt_top K 1).ne]
  simp only [mixedEmbedding.minkowskiBound,
    mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis, hnorm,
    Units.val_one, mul_assoc]
  rw [mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis K 1]
  simp

/-- Apply Minkowski's theorem to the inverse of the ideal generated by the pair, with
each radius divided by the corresponding archimedean maximum. -/
private theorem boundedPair {K : Type*} [Field K] [NumberField K]
    {B : ℝ} (hB : 1 ≤ B) (x : K) (hx : absMulHeight₁ x ≤ B) :
    let C := (mixedEmbedding.minkowskiBound K 1).toReal + 1
    ∃ a ∈ integerBox K (C * B), ∃ b ∈ integerBox K (C * B), b ≠ 0 ∧ x = (a : K) / (b : K) := by
  classical
  intro C
  have hC₁ : 1 ≤ C := by
    dsimp [C]
    linarith [ENNReal.toReal_nonneg (a := mixedEmbedding.minkowskiBound K 1)]
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb₀ : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb₀
  let J : Ideal (𝓞 K) := Ideal.span {a, b}
  have hJ : J ≠ ⊥ := ideal_pair_ne_bot a b hb₀
  have hN : 0 < (J.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ)
  let I := Units.mk0 (J : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
  let t (v : InfinitePlace K) := max (v (a : K)) (v (b : K))
  have ht (v : InfinitePlace K) : 0 < t v := (InfinitePlace.pos_iff.mpr hbK).trans_le (le_max_right _ _)
  let f (v : InfinitePlace K) : ℝ≥0 := ⟨C * B / t v, by positivity [ht v]⟩
  have hprod : (∏ v, (t v) ^ v.mult) = absMulHeight₁ x ^ finrank ℚ K * (J.absNorm : ℝ) := by
    have h := relativeFormula a b hb₀
    change (a : K) / (b : K) = x at hab
    rw [archProduct, absHeight_pow, ← h, hab]
  have hheight : 0 ≤ absMulHeight₁ x := by
    unfold absMulHeight₁
    split
    · exact Real.rpow_nonneg (zero_le_one.trans (Height.one_le_mulHeight₁ _)) _
    · exact zero_le_one
  have hprod_f : (∏ v : InfinitePlace K, (f v : ℝ) ^ v.mult) =
      (C * B) ^ finrank ℚ K / (∏ v, (t v) ^ v.mult) := by
    change (∏ v : InfinitePlace K, (C * B / t v) ^ v.mult) = _
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hM : (mixedEmbedding.minkowskiBound K 1).toReal / (J.absNorm : ℝ) <
      ∏ v : InfinitePlace K, (f v : ℝ) ^ v.mult := by
    have hM₀ : 0 ≤ (mixedEmbedding.minkowskiBound K 1).toReal := ENNReal.toReal_nonneg
    have hP : 0 < ∏ v : InfinitePlace K, (t v) ^ v.mult :=
      Finset.prod_pos fun v _ ↦ pow_pos (ht v) _
    have hle : (∏ v : InfinitePlace K, (t v) ^ v.mult) ≤ B ^ finrank ℚ K * (J.absNorm : ℝ) := by
      rw [hprod]
      gcongr
    have hlt : (mixedEmbedding.minkowskiBound K 1).toReal < C ^ finrank ℚ K :=
      (lt_add_one _).trans_le (le_self_pow₀ hC₁ (finrank_pos (R := ℚ) (M := K)).ne')
    rw [hprod_f, lt_div_iff₀ hP, mul_pow]
    calc
      _ ≤ ((mixedEmbedding.minkowskiBound K 1).toReal / (J.absNorm : ℝ)) *
          (B ^ finrank ℚ K * (J.absNorm : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hM₀ hN.le)
      _ = (mixedEmbedding.minkowskiBound K 1).toReal * B ^ finrank ℚ K := by
        field_simp
      _ < _ := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_one.trans_le hB) _)
  have hvol : mixedEmbedding.minkowskiBound K I⁻¹ < volume (mixedEmbedding.convexBodyLT K f) := by
    rw [minkowskiBound_inv_ideal J hJ, mixedEmbedding.convexBodyLT_volume]
    have hp : 0 < ∏ v : InfinitePlace K, (f v : ℝ) ^ v.mult :=
      (div_nonneg ENNReal.toReal_nonneg hN.le).trans_lt hM
    refine ((ENNReal.ofReal_lt_ofReal_iff hp).mpr hM).trans_le ?_
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    calc
      _ = ∏ v : InfinitePlace K, (f v : ℝ≥0∞) ^ v.mult := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [ENNReal.ofReal_pow (f v).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by
        simp only [ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow]
        apply le_mul_of_one_le_left'
        rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
        exact mixedEmbedding.one_le_convexBodyLTFactor K
  obtain ⟨s, hs, hs₀, hsbound⟩ := mixedEmbedding.exists_ne_zero_mem_ideal_lt K I⁻¹ hvol
  change s ∈ (J : FractionalIdeal (𝓞 K)⁰ K)⁻¹ at hs
  have getInt (c : 𝓞 K) (hc : c ∈ J) : ∃ d : 𝓞 K, (d : K) = s * (c : K) := by
    apply (FractionalIdeal.mem_one_iff _).mp
    exact (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)).mp hs
      (c : K) ((FractionalIdeal.mem_coeIdeal _).mpr ⟨c, hc, rfl⟩)
  obtain ⟨a', ha'⟩ := getInt a (Ideal.subset_span (by simp))
  obtain ⟨b', hb'⟩ := getInt b (Ideal.subset_span (by simp))
  have placeBound (v : InfinitePlace K) : v s * t v ≤ C * B := by
    have h := hsbound v
    change v s < C * B / t v at h
    exact ((lt_div_iff₀ (ht v)).mp h).le
  have boxMem (c d : 𝓞 K) (hd : (d : K) = s * (c : K))
      (hc : ∀ v : InfinitePlace K, v (c : K) ≤ t v) : d ∈ integerBox K (C * B) := by
    intro σ
    let v := InfinitePlace.mk σ
    change v (d : K) ≤ C * B
    rw [hd, map_mul]
    exact (mul_le_mul_of_nonneg_left (hc v) (apply_nonneg v _)).trans (placeBound v)
  refine ⟨a', boxMem a a' ha' (fun _ ↦ le_max_left _ _),
    b', boxMem b b' hb' (fun _ ↦ le_max_right _ _), ?_, ?_⟩
  · intro h
    simp [h, hs₀, hbK] at hb'
  · change (a : K) / (b : K) = x at hab
    rw [ha', hb', mul_div_mul_left _ _ hs₀, hab]


private theorem eq_zero_of_all_norm_lt_one {K : Type*} [Field K] [NumberField K]
    (c : 𝓞 K) (hc : ∀ σ : K →+* ℂ, ‖σ (c : K)‖ < 1) : c = 0 := by
  classical
  by_contra hne
  have hn : 0 < (Ideal.span {c}).absNorm := by
    exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Ideal.span_singleton_eq_bot.not.mpr hne))
  have hnorm : (∏ v : InfinitePlace K, v (c : K) ^ v.mult) = (Ideal.span {c}).absNorm := by
    rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton,
      RingOfIntegers.coe_eq_algebraMap,
      Algebra.norm_localization ℤ ℤ⁰ (Rₘ := ℚ) (Sₘ := K)]
    simp [Nat.cast_natAbs, Int.cast_abs, Rat.cast_abs]
  have hlt : (∏ v : InfinitePlace K, v (c : K) ^ v.mult) < 1 := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (InfinitePlace K)))]
    refine Finset.prod_lt_prod_of_nonempty ?_ ?_ ?_
    · intro v _
      exact pow_pos (InfinitePlace.pos_iff.mpr (by exact_mod_cast hne)) _
    · intro v _
      apply pow_lt_one₀ (apply_nonneg v _)
      · rw [← InfinitePlace.norm_embedding_eq]
        exact hc v.embedding
      · exact v.mult_ne_zero
    · exact Finset.univ_nonempty
  rw [hnorm] at hlt
  exact (not_lt_of_ge (by exact_mod_cast hn : (1 : ℝ) ≤ _)) hlt

/-- Two distinct integers in the box cannot have the same residue modulo an integer greater
than the diameter of the box. -/
private theorem countBox {K : Type*} [Field K] [NumberField K]
    {C B : ℝ} (hC : 0 < C) (hB : 1 ≤ B) :
    (integerBox K (C * B)).Finite ∧
      ((integerBox K (C * B)).ncard : ℝ) ≤ (2 * C + 2) ^ finrank ℚ K * B ^ finrank ℚ K := by
  let m := ⌈2 * (C * B)⌉₊ + 1
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hm : 2 * (C * B) < (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil (2 * (C * B))]
  have hm₀ : m ≠ 0 := by simp [m]
  have hI : I ≠ ⊥ := by simp [I, hm₀]
  let : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
    (Ideal.absNorm_eq_zero_iff.not.mpr hI)
  have hinj : Set.InjOn (Ideal.Quotient.mk I) (integerBox K (C * B)) := by
    intro a ha b hb hab
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hab)
    rw [mul_comm c] at hc
    have hcz : c = 0 := by
      apply eq_zero_of_all_norm_lt_one
      intro σ
      have h := congrArg (fun z : 𝓞 K ↦ ‖σ (z : K)‖) hc
      change ‖σ (((m : 𝓞 K) * c : 𝓞 K) : K)‖ = ‖σ ((a - b : 𝓞 K) : K)‖ at h
      push_cast at h
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, map_sub] at h
      have hle := (norm_sub_le (σ (a : K)) (σ (b : K))).trans (add_le_add (ha σ) (hb σ))
      rw [← h] at hle
      by_contra! hge
      have hmp : (0 : ℝ) ≤ m := by positivity
      linarith [mul_le_mul_of_nonneg_left hge hmp]
    simpa [hcz, eq_comm, sub_eq_zero] using hc
  have hf : (integerBox K (C * B)).Finite :=
    Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hf, ?_⟩
  have hcard := Set.ncard_le_ncard_of_injOn (Ideal.Quotient.mk I)
    (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) hinj
  rw [Set.ncard_univ, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hcard
  calc
    _ ≤ (m : ℝ) ^ finrank ℚ K := by exact_mod_cast hcard
    _ ≤ ((2 * C + 2) * B) ^ finrank ℚ K := by
      gcongr
      dsimp [m]
      push_cast
      nlinarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (C * B) by positivity)]
    _ = _ := mul_pow _ _ _

end OMA_mo_67085

open OMA_mo_67085 in
theorem OMA.solution : type_of% @OMA.S_mo_67085.main := by
  intro K _ _
  refine ⟨?_, ?_⟩
  · intro a b hb
    rw [absHeight_pow]
    exact relativeFormula a b hb
  · let C := (mixedEmbedding.minkowskiBound K 1).toReal + 1
    have hC : 0 < C := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
    refine ⟨C, (2 * C + 2) ^ finrank ℚ K, hC, by positivity, ?_⟩
    intro B hB
    obtain ⟨hf, hcard⟩ := countBox (K := K) hC hB
    exact ⟨hf, hcard, fun x hx ↦ boundedPair hB x hx⟩
