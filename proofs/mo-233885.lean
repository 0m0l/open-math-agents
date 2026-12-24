import OMAStatements.S_mo_233885

open OMA.S_mo_233885
open NumberField IsDedekindDomain Filter Topology

namespace OMA.P_mo_233885

noncomputable def poly2 : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2

lemma poly2_natDegree : poly2.natDegree = 2 := by
  unfold poly2
  compute_degree!

lemma poly2_monic : poly2.Monic := by
  unfold poly2
  exact Polynomial.monic_X_pow_sub_C 2 (by norm_num)

lemma poly2_irreducible : Irreducible poly2 := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [poly2_natDegree]
    decide
  · intro q hq
    rw [Polynomial.IsRoot.def] at hq
    simp only [poly2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hq
    have hreal : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
    have habs : |(q : ℝ)| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, hreal]
    exact irrational_sqrt_two ⟨|q|, by rw [Rat.cast_abs]; exact habs⟩

instance : Fact (Irreducible poly2) := ⟨poly2_irreducible⟩

abbrev F : Type := AdjoinRoot poly2

lemma finrank_F : Module.finrank ℚ F = 2 := by
  rw [(AdjoinRoot.powerBasis poly2_monic.ne_zero).finrank, AdjoinRoot.powerBasis_dim, poly2_natDegree]

instance : FiniteDimensional ℚ F :=
  (AdjoinRoot.powerBasis poly2_monic.ne_zero).finite

instance : NumberField F where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  to_finiteDimensional := inferInstance

noncomputable def rF : F := AdjoinRoot.root poly2

lemma rF_sq : rF ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root poly2
  rw [poly2, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C, map_ofNat, sub_eq_zero] at h
  exact h

lemma rF_isIntegral : IsIntegral ℤ rF := by
  refine ⟨Polynomial.X ^ 2 - 2, Polynomial.monic_X_pow_sub_C 2 (by norm_num), ?_⟩
  simp [rF_sq]

noncomputable def rO : 𝓞 F := ⟨rF, rF_isIntegral⟩

lemma rO_sq : rO ^ 2 = 2 := by
  ext
  exact rF_sq

noncomputable def etaO : (𝓞 F)ˣ where
  val := 1 + rO
  inv := -1 + rO
  val_inv := by
    have h : (1 + rO) * (-1 + rO) = rO ^ 2 - 1 := by ring
    rw [h, rO_sq]
    norm_num
  inv_val := by
    have h : (-1 + rO) * (1 + rO) = rO ^ 2 - 1 := by ring
    rw [h, rO_sq]
    norm_num

noncomputable def uO : (𝓞 F)ˣ := etaO ^ 2

noncomputable def embReal : F →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt 2) (by
    simp only [poly2, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_ofNat, map_ofNat,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sub_self])

lemma embReal_uO : embReal ((uO : 𝓞 F) : F) = (1 + Real.sqrt 2) ^ 2 := by
  change embReal ((1 + rF) ^ 2) = (1 + Real.sqrt 2) ^ 2
  rw [map_pow, map_add, map_one]
  simp [embReal, rF]

lemma uO_pow_ne_one {N : ℕ} (hN : N ≠ 0) : ((uO : 𝓞 F) : F) ^ N ≠ 1 := by
  intro h
  have h1 : embReal (((uO : 𝓞 F) : F) ^ N) = 1 := by rw [h, map_one]
  rw [map_pow, embReal_uO] at h1
  have hgt : (1 : ℝ) < (1 + Real.sqrt 2) ^ 2 := by
    have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hpow : (1 : ℝ) < ((1 + Real.sqrt 2) ^ 2) ^ N := one_lt_pow₀ hgt hN
  linarith

lemma three_not_isUnit_O : ¬ IsUnit (3 : 𝓞 F) := by
  rintro ⟨u, hu⟩
  have hval : ((u⁻¹ : (𝓞 F)ˣ) : F) = algebraMap ℚ F (1 / 3) := by
    have hmul : (3 : F) * ((u⁻¹ : (𝓞 F)ˣ) : F) = 1 := by
      have h1 : (3 : 𝓞 F) * (u⁻¹ : (𝓞 F)ˣ) = 1 := by rw [← hu]; exact Units.mul_inv u
      simpa [map_mul, map_ofNat, map_one] using congrArg (algebraMap (𝓞 F) F) h1
    have h3 : (3 : F) ≠ 0 := by norm_num
    rw [map_div₀, map_one, map_ofNat]
    exact eq_div_of_mul_eq h3 (by rw [mul_comm]; exact hmul)
  have hint : IsIntegral ℤ (algebraMap ℚ F (1 / 3)) := by
    rw [← hval]
    exact (u⁻¹ : (𝓞 F)ˣ).1.2
  have hintQ : IsIntegral ℤ (1 / 3 : ℚ) :=
    (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  have h3z : (3 : ℚ) * (z : ℚ) = 1 := by
    rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz]
    norm_num
  have h3z' : (3 : ℤ) * z = 1 := by exact_mod_cast h3z
  omega

lemma exists_v_above_three : ∃ v : HeightOneSpectrum (𝓞 F), (3 : 𝓞 F) ∈ v.asIdeal := by
  have hne : Ideal.span {(3 : 𝓞 F)} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨y, hy⟩
    exact three_not_isUnit_O (isUnit_iff_exists_inv.mpr ⟨y, hy.symm⟩)
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hne
  have h3m : (3 : 𝓞 F) ∈ m := hm_le (Ideal.subset_span rfl)
  have hm_bot : m ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at h3m
    exact absurd h3m (by norm_num)
  exact ⟨⟨m, hm_max.isPrime, hm_bot⟩, h3m⟩

lemma zmod3_sq_ne_two : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide

lemma nine_le_card_quotient (v : HeightOneSpectrum (𝓞 F)) (h3 : (3 : 𝓞 F) ∈ v.asIdeal) :
    9 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have hchar3 : (3 : 𝓞 F ⧸ v.asIdeal) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk v.asIdeal) 3]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
  have : CharP (𝓞 F ⧸ v.asIdeal) 3 := by
    refine (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr ?_
    exact_mod_cast hchar3
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Algebra (ZMod 3) (𝓞 F ⧸ v.asIdeal) := ZMod.algebra (𝓞 F ⧸ v.asIdeal) 3
  have hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = 3 ^ Module.finrank (ZMod 3) (𝓞 F ⧸ v.asIdeal) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hpos : 0 < Module.finrank (ZMod 3) (𝓞 F ⧸ v.asIdeal) := Module.finrank_pos
  have hne1 : Module.finrank (ZMod 3) (𝓞 F ⧸ v.asIdeal) ≠ 1 := by
    intro h1
    have hbij : Function.Bijective (algebraMap (ZMod 3) (𝓞 F ⧸ v.asIdeal)) := by
      refine ⟨RingHom.injective _, ?_⟩
      have hcard_eq : Fintype.card (ZMod 3) = Fintype.card (𝓞 F ⧸ v.asIdeal) := by
        rw [ZMod.card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, h1, pow_one]
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨RingHom.injective _, hcard_eq⟩ |>.2
    obtain ⟨a, ha⟩ := hbij.2 (Ideal.Quotient.mk v.asIdeal rO)
    have hsq : algebraMap (ZMod 3) (𝓞 F ⧸ v.asIdeal) (a ^ 2) =
        algebraMap (ZMod 3) (𝓞 F ⧸ v.asIdeal) 2 := by
      rw [map_pow, ha, ← map_pow, rO_sq, map_ofNat, map_ofNat]
    have ha2 : a ^ 2 = 2 := hbij.1 hsq
    exact zmod3_sq_ne_two a ha2
  have hge2 : 2 ≤ Module.finrank (ZMod 3) (𝓞 F ⧸ v.asIdeal) := by omega
  rw [hcard]
  exact le_trans (by norm_num : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by norm_num) hge2)

lemma card_quotient_span_three :
    Nat.card (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)}) = 9 := by
  let b := NumberField.RingOfIntegers.basis F
  have hcard_idx : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, finrank_F]
  let φ : 𝓞 F →+ (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod 3) :=
    { toFun := fun x i => (b.repr x i : ZMod 3)
      map_zero' := by ext i; simp
      map_add' := fun x y => by ext i; simp }
  have hsurj : Function.Surjective φ := by
    intro f
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm (fun i => (ZMod.val (f i) : ℤ))), ?_⟩
    ext j
    simp [φ, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hker : ∀ x : 𝓞 F, x ∈ Ideal.span {(3 : 𝓞 F)} → φ x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    ext i
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
    have h3 : (3 : 𝓞 F) * y = (3 : ℤ) • y := by simp
    rw [h3, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
    have h30 : (3 : ZMod 3) = 0 := by decide
    rw [h30, zero_mul]
  have hker_iff : ∀ x : 𝓞 F, φ x = 0 → x ∈ Ideal.span {(3 : 𝓞 F)} := by
    intro x hx
    rw [Ideal.mem_span_singleton]
    have hdvd : ∀ i, (3 : ℤ) ∣ b.repr x i := by
      intro i
      have hi : ((b.repr x i : ZMod 3)) = 0 := congrFun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (b.repr x i) 3).mp hi
    choose c hc using hdvd
    refine ⟨∑ i, c i • b i, ?_⟩
    have h1 : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
    rw [h1]
    have h2 : (3 : 𝓞 F) * ∑ i, c i • b i = ∑ i, ((3 : ℤ) * c i) • b i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (3 : 𝓞 F) * (c i • b i) = (3 : ℤ) • (c i • b i) by simp, smul_smul]
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => by rw [hc i]
  let ψ : (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)}) →+ (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod 3) :=
    QuotientAddGroup.lift (Ideal.span {(3 : 𝓞 F)}).toAddSubgroup φ hker
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        induction y using QuotientAddGroup.induction_on with
        | H y =>
          have hsub : φ (x - y) = 0 := by
            rw [map_sub]
            exact sub_eq_zero.mpr hxy
          have hmem : x - y ∈ Ideal.span {(3 : 𝓞 F)} := hker_iff (x - y) hsub
          have hmem' : -x + y ∈ Ideal.span {(3 : 𝓞 F)} := by
            have := (Ideal.span {(3 : 𝓞 F)}).neg_mem hmem
            simpa [sub_eq_add_neg, add_comm] using this
          exact (QuotientAddGroup.eq).mpr hmem'
    · intro f
      obtain ⟨x, rfl⟩ := hsurj f
      exact ⟨QuotientAddGroup.mk x, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, hcard_idx]
  norm_num

lemma unique_v_above_three {v₁ v₂ : HeightOneSpectrum (𝓞 F)}
    (h1 : (3 : 𝓞 F) ∈ v₁.asIdeal) (h2 : (3 : 𝓞 F) ∈ v₂.asIdeal) : v₁ = v₂ := by
  by_contra hne
  have hne_ideal : v₁.asIdeal ≠ v₂.asIdeal := fun h => hne (HeightOneSpectrum.ext h)
  have hcop : IsCoprime v₁.asIdeal v₂.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr (v₁.isMaximal.coprime_of_ne v₂.isMaximal hne_ideal)
  let f : Fin 2 → Ideal (𝓞 F) := ![v₁.asIdeal, v₂.asIdeal]
  have hf_cop : Pairwise (fun i j => IsCoprime (f i) (f j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  let e := (Ideal.quotientInfRingEquivPiQuotient f hf_cop).trans
    (RingEquiv.piFinTwo fun i => 𝓞 F ⧸ f i)
  have hle : Ideal.span {(3 : 𝓞 F)} ≤ ⨅ i, f i := by
    rw [le_iInf_iff]
    intro i
    fin_cases i
    · exact (Ideal.span_singleton_le_iff_mem _).mpr h1
    · exact (Ideal.span_singleton_le_iff_mem _).mpr h2
  let surj : (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)}) →+* ((𝓞 F ⧸ v₁.asIdeal) × (𝓞 F ⧸ v₂.asIdeal)) :=
    e.toRingHom.comp (Ideal.quotientMap (⨅ i, f i) (RingHom.id (𝓞 F)) (by simpa using hle))
  have hsurj : Function.Surjective surj :=
    e.surjective.comp (Ideal.quotientMap_surjective Function.surjective_id)
  have : Finite (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by
      intro h
      have h3 : (3 : 𝓞 F) ∈ (⊥ : Ideal (𝓞 F)) := by rw [← h]; exact Ideal.subset_span rfl
      rw [Ideal.mem_bot] at h3
      exact absurd h3 (by norm_num))
  have : Finite (𝓞 F ⧸ v₁.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₁.ne_bot
  have : Finite (𝓞 F ⧸ v₂.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v₂.ne_bot
  have hcard_le : Nat.card ((𝓞 F ⧸ v₁.asIdeal) × (𝓞 F ⧸ v₂.asIdeal)) ≤
      Nat.card (𝓞 F ⧸ Ideal.span {(3 : 𝓞 F)}) :=
    Nat.card_le_card_of_surjective surj hsurj
  rw [Nat.card_prod, card_quotient_span_three] at hcard_le
  have h9₁ := nine_le_card_quotient v₁ h1
  have h9₂ := nine_le_card_quotient v₂ h2
  nlinarith

lemma infinitePlace_isReal (p : InfinitePlace F) : p.IsReal := by
  rw [InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    have hconj_r : starRingEnd ℂ (p.embedding rF) = p.embedding rF := by
      have hsq : (p.embedding rF) ^ 2 = 2 := by
        rw [← map_pow, rF_sq, map_ofNat]
      have hsub : (p.embedding rF - (Real.sqrt 2 : ℂ)) * (p.embedding rF + (Real.sqrt 2 : ℂ)) = 0 := by
        have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          norm_cast
          exact Real.sq_sqrt (by norm_num)
        linear_combination hsq - h2
      rcases mul_eq_zero.mp hsub with h | h
      · have heq : p.embedding rF = (Real.sqrt 2 : ℝ) := sub_eq_zero.mp h
        rw [heq, Complex.conj_ofReal]
      · have heq : p.embedding rF = -(Real.sqrt 2 : ℝ) := eq_neg_of_add_eq_zero_left h
        rw [heq, map_neg, Complex.conj_ofReal]
    have hcomp : ((starRingEnd ℂ).comp p.embedding).comp (AdjoinRoot.mk poly2) =
        p.embedding.comp (AdjoinRoot.mk poly2) := by
      refine Polynomial.ringHom_ext ?_ ?_
      · intro q
        simp only [RingHom.coe_comp, Function.comp_apply]
        change starRingEnd ℂ (p.embedding (algebraMap ℚ F q)) = p.embedding (algebraMap ℚ F q)
        rw [show algebraMap ℚ F q = (q : F) from rfl, map_ratCast, map_ratCast]
      · simp only [RingHom.coe_comp, Function.comp_apply, AdjoinRoot.mk_X]
        exact hconj_r
    exact RingHom.congr_fun hcomp g

lemma sq_mem_connectedComponentOfOne (x : (InfiniteAdeleRing F)ˣ) :
    x ^ 2 ∈ Subgroup.connectedComponentOfOne (InfiniteAdeleRing F)ˣ := by
  let e (p : InfinitePlace F) :=
    InfinitePlace.Completion.isometryEquivRealOfIsReal (infinitePlace_isReal p)
  let r (p : InfinitePlace F) : ℝ := e p ((x : InfiniteAdeleRing F) p)
  have hr_ne : ∀ p, r p ≠ 0 := by
    intro p hp
    have hx0 : ((x : InfiniteAdeleRing F) p) = 0 :=
      (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).injective
        (by rw [map_zero]; exact hp)
    have hmul : ((x : InfiniteAdeleRing F) p) * ((x⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F) p = 1 :=
      congrFun (show (x : InfiniteAdeleRing F) * (x⁻¹ : (InfiniteAdeleRing F)ˣ) = 1 from Units.mul_inv x) p
    rw [hx0, zero_mul] at hmul
    exact zero_ne_one hmul
  have hpos : ∀ (t : Set.Icc (0 : ℝ) 1) (p : InfinitePlace F), 0 < (1 - t.1) + t.1 * (r p) ^ 2 := by
    intro t p
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    have hr2 : 0 < (r p) ^ 2 := sq_pos_of_ne_zero (hr_ne p)
    by_cases h : t.1 = 0
    · simp [h]
    · have htp : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm h)
      nlinarith
  let f (t : Set.Icc (0 : ℝ) 1) : InfiniteAdeleRing F :=
    fun p => (e p).symm ((1 - t.1) + t.1 * (r p) ^ 2)
  let finv (t : Set.Icc (0 : ℝ) 1) : InfiniteAdeleRing F :=
    fun p => (e p).symm (((1 - t.1) + t.1 * (r p) ^ 2)⁻¹)
  let γ (t : Set.Icc (0 : ℝ) 1) : (InfiniteAdeleRing F)ˣ :=
    { val := f t
      inv := finv t
      val_inv := by
        funext p
        change (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm _ *
          (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm _ = 1
        rw [← map_mul, mul_inv_cancel₀ (ne_of_gt (hpos t p)), map_one]
      inv_val := by
        funext p
        change (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm _ *
          (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm _ = 1
        rw [← map_mul, inv_mul_cancel₀ (ne_of_gt (hpos t p)), map_one] }
  have hγ_cont : Continuous γ := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun p => (e p).symm.continuous.comp ?_
      fun_prop
    · refine MulOpposite.continuous_op.comp (continuous_pi fun p => (e p).symm.continuous.comp ?_)
      refine Continuous.inv₀ (by fun_prop) (fun t => ne_of_gt (hpos t p))
  have hγ0 : γ ⟨0, by norm_num, by norm_num⟩ = 1 := by
    apply Units.ext
    funext p
    change (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm _ = 1
    simp
  have hγ1 : γ ⟨1, by norm_num, by norm_num⟩ = x ^ 2 := by
    apply Units.ext
    funext p
    change (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)).symm
      ((1 - 1) + 1 * (InfinitePlace.Completion.ringEquivRealOfIsReal (infinitePlace_isReal p)
        ((x : InfiniteAdeleRing F) p)) ^ 2) = ((x : InfiniteAdeleRing F) p) ^ 2
    rw [sub_self, zero_add, one_mul, ← map_pow, RingEquiv.symm_apply_apply]
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
  have hmem1 : (1 : (InfiniteAdeleRing F)ˣ) ∈ Set.range γ := ⟨⟨0, by norm_num, by norm_num⟩, hγ0⟩
  have hmemx : x ^ 2 ∈ Set.range γ := ⟨⟨1, by norm_num, by norm_num⟩, hγ1⟩
  exact hconn.isPreconnected.subset_connectedComponent hmem1 hmemx

lemma valued_nat_le_one {R : Type*} [Ring R] [Valued R (WithZero (Multiplicative ℤ))] (n : ℕ) :
    Valued.v (n : R) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

lemma valued_pow_sub_one_eq_of_unit {R : Type*} [Field R] [Valued R (WithZero (Multiplicative ℤ))]
    {z : R} (hz : Valued.v z < 1) {q : ℕ} (hq : Valued.v (q : R) = 1) :
    Valued.v ((1 + z) ^ q - 1) = Valued.v z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  have hne : Valued.v z ≠ 0 := by
    intro h
    rw [Valuation.zero_iff] at h
    exact hz0 h
  have hexp : (1 + z) ^ q - 1 = (q : R) * z +
      ∑ j ∈ Finset.Ico 2 (q + 1), (q.choose j : R) * z ^ j := by
    rw [add_comm, add_pow]
    rcases q with _ | q'
    · simp at hq
    · rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_pow, add_sub_cancel_right]
      rcases q' with _ | q''
      · simp
      · rw [Finset.sum_range_succ']
        simp only [mul_one]
        rw [add_comm]
        congr 1
        · simp [Nat.choose_one_right, mul_comm]
        · rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr (by simp) fun j _ => ?_
          simp [add_comm 2 j, mul_comm]
  rw [hexp]
  have hterm : Valued.v ((q : R) * z) = Valued.v z := by
    rw [map_mul, hq, one_mul]
  have hsum_lt : Valued.v (∑ j ∈ Finset.Ico 2 (q + 1), (q.choose j : R) * z ^ j) < Valued.v z := by
    refine Valuation.map_sum_lt _ hne fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    calc Valued.v ((q.choose j : R) * z ^ j)
        = Valued.v (q.choose j : R) * (Valued.v z) ^ j := by rw [map_mul, map_pow]
      _ ≤ 1 * (Valued.v z) ^ j := mul_le_mul_of_nonneg_right (valued_nat_le_one _) zero_le
      _ = (Valued.v z) ^ j := one_mul _
      _ ≤ (Valued.v z) ^ 2 := pow_le_pow_right_of_le_one' hz.le hj.1
      _ = Valued.v z * Valued.v z := sq _
      _ < Valued.v z * 1 := by
          exact mul_lt_mul_of_pos_left hz (pos_iff_ne_zero.mpr hne)
      _ = Valued.v z := mul_one _
  rw [add_comm ((q : R) * z), Valuation.map_add_eq_of_lt_right _ (hterm.symm ▸ hsum_lt), hterm]

lemma valued_cube_sub_one_ne_zero {R : Type*} [Field R] [Valued R (WithZero (Multiplicative ℤ))]
    (h3_ne : Valued.v (3 : R) ≠ 0) (h3_lt : Valued.v (3 : R) < 1)
    {z : R} (hz : Valued.v z < Valued.v (3 : R)) (hz0 : z ≠ 0) :
    Valued.v ((1 + z) ^ 3 - 1) ≠ 0 := by
  have hz_ne : Valued.v z ≠ 0 := fun h => hz0 ((Valuation.zero_iff _).mp h)
  have hz_lt1 : Valued.v z < 1 := hz.trans h3_lt
  have hexp : (1 + z) ^ 3 - 1 = (3 : R) * z + ((3 : R) * z ^ 2 + z ^ 3) := by ring
  rw [hexp]
  have h1 : Valued.v ((3 : R) * z) = Valued.v (3 : R) * Valued.v z := map_mul _ _ _
  have h2 : Valued.v ((3 : R) * z ^ 2) < Valued.v ((3 : R) * z) := by
    rw [h1, map_mul, map_pow, sq, ← mul_assoc]
    simpa using mul_lt_mul_of_pos_left hz_lt1 (mul_pos (pos_iff_ne_zero.mpr h3_ne) (pos_iff_ne_zero.mpr hz_ne))
  have h3 : Valued.v (z ^ 3) < Valued.v ((3 : R) * z) := by
    rw [h1, map_pow, show (Valued.v z) ^ 3 = (Valued.v z * Valued.v z) * Valued.v z by
      simp [pow_succ, mul_assoc]]
    have hzz : Valued.v z * Valued.v z < Valued.v (3 : R) := by
      calc Valued.v z * Valued.v z
          < Valued.v z * 1 := mul_lt_mul_of_pos_left hz_lt1 (pos_iff_ne_zero.mpr hz_ne)
        _ = Valued.v z := mul_one _
        _ < Valued.v (3 : R) := hz
    exact mul_lt_mul_of_pos_right hzz (pos_iff_ne_zero.mpr hz_ne)
  have htail : Valued.v ((3 : R) * z ^ 2 + z ^ 3) < Valued.v ((3 : R) * z) :=
    (Valuation.map_add _ _ _).trans_lt (max_lt h2 h3)
  rw [add_comm ((3 : R) * z), Valuation.map_add_eq_of_lt_right _ htail, h1]
  exact mul_ne_zero h3_ne hz_ne

lemma valued_pow_step_le {R : Type*} [CommRing R] [Valued R (WithZero (Multiplicative ℤ))]
    {q : ℕ} {γ : WithZero (Multiplicative ℤ)} (hγ : γ < 1) (hq : Valued.v (q : R) ≤ γ)
    {z : R} (hz : Valued.v z ≤ γ) :
    ∀ m : ℕ, Valued.v ((1 + z) ^ (q ^ m) - 1) ≤ γ ^ (m + 1) := by
  intro m
  induction m with
  | zero => simpa using hz
  | succ m ih =>
    rw [pow_succ, pow_mul]
    set x := (1 + z) ^ (q ^ m) - 1
    have hx : Valued.v x ≤ γ ^ (m + 1) := ih
    have h1x : (1 + z) ^ (q ^ m) = 1 + x := by simp [x]
    rw [h1x]
    have hexp : (1 + x) ^ q - 1 = ∑ j ∈ Finset.Ico 1 (q + 1), (q.choose j : R) * x ^ j := by
      rw [add_comm, add_pow]
      rcases q with _ | q'
      · simp
      · rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_pow, add_sub_cancel_right]
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by simp) fun j _ => ?_
        simp [add_comm 1 j, mul_comm]
    rw [hexp]
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    by_cases hj1 : j = 1
    · subst hj1
      simp only [Nat.choose_one_right, pow_one, map_mul]
      calc Valued.v (q : R) * Valued.v x
          ≤ γ * γ ^ (m + 1) := mul_le_mul' hq hx
        _ = γ ^ (m + 1 + 1) := (pow_succ' γ (m + 1)).symm
    · have hj2 : 2 ≤ j := by omega
      calc Valued.v ((q.choose j : R) * x ^ j)
          = Valued.v (q.choose j : R) * (Valued.v x) ^ j := by rw [map_mul, map_pow]
        _ ≤ 1 * (Valued.v x) ^ j := mul_le_mul_of_nonneg_right (valued_nat_le_one _) zero_le
        _ = (Valued.v x) ^ j := one_mul _
        _ ≤ (γ ^ (m + 1)) ^ j := pow_le_pow_left' hx j
        _ = γ ^ ((m + 1) * j) := by rw [← pow_mul]
        _ ≤ γ ^ (m + 1 + 1) := by
            refine pow_le_pow_right_of_le_one' hγ.le ?_
            nlinarith

lemma tendsto_one_units_of_valued {R : Type*} [Field R] [Valued R (WithZero (Multiplicative ℤ))]
    (A : ValuationSubring R)
    {u : Aˣ} {q : ℕ} (hq : Valued.v (q : R) < 1)
    (hu : Valued.v (((u : A) : R) - 1) < 1) :
    Tendsto (fun m : ℕ => u ^ (q ^ m)) atTop (𝓝 (1 : Aˣ)) := by
  set γ : WithZero (Multiplicative ℤ) := max (Valued.v (q : R)) (Valued.v (((u : A) : R) - 1))
  have hγ : γ < 1 := max_lt hq hu
  have hval_tendsto : Tendsto (fun m : ℕ => (((u ^ (q ^ m) : Aˣ) : A) : R)) atTop (𝓝 (1 : R)) := by
    rw [Filter.tendsto_iff_forall_eventually_mem]
    intro s hs
    rw [Valued.mem_nhds] at hs
    obtain ⟨δ, hδ⟩ := hs
    obtain ⟨M, hM⟩ := exists_pow_lt₀ hγ
      (Units.map (MonoidWithZeroHom.ValueGroup₀.embedding (f := (.ofClass (Valued.v : Valuation R (WithZero (Multiplicative ℤ)))))) δ)
    rw [Filter.eventually_atTop]
    refine ⟨M, fun m hm => hδ ?_⟩
    change Valued.v.restrict ((((u ^ (q ^ m) : Aˣ) : A) : R) - 1) < δ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hpow_le : Valued.v ((((u ^ (q ^ m) : Aˣ) : A) : R) - 1) ≤ γ ^ (m + 1) := by
      have h1 : (((u ^ (q ^ m) : Aˣ) : A) : R) = (1 + ((((u : A) : R) - 1))) ^ (q ^ m) := by
        simp
      rw [h1]
      exact valued_pow_step_le hγ (le_max_left _ _) (le_max_right _ _) m
    calc Valued.v ((((u ^ (q ^ m) : Aˣ) : A) : R) - 1)
        ≤ γ ^ (m + 1) := hpow_le
      _ ≤ γ ^ M := pow_le_pow_right_of_le_one' hγ.le (by omega)
      _ < _ := hM
  have hinv_tendsto : Tendsto (fun m : ℕ => ((((u ^ (q ^ m))⁻¹ : Aˣ) : A) : R)) atTop (𝓝 (1 : R)) := by
    have h1 : Tendsto (fun m : ℕ => ((((u ^ (q ^ m) : Aˣ) : A) : R))⁻¹) atTop (𝓝 (1 : R)⁻¹) :=
      (continuousAt_inv₀ (one_ne_zero : (1 : R) ≠ 0)).tendsto.comp hval_tendsto
    rw [inv_one] at h1
    refine h1.congr fun m => ?_
    have hmul : (((u ^ (q ^ m) : Aˣ) : A) : R) * ((((u ^ (q ^ m))⁻¹ : Aˣ) : A) : R) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  change Tendsto (fun m => ((u ^ (q ^ m) : Aˣ).1, MulOpposite.op ((u ^ (q ^ m))⁻¹ : Aˣ).1))
    atTop (𝓝 ((1 : A), MulOpposite.op (1 : A)))
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact IsInducing.subtypeVal.tendsto_nhds_iff.mpr hval_tendsto
  · exact (MulOpposite.continuous_op.tendsto (1 : A)).comp
      (IsInducing.subtypeVal.tendsto_nhds_iff.mpr hinv_tendsto)

lemma coe_nat_adicCompletion (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    (n : w.adicCompletion F) = (algebraMap (𝓞 F) F (n : 𝓞 F) : w.adicCompletion F) := by
  change (n : w.adicCompletion F) =
    algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F (n : 𝓞 F))
  rw [map_natCast, map_natCast]

lemma mem_nhds_one_lt_val {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued R Γ₀] {x : R} (hx : Valued.v x ≠ 0) :
    { z : R | Valued.v (z - 1) < Valued.v x } ∈ 𝓝 (1 : R) := by
  rw [Valued.mem_nhds]
  have h' : Valued.v.restrict x ≠ 0 := by simp [hx]
  refine ⟨Units.mk0 _ h', fun z hz => ?_⟩
  rw [Units.val_mk0] at hz
  exact Valued.v.restrict_lt_iff.mp hz

lemma exists_kill_params_at_w {v w : HeightOneSpectrum (𝓞 F)}
    (hv : (3 : 𝓞 F) ∈ v.asIdeal) (hwv : w ≠ v) :
    ∃ (k q : ℕ), k ≠ 0 ∧ ¬ (3 ∣ q) ∧
      Tendsto (fun m : ℕ =>
        (Units.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)).toMonoidHom uO) ^ (k * q ^ m))
        atTop (𝓝 (1 : (w.adicCompletionIntegers F)ˣ)) := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Finite (𝓞 F ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let : Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite _
  let q : ℕ := ringChar (𝓞 F ⧸ w.asIdeal)
  have hq_prime : Nat.Prime q := by
    have hne : q ≠ 0 := by
      intro h0
      have : CharP (𝓞 F ⧸ w.asIdeal) 0 := h0 ▸ ringChar.charP _
      have : CharZero (𝓞 F ⧸ w.asIdeal) := CharP.charP_to_charZero (𝓞 F ⧸ w.asIdeal)
      exact not_finite (𝓞 F ⧸ w.asIdeal)
    exact (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.asIdeal) q).resolve_right hne
  have h3_not_mem : (3 : 𝓞 F) ∉ w.asIdeal := fun h => hwv (unique_v_above_three h hv)
  have hq_not_dvd : ¬ (3 ∣ q) := by
    intro hdvd
    have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide) hq_prime).mp hdvd).symm
    have h3zero : ((3 : ℕ) : 𝓞 F ⧸ w.asIdeal) = 0 := by
      rw [← hq3]
      exact ringChar.Nat.cast_ringChar
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal) 3, Ideal.Quotient.eq_zero_iff_mem] at h3zero
    exact h3_not_mem (by simpa using h3zero)
  have hq_mem : (q : 𝓞 F) ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar
  let : Fintype (𝓞 F ⧸ w.asIdeal)ˣ := Fintype.ofFinite _
  let k : ℕ := Fintype.card (𝓞 F ⧸ w.asIdeal)ˣ
  have hk_ne : k ≠ 0 := Fintype.card_ne_zero
  have huk_mem : (uO : 𝓞 F) ^ k - 1 ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, sub_eq_zero]
    let uq : (𝓞 F ⧸ w.asIdeal)ˣ := Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom uO
    have hpow : uq ^ k = 1 := pow_card_eq_one
    exact congrArg Units.val hpow
  refine ⟨k, q, hk_ne, hq_not_dvd, ?_⟩
  have hq_val : Valued.v (q : w.adicCompletion F) < 1 := by
    rw [coe_nat_adicCompletion w q, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w (q : 𝓞 F)).mpr hq_mem
  have huk_val : Valued.v (((((Units.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)).toMonoidHom uO) ^ k :
      (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1) < 1 := by
    have hcast : ((((Units.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)).toMonoidHom uO) ^ k :
        (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1 =
        (algebraMap (𝓞 F) F ((uO : 𝓞 F) ^ k - 1) : w.adicCompletion F) := by
      have h1 : ((((Units.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)).toMonoidHom uO) ^ k :
          (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) : w.adicCompletion F) =
          (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F (uO : 𝓞 F))) ^ k := by
        simp [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
        rfl
      rw [h1]
      change (algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F (uO : 𝓞 F))) ^ k - 1 =
        algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F ((uO : 𝓞 F) ^ k - 1))
      rw [map_sub, map_pow, map_one, map_sub, map_pow, map_one]
    rw [hcast, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem w _).mpr huk_mem
  have ht := tendsto_one_units_of_valued (w.adicCompletionIntegers F) hq_val huk_val
  simpa [pow_mul] using ht

lemma eq_one_of_mem_V_and_tendsto {v : HeightOneSpectrum (𝓞 F)} (hv : (3 : 𝓞 F) ∈ v.asIdeal)
    {y : (v.adicCompletion F)ˣ}
    (hy : Valued.v ((y : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F))
    {k q : ℕ} (hk : k ≠ 0) (hq : ¬ (3 ∣ q))
    (ht : Tendsto (fun m : ℕ => y ^ (k * q ^ m)) atTop (𝓝 (1 : (v.adicCompletion F)ˣ))) :
    y = 1 := by
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  have h3_ne : Valued.v (3 : v.adicCompletion F) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    norm_num
  have h3_lt : Valued.v (3 : v.adicCompletion F) < 1 := by
    have hcast : (3 : v.adicCompletion F) = (algebraMap (𝓞 F) F (3 : 𝓞 F) : v.adicCompletion F) := by
      simpa using coe_nat_adicCompletion v 3
    rw [hcast, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact (HeightOneSpectrum.intValuation_lt_one_iff_mem v (3 : 𝓞 F)).mpr hv
  have hV_mul : ∀ a b : (v.adicCompletion F)ˣ,
      Valued.v ((a : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F) →
      Valued.v ((b : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F) →
      Valued.v (((a * b : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) <
        Valued.v (3 : v.adicCompletion F) := by
    intro a b ha hb
    have hexp : (((a * b : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) =
        ((a : v.adicCompletion F) - 1) * ((b : v.adicCompletion F) - 1) +
        (((a : v.adicCompletion F) - 1) + ((b : v.adicCompletion F) - 1)) := by
      simp only [Units.val_mul]
      ring
    rw [hexp]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ((Valuation.map_add _ _ _).trans_lt (max_lt ha hb)))
    rw [map_mul]
    calc Valued.v ((a : v.adicCompletion F) - 1) * Valued.v ((b : v.adicCompletion F) - 1)
        ≤ Valued.v ((a : v.adicCompletion F) - 1) * 1 :=
          mul_le_mul_of_nonneg_left (hb.trans h3_lt).le zero_le
      _ = Valued.v ((a : v.adicCompletion F) - 1) := mul_one _
      _ < Valued.v (3 : v.adicCompletion F) := ha
  have hV_pow : ∀ (a : (v.adicCompletion F)ˣ) (n : ℕ),
      Valued.v ((a : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F) →
      Valued.v (((a ^ n : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) <
        Valued.v (3 : v.adicCompletion F) := by
    intro a n ha
    induction n with
    | zero =>
      simp only [pow_zero, Units.val_one, sub_self, map_zero]
      exact pos_iff_ne_zero.mpr h3_ne
    | succ n ih =>
      rw [pow_succ]
      exact hV_mul _ _ ih ha
  have hval_cop : ∀ n : ℕ, ¬ (3 ∣ n) → Valued.v (n : v.adicCompletion F) = 1 := by
    intro n hn
    have hnotmem : (n : 𝓞 F) ∉ v.asIdeal := by
      intro hmem
      have hcop : IsCoprime (3 : ℤ) (n : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hn
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
        have h1' : (a : 𝓞 F) * (3 : 𝓞 F) + (b : 𝓞 F) * (n : 𝓞 F) = 1 := by exact_mod_cast hab
        rw [← h1']
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hv) (v.asIdeal.mul_mem_left _ hmem)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    rw [coe_nat_adicCompletion v n, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap]
    exact le_antisymm (HeightOneSpectrum.intValuation_le_one v _)
      (not_lt.mp fun hlt => hnotmem ((HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp hlt))
  have htorsion : ∀ (n : ℕ), n ≠ 0 → ∀ (a : (v.adicCompletion F)ˣ),
      Valued.v ((a : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F) →
      a ≠ 1 → a ^ n ≠ 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn a ha ha1
      by_cases h3n : 3 ∣ n
      · obtain ⟨m, rfl⟩ := h3n
        have hm0 : m ≠ 0 := fun h => hn (by simp [h])
        have hmlt : m < 3 * m := by omega
        have ha3_ne : a ^ 3 ≠ 1 := by
          intro h1
          have hz0 : (a : v.adicCompletion F) - 1 ≠ 0 :=
            sub_ne_zero.mpr (fun h => ha1 (Units.ext h))
          have hnz := valued_cube_sub_one_ne_zero h3_ne h3_lt ha hz0
          have h1' : (1 + ((a : v.adicCompletion F) - 1)) ^ 3 - 1 = 0 := by
            simp only [add_sub_cancel]
            have := congrArg Units.val h1
            simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
            rw [this, sub_self]
          rw [h1', map_zero] at hnz
          exact hnz rfl
        rw [pow_mul]
        exact ih m hmlt hm0 (a ^ 3) (hV_pow a 3 ha) ha3_ne
      · intro h1
        have hz0 : (a : v.adicCompletion F) - 1 ≠ 0 :=
          sub_ne_zero.mpr (fun h => ha1 (Units.ext h))
        have heq := valued_pow_sub_one_eq_of_unit (ha.trans h3_lt) (hval_cop n h3n)
        have h1' : (1 + ((a : v.adicCompletion F) - 1)) ^ n - 1 = 0 := by
          simp only [add_sub_cancel]
          have := congrArg Units.val h1
          simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
          rw [this, sub_self]
        rw [h1', map_zero] at heq
        exact hz0 ((Valuation.zero_iff _).mp heq.symm)
  by_contra hy1
  set y' := y ^ k
  have hy'_V : Valued.v ((y' : v.adicCompletion F) - 1) < Valued.v (3 : v.adicCompletion F) :=
    hV_pow y k hy
  have hy'_ne : y' ≠ 1 := htorsion k hk y hy hy1
  have hz'_ne : (y' : v.adicCompletion F) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hy'_ne (Units.ext h))
  have hvz'_ne : Valued.v ((y' : v.adicCompletion F) - 1) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hz'_ne
  have hval_const : ∀ m : ℕ,
      Valued.v (((y' ^ (q ^ m) : (v.adicCompletion F)ˣ) : v.adicCompletion F) - 1) =
        Valued.v ((y' : v.adicCompletion F) - 1) := by
    intro m
    have h3qm : ¬ (3 ∣ q ^ m) := by
      intro hdvd
      exact hq ((Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3)) hdvd)
    have heq := valued_pow_sub_one_eq_of_unit (hy'_V.trans h3_lt) (hval_cop (q ^ m) h3qm)
    simpa [add_sub_cancel] using heq
  have ht_val : Tendsto (fun m : ℕ => ((y' ^ (q ^ m) : (v.adicCompletion F)ˣ) : v.adicCompletion F))
      atTop (𝓝 (1 : v.adicCompletion F)) := by
    have hcont : Continuous (fun u : (v.adicCompletion F)ˣ => (u : v.adicCompletion F)) :=
      Units.continuous_val
    have ht' := (hcont.tendsto (1 : (v.adicCompletion F)ˣ)).comp ht
    simpa [Function.comp_def, y', pow_mul] using ht'
  have hnhds : { z : v.adicCompletion F |
      Valued.v (z - 1) < Valued.v ((y' : v.adicCompletion F) - 1) } ∈ 𝓝 (1 : v.adicCompletion F) :=
    mem_nhds_one_lt_val hvz'_ne
  have hev := ht_val.eventually hnhds
  obtain ⟨m, hm⟩ := hev.exists
  rw [hval_const m] at hm
  exact lt_irrefl _ hm

noncomputable def piIntegersToFiniteAdele :
    (Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) →+* FiniteAdeleRing (𝓞 F) F where
  toFun := RestrictedProduct.structureMap (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
    (fun w => w.adicCompletionIntegers F) cofinite
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma continuous_piIntegersToFiniteAdele : Continuous piIntegersToFiniteAdele :=
  RestrictedProduct.isEmbedding_structureMap.continuous

noncomputable def piUnitsToIdele :
    (Π w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ) →* (AdeleRing (𝓞 F) F)ˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp
    ((MonoidHom.inr (InfiniteAdeleRing F)ˣ (FiniteAdeleRing (𝓞 F) F)ˣ).comp
      ((Units.map piIntegersToFiniteAdele.toMonoidHom).comp
        MulEquiv.piUnits.symm.toMonoidHom))

lemma continuous_piUnitsToIdele : Continuous piUnitsToIdele := by
  have h1 : Continuous (MulEquiv.piUnits.symm :
      (Π w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ) →
        (Π w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F)ˣ) := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun w => Units.continuous_val.comp (continuous_apply w)
    · exact MulOpposite.continuous_op.comp (continuous_pi fun w =>
        Units.continuous_val.comp (continuous_inv.comp (continuous_apply w)))
  have h2 : Continuous (Units.map piIntegersToFiniteAdele.toMonoidHom) := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_piIntegersToFiniteAdele.comp Units.continuous_val
    · exact MulOpposite.continuous_op.comp (continuous_piIntegersToFiniteAdele.comp
        (Units.continuous_val.comp continuous_inv))
  have h3 : Continuous (MonoidHom.inr (InfiniteAdeleRing F)ˣ (FiniteAdeleRing (𝓞 F) F)ˣ) :=
    continuous_const.prodMk continuous_id
  have h4 : Continuous (MulEquiv.prodUnits.symm :
      (InfiniteAdeleRing F)ˣ × (FiniteAdeleRing (𝓞 F) F)ˣ → (AdeleRing (𝓞 F) F)ˣ) := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact (Units.continuous_val.comp continuous_fst).prodMk
        (Units.continuous_val.comp continuous_snd)
    · exact MulOpposite.continuous_op.comp
        ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).prodMk
          (Units.continuous_val.comp (continuous_inv.comp continuous_snd)))
  exact h4.comp (h3.comp (h2.comp h1))

lemma piUnitsToIdele_mulSingle [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (v : HeightOneSpectrum (𝓞 F)) (a : (v.adicCompletionIntegers F)ˣ) :
    piUnitsToIdele (Pi.mulSingle v a) = localUnitToIdele F v a := by
  apply Units.ext
  apply Prod.ext
  · rfl
  · apply FiniteAdeleRing.ext
    intro w
    change ((((Pi.mulSingle (M := fun w => (w.adicCompletionIntegers F)ˣ) v a w :
        (w.adicCompletionIntegers F)ˣ) : w.adicCompletionIntegers F) :
      w.adicCompletion F)) =
      (letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
      RestrictedProduct.mulSingle (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletionIntegers F) v
        ((a : v.adicCompletionIntegers F) : v.adicCompletion F)) w
    by_cases hwv : w = v
    · subst hwv
      simp
    · simp only [Pi.mulSingle_eq_of_ne hwv, OneMemClass.coe_one, Units.val_one]
      let := Classical.decEq (HeightOneSpectrum (𝓞 F))
      exact (Pi.mulSingle_eq_of_ne hwv
        ((a : v.adicCompletionIntegers F) : v.adicCompletion F)).symm

end OMA.P_mo_233885

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233885.main) := by
  classical
  intro hmain
  obtain ⟨v, hv⟩ := OMA.P_mo_233885.exists_v_above_three
  let χ : (v.adicCompletionIntegers OMA.P_mo_233885.F)ˣ →* (v.adicCompletion OMA.P_mo_233885.F)ˣ :=
    Units.map (v.adicCompletionIntegers OMA.P_mo_233885.F).subtype.toMonoidHom
  have hχ_cont : Continuous χ := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact continuous_subtype_val.comp Units.continuous_val
    · exact MulOpposite.continuous_op.comp (continuous_subtype_val.comp
        (Units.continuous_val.comp continuous_inv))
  obtain ⟨ε, hε_cont, hε_ext⟩ :=
    hmain OMA.P_mo_233885.F v (v.adicCompletion OMA.P_mo_233885.F) χ hχ_cont
  let epsTilde : (AdeleRing (𝓞 OMA.P_mo_233885.F) OMA.P_mo_233885.F)ˣ →*
      (v.adicCompletion OMA.P_mo_233885.F)ˣ :=
    ε.comp (QuotientGroup.mk' (closedGlobalSubgroup OMA.P_mo_233885.F))
  have hepsTilde_cont : Continuous epsTilde := hε_cont.comp continuous_quot_mk
  let ψ : (Π w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
      (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ) →*
      (v.adicCompletion OMA.P_mo_233885.F)ˣ :=
    epsTilde.comp OMA.P_mo_233885.piUnitsToIdele
  have hψ_cont : Continuous ψ := hepsTilde_cont.comp OMA.P_mo_233885.continuous_piUnitsToIdele
  let uPi : Π w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
      (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ :=
    fun w => Units.map (algebraMap (𝓞 OMA.P_mo_233885.F)
      (w.adicCompletionIntegers OMA.P_mo_233885.F)).toMonoidHom OMA.P_mo_233885.uO
  have hψ_uPi : ψ uPi = 1 := by
    have hmem : OMA.P_mo_233885.piUnitsToIdele uPi ∈ closedGlobalSubgroup OMA.P_mo_233885.F := by
      let uF : OMA.P_mo_233885.Fˣ :=
        Units.map (algebraMap (𝓞 OMA.P_mo_233885.F) OMA.P_mo_233885.F).toMonoidHom OMA.P_mo_233885.uO
      let etaInf : (InfiniteAdeleRing OMA.P_mo_233885.F)ˣ :=
        Units.map (algebraMap OMA.P_mo_233885.F (InfiniteAdeleRing OMA.P_mo_233885.F)).toMonoidHom
          (Units.map (algebraMap (𝓞 OMA.P_mo_233885.F) OMA.P_mo_233885.F).toMonoidHom OMA.P_mo_233885.etaO)
      let uInf : (InfiniteAdeleRing OMA.P_mo_233885.F)ˣ :=
        Units.map (algebraMap OMA.P_mo_233885.F (InfiniteAdeleRing OMA.P_mo_233885.F)).toMonoidHom uF
      have huInf_sq : uInf = etaInf ^ 2 := by
        apply Units.ext
        funext p
        simp [uInf, etaInf, uF, OMA.P_mo_233885.uO]
      have hprod : OMA.P_mo_233885.piUnitsToIdele uPi =
          Units.map (algebraMap OMA.P_mo_233885.F (AdeleRing (𝓞 OMA.P_mo_233885.F) OMA.P_mo_233885.F)).toMonoidHom uF *
            (infToIdele OMA.P_mo_233885.F uInf)⁻¹ := by
        apply Units.ext
        apply Prod.ext
        · change (1 : InfiniteAdeleRing OMA.P_mo_233885.F) =
            (uInf : InfiniteAdeleRing OMA.P_mo_233885.F) *
              ((uInf⁻¹ : (InfiniteAdeleRing OMA.P_mo_233885.F)ˣ) : InfiniteAdeleRing OMA.P_mo_233885.F)
          exact (Units.mul_inv uInf).symm
        · apply FiniteAdeleRing.ext
          intro w
          change (((uPi w : w.adicCompletionIntegers OMA.P_mo_233885.F) :
              w.adicCompletion OMA.P_mo_233885.F)) =
            (algebraMap OMA.P_mo_233885.F (FiniteAdeleRing (𝓞 OMA.P_mo_233885.F) OMA.P_mo_233885.F) uF w) * 1
          rw [mul_one, FiniteAdeleRing.algebraMap_apply]
          exact HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply (𝓞 OMA.P_mo_233885.F)
            OMA.P_mo_233885.F w OMA.P_mo_233885.uO
      rw [hprod]
      refine Subgroup.le_topologicalClosure _ (Subgroup.mul_mem _ ?_ ?_)
      · exact Subgroup.mem_sup_left ⟨uF, rfl⟩
      · refine Subgroup.inv_mem _ (Subgroup.mem_sup_right ?_)
        refine ⟨uInf, ?_, rfl⟩
        rw [huInf_sq]
        exact OMA.P_mo_233885.sq_mem_connectedComponentOfOne etaInf
    change ε (QuotientGroup.mk (OMA.P_mo_233885.piUnitsToIdele uPi)) = 1
    rw [(QuotientGroup.eq_one_iff _).mpr hmem, map_one]
  let V : Set (v.adicCompletion OMA.P_mo_233885.F)ˣ :=
    { y | Valued.v ((y : v.adicCompletion OMA.P_mo_233885.F) - 1) <
      Valued.v (3 : v.adicCompletion OMA.P_mo_233885.F) }
  have hV_nhds : V ∈ 𝓝 (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ) := by
    have : CharZero (v.adicCompletion OMA.P_mo_233885.F) :=
      charZero_of_injective_algebraMap (algebraMap OMA.P_mo_233885.F (v.adicCompletion OMA.P_mo_233885.F)).injective
    have h3ne : Valued.v (3 : v.adicCompletion OMA.P_mo_233885.F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; norm_num
    have hV0 : { z : v.adicCompletion OMA.P_mo_233885.F |
        Valued.v (z - 1) < Valued.v (3 : v.adicCompletion OMA.P_mo_233885.F) } ∈
        𝓝 (1 : v.adicCompletion OMA.P_mo_233885.F) :=
      OMA.P_mo_233885.mem_nhds_one_lt_val h3ne
    exact (Units.continuous_val.tendsto (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ)) hV0
  have hpre : ψ ⁻¹' V ∈ 𝓝 (1 : Π w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
      (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ) := by
    have ht := hψ_cont.tendsto 1
    rw [map_one] at ht
    exact ht hV_nhds
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨S, U, hU_nhds, hSU⟩ := hpre
  have houtside : ∀ w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
      w ∉ S → w ≠ v → ψ (Pi.mulSingle w (uPi w)) = 1 := by
    intro w hwS hwv
    obtain ⟨k, q, hk, hq, ht⟩ := OMA.P_mo_233885.exists_kill_params_at_w hv hwv
    have hmemV : ψ (Pi.mulSingle w (uPi w)) ∈ V := by
      apply hSU
      intro w' hw'
      have hne : w' ≠ w := fun h => hwS (h ▸ hw')
      rw [Pi.mulSingle_eq_of_ne hne]
      exact mem_of_mem_nhds (hU_nhds w')
    have hcont_single : Continuous (fun a : (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ =>
        Pi.mulSingle (M := fun w' => (w'.adicCompletionIntegers OMA.P_mo_233885.F)ˣ) w a) := by
      refine continuous_pi fun w' => ?_
      by_cases h : w' = w
      · subst h
        simp only [Pi.mulSingle_eq_same]
        exact continuous_id
      · simpa [Pi.mulSingle_eq_of_ne h] using continuous_const
    have htψ : Tendsto (fun m : ℕ => (ψ (Pi.mulSingle w (uPi w))) ^ (k * q ^ m))
        atTop (𝓝 (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ)) := by
      have h1 := ((hψ_cont.comp hcont_single).tendsto 1).comp ht
      simpa [uPi, Function.comp_def, map_pow, Pi.mulSingle_pow] using h1
    exact OMA.P_mo_233885.eq_one_of_mem_V_and_tendsto hv hmemV hk hq htψ
  have hinside : ∀ w ∈ S.erase v, ∃ n : ℕ, n ≠ 0 ∧ ψ (Pi.mulSingle w (uPi w ^ n)) = 1 := by
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    obtain ⟨k, q, hk, hq, ht⟩ := OMA.P_mo_233885.exists_kill_params_at_w hv hwv
    obtain ⟨m₀, hm₀⟩ := (ht.eventually (hU_nhds w)).exists
    refine ⟨k * q ^ m₀, mul_ne_zero hk (pow_ne_zero m₀ (fun h => hq (by simp [h]))), ?_⟩
    have hmemV : ψ (Pi.mulSingle w (uPi w ^ (k * q ^ m₀))) ∈ V := by
      apply hSU
      intro w' hw'
      by_cases h : w' = w
      · subst h
        rw [Pi.mulSingle_eq_same]
        exact hm₀
      · rw [Pi.mulSingle_eq_of_ne h]
        exact mem_of_mem_nhds (hU_nhds w')
    have hcont_single : Continuous (fun a : (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ =>
        Pi.mulSingle (M := fun w' => (w'.adicCompletionIntegers OMA.P_mo_233885.F)ˣ) w a) := by
      refine continuous_pi fun w' => ?_
      by_cases h : w' = w
      · subst h
        simp only [Pi.mulSingle_eq_same]
        exact continuous_id
      · simpa [Pi.mulSingle_eq_of_ne h] using continuous_const
    have ht_shift : Tendsto (fun m : ℕ => (uPi w ^ (k * q ^ m₀)) ^ (1 * q ^ m))
        atTop (𝓝 (1 : (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ)) := by
      have h1 := ht.comp (tendsto_add_atTop_nat m₀)
      refine h1.congr fun m => ?_
      simp [uPi, one_mul, ← pow_mul, mul_assoc, ← pow_add, add_comm]
    have htψ : Tendsto (fun m : ℕ => (ψ (Pi.mulSingle w (uPi w ^ (k * q ^ m₀)))) ^ (1 * q ^ m))
        atTop (𝓝 (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ)) := by
      have h1 := ((hψ_cont.comp hcont_single).tendsto 1).comp ht_shift
      simpa [Function.comp_def, map_pow, Pi.mulSingle_pow] using h1
    exact OMA.P_mo_233885.eq_one_of_mem_V_and_tendsto hv hmemV one_ne_zero hq htψ
  choose n_fn hn_ne hn_kill using hinside
  let N : ℕ := ∏ w ∈ (S.erase v).attach, n_fn w.1 w.2
  have hN_ne : N ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w _
    exact hn_ne w.1 w.2
  let xRest : Π w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
      (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ :=
    fun w => if w ∈ insert v S then 1 else uPi w ^ N
  have hdecomp : uPi ^ N =
      Pi.mulSingle v (uPi v ^ N) *
        (∏ w ∈ S.erase v, Pi.mulSingle w (uPi w ^ N)) * xRest := by
    ext w
    rw [Pi.pow_apply, Pi.mul_apply, Pi.mul_apply, Finset.prod_apply]
    by_cases hwv : w = v
    · subst hwv
      have hprod1 : ∏ x ∈ S.erase w, Pi.mulSingle x (uPi x ^ N) w = 1 :=
        Finset.prod_eq_one fun x hx => Pi.mulSingle_eq_of_ne (Ne.symm (Finset.mem_erase.mp hx).1) _
      simp [xRest, Pi.mulSingle_eq_same, hprod1]
    · by_cases hwS : w ∈ S
      · have hw_erase : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hwv, hwS⟩
        have hprod : ∏ x ∈ S.erase v, Pi.mulSingle x (uPi x ^ N) w = uPi w ^ N := by
          rw [Finset.prod_eq_single w]
          · exact Pi.mulSingle_eq_same w _
          · intro x _ hxw
            exact Pi.mulSingle_eq_of_ne (Ne.symm hxw) _
          · intro h; exact absurd hw_erase h
        simp [xRest, hwS, Pi.mulSingle_eq_of_ne hwv, hprod]
      · have hprod1 : ∏ x ∈ S.erase v, Pi.mulSingle x (uPi x ^ N) w = 1 :=
          Finset.prod_eq_one fun x hx =>
            Pi.mulSingle_eq_of_ne (show w ≠ x from fun h => hwS (h ▸ (Finset.mem_erase.mp hx).2)) _
        simp [xRest, hwv, hwS, hprod1]
  have hψ_S : ψ (∏ w ∈ S.erase v, Pi.mulSingle w (uPi w ^ N)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun w hw => ?_
    have hdvd : n_fn w hw ∣ N :=
      Finset.dvd_prod_of_mem (fun x : { x // x ∈ S.erase v } => n_fn x.1 x.2)
        (Finset.mem_attach _ ⟨w, hw⟩)
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, Pi.mulSingle_pow, map_pow, hn_kill w hw, one_pow]
  have hψ_rest : ψ xRest = 1 := by
    let approx : Finset (HeightOneSpectrum (𝓞 OMA.P_mo_233885.F)) →
        Π w : HeightOneSpectrum (𝓞 OMA.P_mo_233885.F),
          (w.adicCompletionIntegers OMA.P_mo_233885.F)ˣ :=
      fun T => ∏ w ∈ T, Pi.mulSingle w (xRest w)
    have ht_approx : Tendsto approx atTop (𝓝 xRest) := by
      rw [tendsto_pi_nhds]
      intro w
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨{w}, fun T hT => ?_⟩
      have hwT : w ∈ T := hT (Finset.mem_singleton_self w)
      simp only [approx, Finset.prod_apply]
      rw [Finset.prod_eq_single w]
      · simp [Pi.mulSingle_eq_same]
      · intro x _ hxw
        exact Pi.mulSingle_eq_of_ne (Ne.symm hxw) _
      · intro h; exact absurd hwT h
    have hψ_approx : ∀ T, ψ (approx T) = 1 := by
      intro T
      simp only [approx, map_prod]
      refine Finset.prod_eq_one fun w _ => ?_
      by_cases hmem : w ∈ insert v S
      · simp only [xRest, hmem, ↓reduceIte, Pi.mulSingle_one, map_one]
      · have hwv : w ≠ v := fun h => hmem (h ▸ Finset.mem_insert_self v S)
        have hwS : w ∉ S := fun h => hmem (Finset.mem_insert_of_mem h)
        simp only [xRest, hmem, ↓reduceIte]
        rw [Pi.mulSingle_pow, map_pow, houtside w hwS hwv, one_pow]
    have ht1 : Tendsto (fun T => ψ (approx T)) atTop (𝓝 (ψ xRest)) :=
      (hψ_cont.tendsto xRest).comp ht_approx
    have ht2 : Tendsto (fun T => ψ (approx T)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr (fun T => (hψ_approx T).symm)
    exact tendsto_nhds_unique ht1 ht2
  have hψ_v : ψ (Pi.mulSingle v (uPi v ^ N)) = χ (uPi v ^ N) := by
    change ε (QuotientGroup.mk (OMA.P_mo_233885.piUnitsToIdele (Pi.mulSingle v (uPi v ^ N)))) =
      χ (uPi v ^ N)
    rw [OMA.P_mo_233885.piUnitsToIdele_mulSingle]
    exact hε_ext (uPi v ^ N)
  have h1 : (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ) = χ (uPi v ^ N) := by
    calc (1 : (v.adicCompletion OMA.P_mo_233885.F)ˣ)
        = (ψ uPi) ^ N := by rw [hψ_uPi, one_pow]
      _ = ψ (uPi ^ N) := (map_pow ψ uPi N).symm
      _ = ψ (Pi.mulSingle v (uPi v ^ N)) *
            ψ (∏ w ∈ S.erase v, Pi.mulSingle w (uPi w ^ N)) * ψ xRest := by
          rw [hdecomp, map_mul, map_mul]
      _ = χ (uPi v ^ N) := by rw [hψ_v, hψ_S, hψ_rest, mul_one, mul_one]
  have hval_eq : (((OMA.P_mo_233885.uO : 𝓞 OMA.P_mo_233885.F) : OMA.P_mo_233885.F) ^ N :
      v.adicCompletion OMA.P_mo_233885.F) = 1 := by
    have hval := congrArg Units.val h1.symm
    simpa [χ, uPi, HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply] using hval
  have hF_eq : ((OMA.P_mo_233885.uO : 𝓞 OMA.P_mo_233885.F) : OMA.P_mo_233885.F) ^ N = 1 := by
    have hinj : Function.Injective
        (algebraMap OMA.P_mo_233885.F (v.adicCompletion OMA.P_mo_233885.F)) :=
      RingHom.injective _
    exact hinj (by rw [map_pow, map_one]; exact hval_eq)
  exact OMA.P_mo_233885.uO_pow_ne_one hN_ne hF_eq
