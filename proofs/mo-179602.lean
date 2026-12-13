import OMAStatements.S_mo_179602

namespace OMA.P179602

open Polynomial NumberField OMA.S_mo_179602

/-- Infinite descent: `x^2 - 229 * y^2 = ±12` has no integer solutions. -/
private lemma no_norm_pm12 : ∀ (n : ℕ) (x y : ℤ), y.natAbs = n →
    x ^ 2 - 229 * y ^ 2 = 12 ∨ x ^ 2 - 229 * y ^ 2 = -12 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hy hxy
    by_cases hy0 : y = 0
    · subst hy0
      rcases hxy with h | h
      · have h1 : x ≤ 3 ∨ 4 ≤ x := by omega
        have h2 : -3 ≤ x ∨ x ≤ -4 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
      · nlinarith [sq_nonneg x]
    · set a : ℤ := |x|; set b : ℤ := |y|
      have hb_pos : 0 < b := abs_pos.mpr hy0
      have ha_nonneg : 0 ≤ a := abs_nonneg x
      have hab : a ^ 2 - 229 * b ^ 2 = 12 ∨ a ^ 2 - 229 * b ^ 2 = -12 := by
        simpa [a, b, sq_abs] using hxy
      have hpar : (a - b) % 2 = 0 := by
        have hmod : (a ^ 2 - 229 * b ^ 2) % 2 = 0 := by rcases hab with h | h <;> omega
        have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          simp [sq, Int.sub_emod, Int.mul_emod, h1, h2] at hmod ⊢
      set x' : ℤ := (15 * a - 229 * b) / 2
      set y' : ℤ := (15 * b - a) / 2
      have hx' : 2 * x' = 15 * a - 229 * b := by omega
      have hy' : 2 * y' = 15 * b - a := by omega
      have hxy' : x' ^ 2 - 229 * y' ^ 2 = 12 ∨ x' ^ 2 - 229 * y' ^ 2 = -12 := by
        have hid : (2 * x') ^ 2 - 229 * (2 * y') ^ 2 = -4 * (a ^ 2 - 229 * b ^ 2) := by
          rw [hx', hy']; ring
        rcases hab with h | h <;> [right; left] <;> linarith
      have hlt_low : 13 * b < a := by
        have : (13 * b) ^ 2 < a ^ 2 := by rcases hab with h | h <;> nlinarith
        nlinarith
      have hlt_high : a < 17 * b := by
        have : a ^ 2 < (17 * b) ^ 2 := by rcases hab with h | h <;> nlinarith
        nlinarith
      have hnat : y'.natAbs < n := by
        have hlt : y'.natAbs < b.natAbs := by omega
        rwa [show b.natAbs = y.natAbs from Int.natAbs_abs y, hy] at hlt
      exact ih y'.natAbs hnat x' y' rfl hxy'
private noncomputable def PZ : ℤ[X] := X ^ 4 + C 229 * X ^ 2 + C 229
private noncomputable def P : ℚ[X] := X ^ 4 + C 229 * X ^ 2 + C 229
private lemma PZ_natDegree : PZ.natDegree = 4 := by unfold PZ; compute_degree!
private lemma P_natDegree : P.natDegree = 4 := by unfold P; compute_degree!
private lemma PZ_monic : PZ.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, PZ_natDegree]; simp [PZ, Polynomial.coeff_X_pow]
private lemma PZ_degree : PZ.degree = 4 := by
  rw [Polynomial.degree_eq_natDegree PZ_monic.ne_zero, PZ_natDegree]; rfl
private lemma PZ_irreducible : Irreducible PZ := by
  have h229 : Prime (229 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hI_prime : (Ideal.span {(229 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime h229.ne_zero).mpr h229
  apply Polynomial.irreducible_of_eisenstein_criterion hI_prime
  · rw [PZ_monic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [PZ_degree] at hn
    have hn4 : n < 4 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]; interval_cases n <;> simp [PZ, Polynomial.coeff_X_pow]
  · rw [PZ_degree]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp [PZ, Polynomial.coeff_X_pow]
  · exact PZ_monic.isPrimitive
private lemma P_irreducible : Irreducible P := by
  have hmap : PZ.map (Int.castRingHom ℚ) = P := by simp [PZ, P, Polynomial.C_ofNat]
  rw [← hmap]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    PZ_monic.isPrimitive).mp PZ_irreducible
private instance : Fact (Irreducible P) := ⟨P_irreducible⟩
private abbrev K : Type := AdjoinRoot P
private lemma P_ne_zero : P ≠ 0 := P_irreducible.ne_zero
private noncomputable def pb : PowerBasis ℚ K := AdjoinRoot.powerBasis P_ne_zero
private lemma pb_dim : pb.dim = 4 := by simp [pb, AdjoinRoot.powerBasis_dim, P_natDegree]
private lemma K_finrank : Module.finrank ℚ K = 4 := by rw [pb.finrank, pb_dim]
private instance : NumberField K where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  to_finiteDimensional := pb.finite
private noncomputable def θ : K := AdjoinRoot.root P
private lemma pb_gen : pb.gen = θ := AdjoinRoot.powerBasis_gen P_ne_zero
private lemma θ_eq : θ ^ 4 + 229 * θ ^ 2 + 229 = 0 := by
  have h := AdjoinRoot.eval₂_root P
  change eval₂ (AdjoinRoot.of P) θ (X ^ 4 + C 229 * X ^ 2 + C 229) = 0 at h
  simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_ofNat, map_ofNat] at h
  exact h
private lemma θ_ne_zero : θ ≠ 0 := by
  intro h; have := θ_eq; rw [h] at this; norm_num at this
private noncomputable def sigImg : K := -((θ ^ 3 + 227 * θ) / 15)
private lemma sigImg_sq : sigImg ^ 2 = -229 - θ ^ 2 := by
  unfold sigImg; linear_combination (1 / 225 : K) * (θ ^ 2 + 225) * θ_eq
private lemma aeval_P_sigImg : Polynomial.aeval sigImg P = 0 := by
  simp only [P, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  have h4 : sigImg ^ 4 = (sigImg ^ 2) ^ 2 := by ring
  rw [h4, sigImg_sq]; linear_combination θ_eq
private noncomputable def σHom : K →ₐ[ℚ] K :=
  AdjoinRoot.liftAlgHom P (Algebra.ofId ℚ K) sigImg aeval_P_sigImg
private lemma σHom_θ : σHom θ = sigImg :=
  AdjoinRoot.liftAlgHom_root P (Algebra.ofId ℚ K) sigImg aeval_P_sigImg
private lemma σHom_sq_θ : σHom (σHom θ) = -θ := by
  rw [σHom_θ]; change σHom (-((θ ^ 3 + 227 * θ) / 15)) = -θ
  simp only [map_neg, map_div₀, map_add, map_mul, map_pow, map_ofNat, σHom_θ]
  have h3 : sigImg ^ 3 = sigImg * sigImg ^ 2 := by ring
  rw [h3, sigImg_sq]; unfold sigImg
  linear_combination -(1 / 225 : K) * θ * θ_eq
private lemma σHom_four : (σHom.comp (σHom.comp (σHom.comp σHom))) = AlgHom.id ℚ K := by
  apply AdjoinRoot.algHom_ext
  change σHom (σHom (σHom (σHom θ))) = θ
  rw [σHom_sq_θ, map_neg, map_neg, σHom_sq_θ, neg_neg]
private noncomputable def σ : K ≃ₐ[ℚ] K :=
  AlgEquiv.ofAlgHom σHom (σHom.comp (σHom.comp σHom)) σHom_four σHom_four
private lemma σ_apply (x : K) : σ x = σHom x := rfl
private lemma σ_θ : σ θ = sigImg := σHom_θ
private lemma σ_sq_θ : σ (σ θ) = -θ := σHom_sq_θ
private lemma σ_pow_four : σ ^ 4 = 1 := by
  ext x; simpa [pow_succ, AlgEquiv.mul_apply, σ_apply] using AlgHom.congr_fun σHom_four x
private lemma σ_sq_ne_one : σ ^ 2 ≠ 1 := by
  intro h
  have h1 : (σ ^ 2) θ = θ := by rw [h]; rfl
  have h2 : (σ ^ 2) θ = -θ := by simpa [sq, AlgEquiv.mul_apply] using σ_sq_θ
  exact (mul_eq_zero.mp (by linear_combination h2 - h1 : (2 : K) * θ = 0)).elim
    (by norm_num) θ_ne_zero
private lemma P_map_factor :
    P.map (algebraMap ℚ K) =
      (X - C θ) * (X - C (-θ)) * (X - C sigImg) * (X - C (-sigImg)) := by
  have h1 : (X - C θ) * (X - C (-θ)) = X ^ 2 - C (θ ^ 2) := by
    rw [map_neg, sub_neg_eq_add, map_pow]; ring
  have h2 : (X - C sigImg) * (X - C (-sigImg)) = X ^ 2 - C (sigImg ^ 2) := by
    rw [map_neg, sub_neg_eq_add, map_pow]; ring
  rw [h1, mul_assoc, h2, sigImg_sq]
  have hmap : P.map (algebraMap ℚ K) = X ^ 4 + C (229 : K) * X ^ 2 + C (229 : K) := by
    simp [P, Polynomial.C_ofNat]
  rw [hmap]
  have hsum : θ ^ 2 + (-229 - θ ^ 2) = (-229 : K) := by ring
  have hprod : θ ^ 2 * (-229 - θ ^ 2) = (229 : K) := by linear_combination -θ_eq
  calc X ^ 4 + C (229 : K) * X ^ 2 + C (229 : K)
      = X ^ 4 - C (θ ^ 2 + (-229 - θ ^ 2)) * X ^ 2 + C (θ ^ 2 * (-229 - θ ^ 2)) := by
        rw [hsum, hprod, map_neg, neg_mul, sub_neg_eq_add]
    _ = X ^ 4 - (C (θ ^ 2) + C (-229 - θ ^ 2)) * X ^ 2 + C (θ ^ 2) * C (-229 - θ ^ 2) := by
        rw [map_add, map_mul]
    _ = (X ^ 2 - C (θ ^ 2)) * (X ^ 2 - C (-229 - θ ^ 2)) := by ring
private instance K_isSplittingField : Polynomial.IsSplittingField ℚ K P where
  splits' := by
    rw [P_map_factor]
    exact (((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
      (Polynomial.Splits.X_sub_C _)).mul (Polynomial.Splits.X_sub_C _)
  adjoin_rootSet' := by
    rw [eq_top_iff, ← pb.adjoin_gen_eq_top]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne P_ne_zero, pb_gen]
    simp only [P, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    exact θ_eq
private instance : IsGalois ℚ K := by
  have : Normal ℚ K := Normal.of_isSplittingField P
  exact IsGalois.mk
private lemma σ_generates : Subgroup.zpowers σ = ⊤ := by
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 4 := by
    rw [← K_finrank]; exact IsGalois.card_aut_eq_finrank ℚ K
  have hord_dvd : orderOf σ ∣ 4 := orderOf_dvd_of_pow_eq_one σ_pow_four
  have hord_ne1 : orderOf σ ≠ 1 := fun h =>
    σ_sq_ne_one (by rw [orderOf_eq_one_iff.mp h, one_pow])
  have hord_ne2 : orderOf σ ≠ 2 := fun h => σ_sq_ne_one (h ▸ pow_orderOf_eq_one σ)
  have hord : orderOf σ = 4 := by
    have hle : orderOf σ ≤ 4 := Nat.le_of_dvd (by norm_num) hord_dvd
    have hpos : 0 < orderOf σ := Nat.pos_of_dvd_of_pos hord_dvd (by norm_num)
    interval_cases h : orderOf σ
    · exact absurd rfl hord_ne1
    · exact absurd rfl hord_ne2
    · norm_num [h] at hord_dvd
    · rfl
  exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
private lemma emb_θ_im_ne_zero (φ : K →+* ℂ) : (φ θ).im ≠ 0 := by
  intro him
  have hroot : (φ θ) ^ 4 + 229 * (φ θ) ^ 2 + 229 = 0 := by
    simpa [map_add, map_mul, map_pow, map_ofNat] using congrArg φ θ_eq
  have hreal : φ θ = ((φ θ).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [hreal] at hroot
  have hre : ((φ θ).re) ^ 4 + 229 * ((φ θ).re) ^ 2 + 229 = 0 := by norm_cast at hroot
  nlinarith [sq_nonneg (φ θ).re, sq_nonneg ((φ θ).re ^ 2)]
private instance : NumberField.IsTotallyComplex K := by
  rw [NumberField.isTotallyComplex_iff]; intro v
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]; intro hreal
  have hconj : star (v.embedding θ) = v.embedding θ := by
    simpa [RingHom.comp_apply] using
      RingHom.congr_fun (NumberField.InfinitePlace.isReal_iff.mp hreal) θ
  exact emb_θ_im_ne_zero v.embedding (Complex.conj_eq_iff_im.mp hconj)
private noncomputable def s : K := (2 * θ ^ 2 + 229) / 15
private lemma s_sq : s ^ 2 = 229 := by unfold s; linear_combination (4 / 225 : K) * θ_eq
private lemma s_ne_zero : s ≠ 0 := by intro h; have := s_sq; rw [h] at this; norm_num at this
private lemma σ_s : σ s = -s := by
  simp only [s, map_div₀, map_add, map_mul, map_pow, map_ofNat, σ_θ, sigImg_sq]; ring
private lemma s_mem_maxReal : s ∈ NumberField.maximalRealSubfield K := by
  intro φ
  have hs2 : (φ s) ^ 2 = 229 := by simpa [map_pow, map_ofNat] using congrArg φ s_sq
  have him_eq : (2 * (φ s).re) * (φ s).im = 0 := by
    have := congrArg Complex.im hs2; simp [sq] at this; linarith
  have hre_eq : (φ s).re ^ 2 - (φ s).im ^ 2 = 229 := by
    have := congrArg Complex.re hs2; simp [sq] at this; linarith
  have him0 : (φ s).im = 0 := by
    by_contra hne
    have hre0 : (φ s).re = 0 := by
      rcases mul_eq_zero.mp him_eq with h | h
      · linarith
      · exact absurd h hne
    rw [hre0] at hre_eq; nlinarith [sq_nonneg (φ s).im]
  exact Complex.conj_eq_iff_im.mpr him0
private lemma θ_not_mem_maxReal : θ ∉ NumberField.maximalRealSubfield K := by
  intro h
  let φ : K →+* ℂ := (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := K)).toRingHom
  exact emb_θ_im_ne_zero φ (Complex.conj_eq_iff_im.mp (h φ))
private instance : NumberField.IsCMField K := by
  have h_fin_mul := Module.finrank_mul_finrank ℚ (NumberField.maximalRealSubfield K) K
  rw [K_finrank] at h_fin_mul
  have h_ge2_left : 2 ≤ Module.finrank ℚ (NumberField.maximalRealSubfield K) := by
    let v : Fin 2 → NumberField.maximalRealSubfield K := ![1, ⟨s, s_mem_maxReal⟩]
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hgK : algebraMap ℚ K (g 0) + algebraMap ℚ K (g 1) * s = 0 := by
        simpa [Fin.sum_univ_two, v, Algebra.smul_def] using congrArg Subtype.val hg
      have hσ : algebraMap ℚ K (g 0) - algebraMap ℚ K (g 1) * s = 0 := by
        have := congrArg σ hgK
        simp only [map_add, map_mul, map_zero, AlgEquiv.commutes, σ_s] at this
        linear_combination this
      have h0K : algebraMap ℚ K (g 0) = 0 :=
        (mul_eq_zero.mp (by linear_combination hgK + hσ : (2 : K) * algebraMap ℚ K (g 0) = 0)).resolve_left
          (by norm_num)
      have h1K : algebraMap ℚ K (g 1) = 0 := by
        have h21 : (2 : K) * algebraMap ℚ K (g 1) = 0 :=
          (mul_eq_zero.mp (by linear_combination hgK - hσ : (2 : K) * algebraMap ℚ K (g 1) * s = 0)).resolve_right
            s_ne_zero
        exact (mul_eq_zero.mp h21).resolve_left (by norm_num)
      intro i; fin_cases i
      · exact (map_eq_zero (algebraMap ℚ K)).mp h0K
      · exact (map_eq_zero (algebraMap ℚ K)).mp h1K
    simpa using hli.fintype_card_le_finrank
  have h_ge2_right : 2 ≤ Module.finrank (NumberField.maximalRealSubfield K) K := by
    by_contra hlt
    have hpos : 0 < Module.finrank (NumberField.maximalRealSubfield K) K :=
      Nat.pos_of_mul_pos_left (by omega : 0 < Module.finrank ℚ (NumberField.maximalRealSubfield K) *
        Module.finrank (NumberField.maximalRealSubfield K) K)
    have hsub : Submodule.span (NumberField.maximalRealSubfield K) {(1 : K)} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [show Module.finrank (NumberField.maximalRealSubfield K) K = 1 by omega,
        finrank_span_singleton one_ne_zero]
    rcases Submodule.mem_span_singleton.mp (show θ ∈ _ by rw [hsub]; trivial) with ⟨c, hc⟩
    have hθc : c.1 = θ := by rw [← hc, Algebra.smul_def, mul_one]; rfl
    exact θ_not_mem_maxReal (hθc ▸ c.2)
  have : Algebra.IsQuadraticExtension (NumberField.maximalRealSubfield K) K := ⟨by nlinarith⟩
  exact NumberField.IsCMField.mk

-- Algebraic integers ω, u, α in 𝓞 K
private noncomputable def ωK : K := (θ ^ 2 + 122) / 15
private lemma ωK_eq : ωK ^ 2 - ωK - 57 = 0 := by unfold ωK; linear_combination (1 / 225 : K) * θ_eq
private lemma ωK_isIntegral : IsIntegral ℤ ωK := by
  refine ⟨X ^ 2 - X - C 57, ?_, ?_⟩
  · have hdeg : (X ^ 2 - X - C (57 : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_ofNat, map_ofNat]; exact ωK_eq
private noncomputable def ω : 𝓞 K := ⟨ωK, ωK_isIntegral⟩
private noncomputable def u : 𝓞 K := ω - 1
private noncomputable def α : 𝓞 K := 6 + u
private noncomputable def σO : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ.toRingEquiv
private lemma σ_ωK : σ ωK = 1 - ωK := by
  simp only [ωK, map_div₀, map_add, map_pow, map_ofNat, σ_θ, sigImg_sq]; ring
private lemma u_eq : u ^ 2 + u = 57 := by
  apply Subtype.ext; change (ωK - 1) ^ 2 + (ωK - 1) = (57 : K); linear_combination ωK_eq
private lemma σO_u : σO u = -(u + 1) := by
  apply Subtype.ext; change σ (ωK - 1) = -((ωK - 1) + 1); rw [map_sub, map_one, σ_ωK]; ring
private lemma σO_sq_u : σO (σO u) = u := by rw [σO_u, map_neg, map_add, map_one, σO_u]; ring
private lemma σO_sq_α : σO (σO α) = α := by simp only [α, map_add, map_ofNat, σO_sq_u]
private lemma σO_four (x : 𝓞 K) : σO (σO (σO (σO x))) = x := by
  apply Subtype.ext
  change σ (σ (σ (σ (x : K)))) = (x : K)
  simpa [pow_succ, AlgEquiv.mul_apply] using AlgEquiv.congr_fun σ_pow_four (x : K)
private noncomputable def J : Ideal (𝓞 K) := Ideal.span {(3 : 𝓞 K), u}
private lemma three_ne_zero_OK : (3 : 𝓞 K) ≠ 0 := by
  intro h; have hK : ((3 : 𝓞 K) : K) = ((0 : 𝓞 K) : K) := congrArg Subtype.val h
  push_cast at hK; norm_num at hK
private lemma J_ne_bot : J ≠ ⊥ := fun h =>
  three_ne_zero_OK (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (by simp)))
private lemma J_mem_nzd : J ∈ nonZeroDivisors (Ideal (𝓞 K)) :=
  mem_nonZeroDivisors_iff_ne_zero.mpr J_ne_bot
private lemma σO_J : Ideal.map σO J = Ideal.span {(3 : 𝓞 K), -(u + 1)} := by
  unfold J; rw [Ideal.map_span]; simp [Set.image_pair, σO_u, map_ofNat]
private lemma σO_sq_J : Ideal.map σO (Ideal.map σO J) = J := by
  rw [σO_J, Ideal.map_span]; simp [Set.image_pair, σO_u, map_ofNat, map_neg, map_add, map_one, J]
private lemma J_mul_σO_J : J * Ideal.map σO J = Ideal.span {(3 : 𝓞 K)} := by
  apply le_antisymm
  · rw [σO_J, J, Ideal.span_mul_span', Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    change a * b ∈ Ideal.span {(3 : 𝓞 K)}; rw [Ideal.mem_span_singleton]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨3, by ring⟩
    · exact ⟨-(u + 1), by ring⟩
    · exact ⟨u, by ring⟩
    · exact ⟨-19, by linear_combination -u_eq⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : (3 : 𝓞 K) * -(u + 1) ∈ J * Ideal.map σO J :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (by rw [σO_J]; exact Ideal.subset_span (by simp))
    have h2 : u * (3 : 𝓞 K) ∈ J * Ideal.map σO J :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (by rw [σO_J]; exact Ideal.subset_span (by simp))
    rw [show (3 : 𝓞 K) = -((3 : 𝓞 K) * -(u + 1) + u * (3 : 𝓞 K)) by ring]
    exact Submodule.neg_mem _ (Ideal.add_mem _ h1 h2)
private lemma J_cube : J ^ 3 = Ideal.span {α} := by
  have hpow : J ^ 3 = J * J * J := by ring
  rw [hpow]
  apply le_antisymm
  · have hJ2 : J * J = Ideal.span {(3 : 𝓞 K) * 3, (3 : 𝓞 K) * u, u * u} := by
      unfold J; rw [Ideal.span_mul_span']
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro x ⟨a, ha, b, hb, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        dsimp only
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
        · rw [mul_comm u 3]; exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      · rw [Ideal.span_le]
        rintro x (rfl | rfl | rfl)
        · exact Ideal.subset_span ⟨3, by simp, 3, by simp, rfl⟩
        · exact Ideal.subset_span ⟨3, by simp, u, by simp, rfl⟩
        · exact Ideal.subset_span ⟨u, by simp, u, by simp, rfl⟩
    rw [hJ2, J, Ideal.span_mul_span', Ideal.span_le]
    rintro x ⟨a, ha, b, hb, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    change a * b ∈ Ideal.span {α}; rw [Ideal.mem_span_singleton]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨u - 5, by unfold α; linear_combination -u_eq⟩
    · exact ⟨19 - 2 * u, by unfold α; linear_combination 2 * u_eq⟩
    · exact ⟨19 - 2 * u, by unfold α; linear_combination 2 * u_eq⟩
    · exact ⟨-38 + 7 * u, by unfold α; linear_combination -4 * u_eq⟩
    · exact ⟨-38 + 7 * u, by unfold α; linear_combination -4 * u_eq⟩
    · exact ⟨133 - 15 * u, by unfold α; linear_combination (u + 14) * u_eq⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h3 : (3 : 𝓞 K) ∈ J := Ideal.subset_span (by simp)
    have hu : u ∈ J := Ideal.subset_span (by simp)
    have hu3 : u * u * u ∈ J * J * J := Ideal.mul_mem_mul (Ideal.mul_mem_mul hu hu) hu
    have h3u2 : (3 : 𝓞 K) * u * u ∈ J * J * J := Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 hu) hu
    have h9u : (3 : 𝓞 K) * 3 * u ∈ J * J * J := Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h3) hu
    have h27 : (3 : 𝓞 K) * 3 * 3 ∈ J * J * J := Ideal.mul_mem_mul (Ideal.mul_mem_mul h3 h3) h3
    have hα : α = u * u * u + (3 : 𝓞 K) * u * u - 6 * ((3 : 𝓞 K) * 3 * u) -
        4 * ((3 : 𝓞 K) * 3 * 3) := by unfold α; linear_combination -(u + 2) * u_eq
    rw [hα]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ hu3 h3u2)
      (Ideal.mul_mem_left _ _ h9u)) (Ideal.mul_mem_left _ _ h27)
private lemma rat_of_isIntegral_K {r : ℚ} (hr : IsIntegral ℤ (algebraMap ℚ K r)) :
    ∃ m : ℤ, (m : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp hr)
private lemma J_not_principal : ¬ Submodule.IsPrincipal J := by
  rintro ⟨⟨γ, hγ_eq⟩⟩
  have hγ_span : J = Ideal.span {γ} := by simpa using hγ_eq
  have hγ_ne : γ ≠ 0 := fun h0 => J_ne_bot (by rwa [h0, Ideal.span_singleton_zero] at hγ_span)
  let δ : 𝓞 K := γ * σO (σO γ)
  have hδ_span : Ideal.span {δ} = J ^ 2 := by
    calc Ideal.span {δ} = Ideal.span {γ} * Ideal.span {σO (σO γ)} :=
          (Ideal.span_singleton_mul_span_singleton γ (σO (σO γ))).symm
      _ = J * Ideal.map σO (Ideal.map σO J) := by
          rw [hγ_span, Ideal.map_span, Ideal.map_span]; simp [Set.image_singleton]
      _ = J ^ 2 := by rw [σO_sq_J]; ring
  have hδ_fixed : σO (σO δ) = δ := by simp only [δ, map_mul, σO_four, mul_comm]
  have hδ_ne : δ ≠ 0 := mul_ne_zero hγ_ne fun h0 =>
    hγ_ne (σO.injective (σO.injective (by simpa using h0)))
  have hα_span : Ideal.span {α} = Ideal.span {γ * δ} := by
    calc Ideal.span {α} = J ^ 3 := J_cube.symm
      _ = J * J ^ 2 := by ring
      _ = Ideal.span {γ} * Ideal.span {δ} := by rw [← hδ_span, hγ_span]
      _ = Ideal.span {γ * δ} := Ideal.span_singleton_mul_span_singleton γ δ
  rcases Ideal.span_singleton_eq_span_singleton.mp hα_span.symm with ⟨v, hv⟩
  let η : 𝓞 K := γ * (v : 𝓞 K)
  have hηδ : η * δ = α := by dsimp [η]; linear_combination hv
  have hη_fixed : σO (σO η) = η := by
    apply mul_right_cancel₀ hδ_ne
    calc σO (σO η) * δ = σO (σO η) * σO (σO δ) := by rw [hδ_fixed]
      _ = σO (σO (η * δ)) := by simp only [map_mul]
      _ = α := by rw [hηδ, σO_sq_α]
      _ = η * δ := hηδ.symm
  have hη_span : Ideal.span {η} = J := by
    rw [hγ_span]; exact Ideal.span_singleton_mul_right_unit v.isUnit γ
  have hη_norm_span : Ideal.span {η * σO η} = Ideal.span {(3 : 𝓞 K)} := by
    calc Ideal.span {η * σO η} = Ideal.span {η} * Ideal.span {σO η} :=
          (Ideal.span_singleton_mul_span_singleton η (σO η)).symm
      _ = J * Ideal.map σO J := by
          rw [← hη_span, Ideal.map_span]; simp [Set.image_singleton]
      _ = Ideal.span {(3 : 𝓞 K)} := J_mul_σO_J
  let b : Module.Basis (Fin 4) ℚ K := pb.basis.reindex (finCongr pb_dim)
  have hb_pow (i : Fin 4) : b i = θ ^ (i : ℕ) := by simp [b, pb_gen]
  let c : Fin 4 → ℚ := fun i => b.repr (η : K) i
  have hη_expand : (η : K) = algebraMap ℚ K (c 0) + algebraMap ℚ K (c 1) * θ +
      algebraMap ℚ K (c 2) * θ ^ 2 + algebraMap ℚ K (c 3) * θ ^ 3 := by
    have h := (b.sum_repr (η : K)).symm
    rw [Fin.sum_univ_four] at h
    simp only [hb_pow, Algebra.smul_def] at h
    change (η : K) = algebraMap ℚ K (c 0) * θ ^ 0 + algebraMap ℚ K (c 1) * θ ^ 1 +
      algebraMap ℚ K (c 2) * θ ^ 2 + algebraMap ℚ K (c 3) * θ ^ 3 at h
    rw [h]; ring
  have hσ2_η : σ (σ (η : K)) = (η : K) := congrArg Subtype.val hη_fixed
  have hσ2_expand : σ (σ (η : K)) = algebraMap ℚ K (c 0) - algebraMap ℚ K (c 1) * θ +
      algebraMap ℚ K (c 2) * θ ^ 2 - algebraMap ℚ K (c 3) * θ ^ 3 := by
    rw [hη_expand]; simp only [map_add, map_mul, map_pow, AlgEquiv.commutes, σ_sq_θ]; ring
  have hdiff : (2 * c 1) • b 1 + (2 * c 3) • b 3 = 0 := by
    rw [hb_pow 1, hb_pow 3, Algebra.smul_def, Algebra.smul_def]
    change algebraMap ℚ K (2 * c 1) * θ ^ 1 + algebraMap ℚ K (2 * c 3) * θ ^ 3 = 0
    simp only [map_mul, map_ofNat, pow_one]
    linear_combination hη_expand.symm - hσ2_expand.symm + hσ2_η.symm
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun z => b.repr z 1) hdiff
    simp [Module.Basis.repr_self] at h; linarith
  have hc3 : c 3 = 0 := by
    have h := congrArg (fun z => b.repr z 3) hdiff
    simp [Module.Basis.repr_self] at h; linarith
  let p : ℚ := c 0 - (229 / 2) * c 2
  let q : ℚ := (15 / 2) * c 2
  have hη_pq : (η : K) = algebraMap ℚ K p + algebraMap ℚ K q * s := by
    rw [hη_expand, hc1, hc3]
    simp only [p, q, s, map_sub, map_mul, map_div₀, map_ofNat, map_zero, zero_mul, add_zero]; ring
  have hση_pq : σ (η : K) = algebraMap ℚ K p - algebraMap ℚ K q * s := by
    rw [hη_pq]; simp only [map_add, map_mul, AlgEquiv.commutes, σ_s]; ring
  have htr : ((η + σO η : 𝓞 K) : K) = algebraMap ℚ K (2 * p) := by
    change (η : K) + σ (η : K) = algebraMap ℚ K (2 * p)
    rw [hση_pq, hη_pq]; simp only [map_mul, map_ofNat]; ring
  have hnm : ((η * σO η : 𝓞 K) : K) = algebraMap ℚ K (p ^ 2 - 229 * q ^ 2) := by
    change (η : K) * σ (η : K) = algebraMap ℚ K (p ^ 2 - 229 * q ^ 2)
    rw [hση_pq, hη_pq]; simp only [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination -(algebraMap ℚ K q) ^ 2 * s_sq
  obtain ⟨x, hx⟩ := rat_of_isIntegral_K (by rw [← htr]; exact (η + σO η).2)
  obtain ⟨n, hn⟩ := rat_of_isIntegral_K (by rw [← hnm]; exact (η * σO η).2)
  have hη_mul_eq_n : η * σO η = (n : 𝓞 K) := by
    apply Subtype.ext; change ((η * σO η : 𝓞 K) : K) = ((n : 𝓞 K) : K)
    rw [hnm, ← hn]; simp
  have hn_span : Ideal.span {(n : 𝓞 K)} = Ideal.span {(3 : 𝓞 K)} := by
    rw [← hη_mul_eq_n]; exact hη_norm_span
  have hn_pm3 : n = 3 ∨ n = -3 := by
    rcases Ideal.span_singleton_eq_span_singleton.mp hn_span.symm with ⟨w, hw⟩
    have hn_ne : (n : ℚ) ≠ 0 := by
      intro h0; have hn0 : n = 0 := by exact_mod_cast h0
      rw [hn0, Int.cast_zero, Ideal.span_singleton_zero] at hn_span
      exact three_ne_zero_OK (Ideal.mem_bot.mp (hn_span ▸ Ideal.subset_span rfl))
    have h3K : (3 : K) ≠ 0 := by norm_num
    have hnK : (n : K) ≠ 0 := fun h0 =>
      hn_ne ((map_eq_zero (algebraMap ℚ K)).mp (by simpa using h0))
    have hw_val : ((w : 𝓞 K) : K) = algebraMap ℚ K ((n : ℚ) / 3) := by
      have hK : (3 : K) * ((w : 𝓞 K) : K) = (n : K) := congrArg Subtype.val hw
      rw [map_div₀, map_intCast, map_ofNat]; field_simp [h3K]; linear_combination hK
    have hwinv_val : (((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K (3 / (n : ℚ)) := by
      have hK : ((w : 𝓞 K) : K) * (((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := congrArg Subtype.val w.mul_inv
      rw [hw_val] at hK; rw [map_div₀, map_ofNat, map_intCast] at hK ⊢
      field_simp [h3K, hnK] at hK ⊢; linear_combination hK
    obtain ⟨a, ha⟩ := rat_of_isIntegral_K (by rw [← hw_val]; exact (w : 𝓞 K).2)
    obtain ⟨b, hb⟩ := rat_of_isIntegral_K (by rw [← hwinv_val]; exact ((w⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2)
    have hab : a * b = 1 := by
      have habQ : (a : ℚ) * (b : ℚ) = 1 := by rw [ha, hb]; field_simp [hn_ne]
      exact_mod_cast habQ
    have ha_pm : a = 1 ∨ a = -1 :=
      (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hab).imp And.left And.left
    have hn_eqZ : n = 3 * a := by exact_mod_cast (show (n : ℚ) = 3 * (a : ℚ) by rw [ha]; ring)
    rcases ha_pm with rfl | rfl <;> [left; right] <;> omega
  let r : ℚ := 2 * q
  have hr_sq : 229 * r ^ 2 = ((x ^ 2 - 4 * n : ℤ) : ℚ) := by
    simp only [r, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, hx, hn]; ring
  have hr_den : r.den = 1 := by
    have hd_pos : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hnum_mul : r * (r.den : ℚ) = (r.num : ℚ) := by
      rw [← div_mul_cancel₀ (r.num : ℚ) hd_pos, r.num_div_den]
    have hmulZ : (229 * r.num ^ 2 : ℤ) = (x ^ 2 - 4 * n) * (r.den : ℤ) ^ 2 := by
      have : ((229 * r.num ^ 2 : ℤ) : ℚ) = (((x ^ 2 - 4 * n) * (r.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        have h1 : (r.num : ℚ) ^ 2 = r ^ 2 * (r.den : ℚ) ^ 2 := by
          linear_combination -(r * r.den + r.num) * hnum_mul
        rw [h1, show 229 * (r ^ 2 * (r.den : ℚ) ^ 2) = (229 * r ^ 2) * (r.den : ℚ) ^ 2 by ring,
          hr_sq]
        push_cast; ring
      exact_mod_cast this
    have hdvdN : r.den ^ 2 ∣ 229 * r.num.natAbs ^ 2 := by
      have hdvdZ : (r.den : ℤ) ^ 2 ∣ 229 * r.num ^ 2 := ⟨x ^ 2 - 4 * n, by linarith⟩
      simpa [Int.natAbs_pow, Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
    have hdvd229 : r.den ^ 2 ∣ 229 :=
      ((r.reduced.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hdvdN
    by_contra hne1
    obtain ⟨p0, hp0_prime, hp0_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp0_sq_dvd : p0 ^ 2 ∣ 229 := dvd_trans (pow_dvd_pow_of_dvd hp0_dvd 2) hdvd229
    have hp0_eq : p0 = 229 := ((by norm_num : Nat.Prime 229).eq_one_or_self_of_dvd p0
      (dvd_trans (dvd_pow_self p0 (by norm_num)) hp0_sq_dvd)).resolve_left hp0_prime.ne_one
    rw [hp0_eq] at hp0_sq_dvd; norm_num at hp0_sq_dvd
  let y : ℤ := r.num
  have hy : (y : ℚ) = r := by rw [← r.num_div_den, hr_den]; simp [y]
  have hxy : x ^ 2 - 229 * y ^ 2 = 4 * n := by
    have hQ : ((x ^ 2 - 229 * y ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
      push_cast; rw [hy]; have h := hr_sq; push_cast at h; linarith
    exact_mod_cast hQ
  exact no_norm_pm12 y.natAbs x y rfl (by rcases hn_pm3 with rfl | rfl <;> [left; right] <;> linarith)
private lemma galoisAct_mk0 (I : nonZeroDivisors (Ideal (𝓞 K))) :
    galoisAct σ (ClassGroup.mk0 I) = ClassGroup.mk0 (idealMap σ I) := by
  unfold galoisAct
  set J0 := (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose
  have hJ0 : ClassGroup.mk0 J0 = ClassGroup.mk0 I :=
    (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec
  rcases ClassGroup.mk0_eq_mk0_iff.mp hJ0 with ⟨x, y, hx, hy, hxy⟩
  rw [ClassGroup.mk0_eq_mk0_iff]
  refine ⟨σO x, σO y, (map_ne_zero_iff σO σO.injective).mpr hx,
    (map_ne_zero_iff σO σO.injective).mpr hy, ?_⟩
  have hmap := congrArg (Ideal.map σO) hxy
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton] at hmap
  exact hmap
private noncomputable def galoisActHom : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K) where
  toFun := galoisAct σ
  map_one' := by
    rw [← map_one ClassGroup.mk0, galoisAct_mk0]
    have h1 : idealMap σ 1 = 1 := by
      ext : 1; simp only [idealMap, Submonoid.coe_one, Ideal.one_eq_top]; exact Ideal.map_top σO
    rw [h1, map_one]
  map_mul' a b := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective a
    obtain ⟨I', rfl⟩ := ClassGroup.mk0_surjective b
    have hm : idealMap σ (I * I') = idealMap σ I * idealMap σ I' := by
      ext : 1; exact Ideal.map_mul _ _ _
    rw [← map_mul ClassGroup.mk0, galoisAct_mk0, hm, map_mul, galoisAct_mk0, galoisAct_mk0]
private lemma galoisActHom_four (c : ClassGroup (𝓞 K)) :
    galoisActHom (galoisActHom (galoisActHom (galoisActHom c))) = c := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  simp only [galoisActHom, MonoidHom.coe_mk, OneHom.coe_mk, galoisAct_mk0]
  congr 1; ext : 1
  change Ideal.map σO.toRingHom (Ideal.map σO.toRingHom
    (Ideal.map σO.toRingHom (Ideal.map σO.toRingHom I.1))) = I.1
  rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
  have hcomp : ((σO.toRingHom.comp σO.toRingHom).comp σO.toRingHom).comp σO.toRingHom =
      RingHom.id (𝓞 K) := RingHom.ext σO_four
  rw [hcomp, Ideal.map_id]

end OMA.P179602

open OMA.P179602 OMA.S_mo_179602 NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179602.main) := by
  intro hmain
  let J0 : nonZeroDivisors (Ideal (𝓞 K)) := ⟨J, J_mem_nzd⟩
  let y : ClassGroup (𝓞 K) := ClassGroup.mk0 J0
  have hy_ne : y ≠ 1 := by
    dsimp [y, J0]; rw [ClassGroup.mk0_eq_one_iff]; exact J_not_principal
  have hy_cube : y ^ 3 = 1 := by
    rw [(map_pow ClassGroup.mk0 J0 3).symm, ClassGroup.mk0_eq_one_iff]
    change Submodule.IsPrincipal (J ^ 3); rw [J_cube]; exact ⟨⟨α, rfl⟩⟩
  have hy_sig : galoisActHom y = y⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    change ClassGroup.mk0 J0 * galoisAct σ (ClassGroup.mk0 J0) = 1
    rw [galoisAct_mk0, ← map_mul ClassGroup.mk0, ClassGroup.mk0_eq_one_iff]
    change Submodule.IsPrincipal (J * Ideal.map σO J); rw [J_mul_σO_J]; exact ⟨⟨3, rfl⟩⟩
  have hy_sig2 : galoisActHom (galoisActHom y) = y := by
    change galoisAct σ (galoisAct σ (ClassGroup.mk0 J0)) = ClassGroup.mk0 J0
    rw [galoisAct_mk0, galoisAct_mk0]; congr 1; ext : 1; exact σO_sq_J
  have hy_sig3 : galoisActHom (galoisActHom (galoisActHom y)) = y⁻¹ := by rw [hy_sig2, hy_sig]
  obtain ⟨x, hx⟩ := hmain K K_finrank σ σ_generates (y ^ 2)
  have hy_eq : x * galoisActHom x = y := by
    have hy4 : (y ^ 2) ^ 2 = y := by
      calc (y ^ 2) ^ 2 = y ^ (3 + 1) := by rw [← pow_mul]
        _ = y ^ 3 * y := by rw [pow_add, pow_one]
        _ = y := by rw [hy_cube, one_mul]
    simpa [typenorm, galoisActHom, hy4] using hx
  let ψ : ClassGroup (𝓞 K) → ClassGroup (𝓞 K) := fun z =>
    z * (galoisActHom z)⁻¹ * galoisActHom (galoisActHom z) *
      (galoisActHom (galoisActHom (galoisActHom z)))⁻¹
  have hψ_x : ψ (x * galoisActHom x) = 1 := by
    dsimp [ψ]; simp only [map_mul, galoisActHom_four]
    set a := x; set b := galoisActHom x; set c := galoisActHom b; set d := galoisActHom c
    calc (a * b) * (b * c)⁻¹ * (c * d) * (d * a)⁻¹
        = (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) * (d * d⁻¹) := by rw [mul_inv, mul_inv]; ac_rfl
      _ = 1 := by simp
  have hψ_y : ψ y = y := by
    dsimp [ψ]; rw [hy_sig3, hy_sig2, hy_sig, inv_inv]
    calc y * y * y * y = y ^ 3 * y := by simp [pow_succ, mul_assoc]
      _ = y := by rw [hy_cube, one_mul]
  rw [hy_eq] at hψ_x
  exact hy_ne (hψ_y.symm.trans hψ_x)
