import OMAStatements.S_mo_397717

open OMA.S_mo_397717
open scoped WeierstrassCurve

namespace OMA.P_mo_397717

section Part1

private lemma part1a
    (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (t : Points W L) (ht : IsOfFinAddOrder t) (h0 : proj W t = 0) :
    ∃ s : Points W K, IsOfFinAddOrder s ∧ lift W s = t := by
  have hmem : t ∈ (lift (L := L) W).range := (QuotientAddGroup.eq_zero_iff t).mp h0
  rcases hmem with ⟨s, rfl⟩
  refine ⟨s, ?_, rfl⟩
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at ht ⊢
  rcases ht with ⟨n, hn, hnt⟩
  refine ⟨n, hn, ?_⟩
  apply WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) (Algebra.ofId K L)
  rw [map_nsmul, map_zero]
  exact hnt

private lemma part1b
    (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    [FiniteDimensional K L] [DecidableEq K] [DecidableEq L]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (c : Points W L ⧸ (lift (L := L) W).range) (hc : IsOfFinAddOrder c) :
    ∃ t : Points W L, IsOfFinAddOrder t ∧ proj W t = Module.finrank K L • c := by
  rcases QuotientAddGroup.mk'_surjective _ c with ⟨P, rfl⟩
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hc
  rcases hc with ⟨m, hm, hmc⟩
  have hmP_mem : m • P ∈ (lift (L := L) W).range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change proj W (m • P) = 0
    rw [map_nsmul]
    exact hmc
  rcases hmP_mem with ⟨R, hR⟩
  -- Build finite Galois closure M of L/K inside AlgebraicClosure L
  let Ω := AlgebraicClosure L
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  haveI : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  let M := IntermediateField.normalClosure K L Ω
  letI : DecidableEq M := Classical.decEq M
  haveI : FiniteDimensional K M := normalClosure.is_finiteDimensional K L Ω
  haveI : IsGalois K M := IsGalois.normalClosure K L Ω
  haveI : Algebra.IsSeparable K L := inferInstance
  -- Cardinality of K-embeddings L -> M equals finrank K L
  have hsplits : ∀ x : L, ((minpoly K x).map (algebraMap K M)).Splits := by
    intro x
    have hmin : minpoly K x = minpoly K (algebraMap L M x) :=
      (minpoly.algebraMap_eq (algebraMap L M).injective x).symm
    rw [hmin]
    exact Normal.splits (inferInstance : Normal K M) (algebraMap L M x)
  letI : Fintype (L →ₐ[K] M) := minpoly.AlgHom.fintype K L M
  have hcard_eq : Fintype.card (L →ₐ[K] M) = Module.finrank K L :=
    AlgHom.card_of_splits K L M hsplits
  -- Norm / trace point N in E(M)
  let N : Points W M :=
    ∑ σ : L →ₐ[K] M, WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ P
  -- N is fixed by every τ in Gal(M/K)
  have hN_fixed : ∀ τ : M ≃ₐ[K] M,
      WeierstrassCurve.Affine.Point.map (W' := W.toAffine) τ.toAlgHom N = N := by
    intro τ
    dsimp only [N]
    rw [map_sum]
    let e : (L →ₐ[K] M) ≃ (L →ₐ[K] M) :=
      { toFun := fun σ => τ.toAlgHom.comp σ
        invFun := fun σ => τ.symm.toAlgHom.comp σ
        left_inv := fun σ => by ext x; simp
        right_inv := fun σ => by ext x; simp }
    refine Fintype.sum_equiv e _ _ (fun σ => ?_)
    exact WeierstrassCurve.Affine.Point.map_map (W' := W.toAffine) σ τ.toAlgHom P
  -- Descent: N lies in the image of baseChange K M
  have hN_desc : ∃ Q₀ : Points W K,
      WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) K M Q₀ = N := by
    cases hN : N with
    | zero =>
      exact ⟨0, rfl⟩
    | some x y hxy =>
      have hx_fix : ∀ τ : M ≃ₐ[K] M, τ x = x := by
        intro τ
        have hτ := hN_fixed τ
        rw [hN, WeierstrassCurve.Affine.Point.map_some] at hτ
        exact (WeierstrassCurve.Affine.Point.some.inj hτ).1
      have hy_fix : ∀ τ : M ≃ₐ[K] M, τ y = y := by
        intro τ
        have hτ := hN_fixed τ
        rw [hN, WeierstrassCurve.Affine.Point.map_some] at hτ
        exact (WeierstrassCurve.Affine.Point.some.inj hτ).2
      rcases (IsGalois.mem_range_algebraMap_iff_fixed x).mpr hx_fix with ⟨x₀, hx₀⟩
      rcases (IsGalois.mem_range_algebraMap_iff_fixed y).mpr hy_fix with ⟨y₀, hy₀⟩
      have hxy₀ : WeierstrassCurve.Affine.Nonsingular (W.toAffine⁄K) x₀ y₀ := by
        refine (W.toAffine.baseChange_nonsingular (Algebra.ofId K M).injective x₀ y₀).mp ?_
        simpa [hx₀, hy₀] using hxy
      refine ⟨WeierstrassCurve.Affine.Point.some x₀ y₀ hxy₀, ?_⟩
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp [hx₀, hy₀]
  rcases hN_desc with ⟨Q₀, hQ₀⟩
  -- Define t = finrank K L • P - lift W Q₀
  refine ⟨Module.finrank K L • P - lift W Q₀, ?_, ?_⟩
  · -- Prove m • t = 0 by mapping into E(M)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨m, hm, ?_⟩
    let ι : L →ₐ[K] M := IsScalarTower.toAlgHom K L M
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) ι
    rw [map_zero, map_nsmul, map_sub, map_nsmul]
    have h1 : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) ι (lift W Q₀) = N := by
      rw [← hQ₀]
      exact WeierstrassCurve.Affine.Point.map_baseChange (W' := W.toAffine) ι Q₀
    rw [h1, smul_sub]
    have h2 : m • (Module.finrank K L •
        WeierstrassCurve.Affine.Point.map (W' := W.toAffine) ι P) =
        Module.finrank K L •
        WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) K M R := by
      rw [smul_comm, ← map_nsmul, ← hR]
      rw [WeierstrassCurve.Affine.Point.map_baseChange (W' := W.toAffine) ι R]
    have h3 : m • N =
        Module.finrank K L •
        WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) K M R := by
      dsimp only [N]
      rw [Finset.smul_sum]
      have hterm : ∀ σ : L →ₐ[K] M,
          m • WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ P =
          WeierstrassCurve.Affine.Point.baseChange (W' := W.toAffine) K M R := by
        intro σ
        rw [← map_nsmul, ← hR]
        exact WeierstrassCurve.Affine.Point.map_baseChange (W' := W.toAffine) σ R
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, hcard_eq]
    rw [h2, h3, sub_self]
  · -- Prove proj W t = finrank K L • proj W P
    rw [map_sub, map_nsmul]
    have hQ0_zero : proj W (lift (L := L) W Q₀) = 0 := by
      change (lift (L := L) W Q₀ : Points W L ⧸ (lift (L := L) W).range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨Q₀, rfl⟩
    rw [hQ0_zero, sub_zero]

end Part1

section Part2

private lemma rat_sq_ne_of_prime_dvd {p n : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hndvd : ¬ p ^ 2 ∣ n)
    (r : ℚ) : r ^ 2 ≠ (n : ℚ) := by
  intro hr
  have hn0 : n ≠ 0 := by
    intro h0
    subst h0
    exact hndvd (dvd_zero _)
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hnum : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
    have h1 : (r.num : ℚ) = r * (r.den : ℚ) := (Rat.mul_den_eq_num r).symm
    calc (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [h1]
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
      _ = (n : ℚ) * (r.den : ℚ) ^ 2 := by rw [hr]
  have hnat : r.num.natAbs ^ 2 = n * r.den ^ 2 := by
    have hint : (r.num : ℤ) ^ 2 = (n : ℤ) * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have habs : ((r.num : ℤ) ^ 2).natAbs = ((n : ℤ) * (r.den : ℤ) ^ 2).natAbs :=
      congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hnum0 : r.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hnat
    have := mul_eq_zero.mp hnat.symm
    rcases this with h | h
    · exact hn0 h
    · exact r.den_nz (eq_zero_of_pow_eq_zero h)
  have hfac := congrArg (fun k => k.factorization p) hnat
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul hn0 (pow_ne_zero 2 r.den_nz), Finsupp.add_apply] at hfac
  have hnp : n.factorization p = 1 := by
    have hge : 1 ≤ n.factorization p := by
      rw [hp.dvd_iff_one_le_factorization hn0] at hdvd
      exact hdvd
    have hlt : n.factorization p < 2 := by
      by_contra hge2
      push_neg at hge2
      exact hndvd ((hp.pow_dvd_iff_le_factorization hn0).mpr hge2)
    omega
  omega

private abbrev F2 : Type := QuadraticAlgebra ℚ 2 0

private instance fact_sq_ne_two : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r) :=
  ⟨fun r => by
    simp only [zero_mul, add_zero]
    exact rat_sq_ne_of_prime_dvd Nat.prime_two (dvd_refl 2) (by decide) r⟩

private def conjF2 : F2 →ₐ[ℚ] F2 where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  commutes' q := by ext <;> simp

private lemma exampleCurve_isElliptic : ExampleCurve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : ExampleCurve.Δ = -175616 := by
    norm_num [ExampleCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [hΔ]
  norm_num

private lemma xP_eq_yP :
    letI : DecidableEq F2 := Classical.decEq F2
    WeierstrassCurve.Affine.Nonsingular (ExampleCurve.toAffine⁄F2) (⟨4, 1⟩ : F2) (⟨4, 8⟩ : F2) := by
  letI : DecidableEq F2 := Classical.decEq F2
  refine ⟨?_, Or.inr ?_⟩
  · simp [WeierstrassCurve.Affine.equation_iff, ExampleCurve]
    have h14 : (14 : F2) = ⟨14, 0⟩ := rfl
    rw [h14]
    ext <;> simp [pow_two, pow_three] <;> norm_num
  · simp [WeierstrassCurve.Affine.polynomialY, ExampleCurve]
    intro h
    have hre := congrArg QuadraticAlgebra.re h
    simp at hre

private lemma hT0_nonsing :
    letI : DecidableEq F2 := Classical.decEq F2
    WeierstrassCurve.Affine.Nonsingular (ExampleCurve.toAffine⁄F2) (0 : F2) (0 : F2) := by
  letI : DecidableEq F2 := Classical.decEq F2
  refine ⟨?_, Or.inl ?_⟩
  · simp [WeierstrassCurve.Affine.equation_iff, ExampleCurve]
  · simp [WeierstrassCurve.Affine.polynomialX, ExampleCurve, Polynomial.evalEval]

private lemma hQ_nonsing :
    WeierstrassCurve.Affine.Nonsingular (ExampleCurve.toAffine⁄ℚ) ((1 / 4 : ℚ)) ((15 / 8 : ℚ)) := by
  refine ⟨?_, Or.inr ?_⟩
  · simp [WeierstrassCurve.Affine.equation_iff, ExampleCurve]
    norm_num
  · simp [WeierstrassCurve.Affine.polynomialY, ExampleCurve]

private lemma sq_add_fourteen_ne_zero (x : F2) : x ^ 2 + 14 ≠ 0 := by
  intro h
  have h14 : (14 : F2) = ⟨14, 0⟩ := rfl
  rw [h14] at h
  have hre := congrArg QuadraticAlgebra.re h
  simp [pow_two] at hre
  nlinarith [sq_nonneg x.re, sq_nonneg x.im]

private lemma sq_ne_fourteen (x : F2) : x ^ 2 ≠ 14 := by
  intro h
  have h14 : (14 : F2) = ⟨14, 0⟩ := rfl
  rw [h14] at h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [pow_two] at hre him
  have hmul : x.re = 0 ∨ x.im = 0 := by
    have : x.re * x.im = 0 := by linarith
    exact mul_eq_zero.mp this
  rcases hmul with hu | hv
  · rw [hu] at hre
    have hv2 : x.im ^ 2 = (7 : ℕ) := by push_cast; linarith
    exact rat_sq_ne_of_prime_dvd (by decide : Nat.Prime 7) (dvd_refl 7) (by decide) x.im hv2
  · rw [hv] at hre
    have hu2 : x.re ^ 2 = (14 : ℕ) := by push_cast; linarith
    exact rat_sq_ne_of_prime_dvd (by decide : Nat.Prime 7) (by decide) (by decide) x.re hu2

private lemma two_smul_eq_zero_iff
    (S : Points ExampleCurve F2)
    (T0 : Points ExampleCurve F2)
    (hT0def : T0 = WeierstrassCurve.Affine.Point.some 0 0 hT0_nonsing) :
    letI : DecidableEq F2 := Classical.decEq F2
    (2 : ℕ) • S = 0 → S = 0 ∨ S = T0 := by
  letI : DecidableEq F2 := Classical.decEq F2
  intro h2S
  rw [two_smul] at h2S
  cases S with
  | zero => exact Or.inl rfl
  | some x y hxy =>
    right
    have hy : y = WeierstrassCurve.Affine.negY (ExampleCurve.toAffine⁄F2) x y := by
      by_contra hne
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hne] at h2S
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2S
    have hy0 : y = 0 := by
      simp [WeierstrassCurve.Affine.negY, ExampleCurve] at hy
      have h2y : (2 : F2) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
    have heq : y ^ 2 = x ^ 3 + 14 * x := by
      have := hxy.1
      simp [WeierstrassCurve.Affine.equation_iff, ExampleCurve] at this
      linear_combination this
    rw [hy0] at heq
    have hfac : x * (x ^ 2 + 14) = 0 := by linear_combination -heq
    have hx0 : x = 0 := (mul_eq_zero.mp hfac).resolve_right (sq_add_fourteen_ne_zero x)
    rw [hT0def]
    simp [hx0, hy0]

private lemma two_smul_ne_T0
    (S : Points ExampleCurve F2) :
    letI : DecidableEq F2 := Classical.decEq F2
    (2 : ℕ) • S ≠ WeierstrassCurve.Affine.Point.some 0 0 hT0_nonsing := by
  letI : DecidableEq F2 := Classical.decEq F2
  intro h2S
  rw [two_smul] at h2S
  cases S with
  | zero =>
    rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero] at h2S
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2S.symm
  | some x y hxy =>
    have hyne : y ≠ WeierstrassCurve.Affine.negY (ExampleCurve.toAffine⁄F2) x y := by
      intro hy
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy] at h2S
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2S.symm
    have hy0 : y ≠ 0 := by
      intro h0
      apply hyne
      simp [WeierstrassCurve.Affine.negY, ExampleCurve, h0]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne] at h2S
    have hx_add : WeierstrassCurve.Affine.addX (ExampleCurve.toAffine⁄F2) x x
        (WeierstrassCurve.Affine.slope (ExampleCurve.toAffine⁄F2) x x y y) = 0 :=
      (WeierstrassCurve.Affine.Point.some.inj h2S).1
    have hslope : WeierstrassCurve.Affine.slope (ExampleCurve.toAffine⁄F2) x x y y =
        (3 * x ^ 2 + 14) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne]
      simp [ExampleCurve]
      ring
    have haddX : WeierstrassCurve.Affine.addX (ExampleCurve.toAffine⁄F2) x x
        (WeierstrassCurve.Affine.slope (ExampleCurve.toAffine⁄F2) x x y y) =
        ((3 * x ^ 2 + 14) / (2 * y)) ^ 2 - 2 * x := by
      simp [WeierstrassCurve.Affine.addX, hslope, ExampleCurve]
      ring
    rw [haddX] at hx_add
    have h2y0 : (2 : F2) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
    have hsq : (3 * x ^ 2 + 14) ^ 2 = 8 * x * y ^ 2 := by
      have hdiv : (3 * x ^ 2 + 14) ^ 2 / (2 * y) ^ 2 = 2 * x := by
        rw [← div_pow]
        exact sub_eq_zero.mp hx_add
      have hden : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h2y0
      have hmul := (div_eq_iff hden).mp hdiv
      linear_combination hmul
    have heq : y ^ 2 = x ^ 3 + 14 * x := by
      have := hxy.1
      simp [WeierstrassCurve.Affine.equation_iff, ExampleCurve] at this
      linear_combination this
    rw [heq] at hsq
    have hsq14 : (x ^ 2 - 14) ^ 2 = 0 := by linear_combination hsq
    exact sq_ne_fourteen x (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq14))

private lemma two_pow_smul_eq_zero
    (k : ℕ) (S : Points ExampleCurve F2) :
    letI : DecidableEq F2 := Classical.decEq F2
    (2 ^ k) • S = 0 → S = 0 ∨ S = WeierstrassCurve.Affine.Point.some 0 0 hT0_nonsing := by
  letI : DecidableEq F2 := Classical.decEq F2
  induction k generalizing S with
  | zero =>
    intro h
    simp at h
    exact Or.inl h
  | succ k ih =>
    intro h
    have h' : (2 ^ k) • ((2 : ℕ) • S) = 0 := by
      rw [← mul_smul, ← pow_succ]
      exact h
    rcases ih ((2 : ℕ) • S) h' with h0 | hT
    · exact two_smul_eq_zero_iff S _ rfl h0
    · exact absurd hT (two_smul_ne_T0 S)

private lemma part2 :
    ∃ (F : Type) (fld : Field F), letI := fld
      ∃ alg : Algebra ℚ F, letI := alg
        letI : DecidableEq F := Classical.decEq F
        ExampleCurve.IsElliptic ∧ NumberField F ∧ Module.finrank ℚ F = 2 ∧
        ∃ c : Points ExampleCurve F ⧸ (lift (L := F) ExampleCurve).range,
          c ≠ 0 ∧ (2 : ℕ) • c = 0 ∧
            ∀ t : Points ExampleCurve F, IsOfFinAddOrder t → proj ExampleCurve t ≠ c := by
  refine ⟨F2, inferInstance, inferInstance, ?_⟩
  letI : DecidableEq F2 := Classical.decEq F2
  have hfinrank : Module.finrank ℚ F2 = 2 := QuadraticAlgebra.finrank_eq_two (2 : ℚ) (0 : ℚ)
  have hnf : NumberField F2 := ⟨⟩
  refine ⟨exampleCurve_isElliptic, hnf, hfinrank, ?_⟩
  let P : Points ExampleCurve F2 := WeierstrassCurve.Affine.Point.some ⟨4, 1⟩ ⟨4, 8⟩ xP_eq_yP
  let T0 : Points ExampleCurve F2 := WeierstrassCurve.Affine.Point.some 0 0 hT0_nonsing
  let Q : Points ExampleCurve ℚ := WeierstrassCurve.Affine.Point.some (1 / 4) (15 / 8) hQ_nonsing
  refine ⟨proj ExampleCurve P, ?_, ?_, ?_⟩
  · -- proj P ≠ 0
    intro h0
    have hmem : P ∈ (lift (L := F2) ExampleCurve).range :=
      (QuotientAddGroup.eq_zero_iff P).mp h0
    rcases hmem with ⟨R, hR⟩
    cases R with
    | zero =>
      rw [← WeierstrassCurve.Affine.Point.zero_def, map_zero] at hR
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hR.symm
    | some rx ry hrx =>
      rw [WeierstrassCurve.Affine.Point.map_some] at hR
      have hx := (WeierstrassCurve.Affine.Point.some.inj hR).1
      have him := congrArg QuadraticAlgebra.im hx
      simp at him
  · -- 2 • proj P = 0
    rw [← map_nsmul]
    rw [show proj ExampleCurve (2 • P) = 0 ↔ (2 • P) ∈ (lift (L := F2) ExampleCurve).range from
      QuotientAddGroup.eq_zero_iff (2 • P)]
    refine ⟨Q, ?_⟩
    rw [two_smul]
    have hyne : (⟨4, 8⟩ : F2) ≠ WeierstrassCurve.Affine.negY (ExampleCurve.toAffine⁄F2) ⟨4, 1⟩ ⟨4, 8⟩ := by
      intro h
      have hre := congrArg QuadraticAlgebra.re h
      simp [WeierstrassCurve.Affine.negY, ExampleCurve] at hre
      norm_num at hre
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne,
      WeierstrassCurve.Affine.Point.map_some]
    have hslope2P : WeierstrassCurve.Affine.slope (ExampleCurve.toAffine⁄F2)
        ⟨4, 1⟩ ⟨4, 1⟩ ⟨4, 8⟩ ⟨4, 8⟩ = (⟨1 / 2, 2⟩ : F2) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne]
      simp [ExampleCurve]
      have h3 : (3 : F2) = ⟨3, 0⟩ := rfl
      have h14 : (14 : F2) = ⟨14, 0⟩ := rfl
      rw [h3, h14]
      ext <;> simp [QuadraticAlgebra.div_def, QuadraticAlgebra.inv_def,
        QuadraticAlgebra.norm_def, pow_two] <;> norm_num
    congr 1
    · rw [hslope2P]
      have hq : Algebra.ofId ℚ F2 (1 / 4) = ⟨1 / 4, 0⟩ := rfl
      rw [hq]
      simp [WeierstrassCurve.Affine.addX, ExampleCurve]
      ext <;> simp [pow_two] <;> norm_num
    · rw [hslope2P]
      have hq : Algebra.ofId ℚ F2 (15 / 8) = ⟨15 / 8, 0⟩ := rfl
      rw [hq]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
        WeierstrassCurve.Affine.addX, ExampleCurve]
      ext <;> simp [pow_two] <;> norm_num
  · -- No torsion lift
    intro t ht hpt
    have hdiff_zero : proj ExampleCurve (P - t) = 0 := by
      rw [map_sub, hpt, sub_self]
    rcases (QuotientAddGroup.eq_zero_iff _).mp hdiff_zero with ⟨R, hR⟩
    let σ := WeierstrassCurve.Affine.Point.map (W' := ExampleCurve.toAffine) conjF2
    have hσR : σ (lift ExampleCurve R) = lift ExampleCurve R :=
      WeierstrassCurve.Affine.Point.map_baseChange (W' := ExampleCurve.toAffine) conjF2 R
    have hσ_diff : σ P - σ t = P - t := by
      rw [← map_sub, ← hR, hσR]
    have hσP_T0 : σ P + T0 = P := by
      dsimp only [σ, P, T0]
      rw [WeierstrassCurve.Affine.Point.map_some]
      have hxne : conjF2 ⟨4, 1⟩ ≠ (0 : F2) := by
        intro h
        have hre := congrArg QuadraticAlgebra.re h
        simp [conjF2] at hre
      have hslope : WeierstrassCurve.Affine.slope (ExampleCurve.toAffine⁄F2)
          (conjF2 ⟨4, 1⟩) 0 (conjF2 ⟨4, 8⟩) 0 = (⟨0, -2⟩ : F2) := by
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxne]
        ext <;> simp [conjF2, QuadraticAlgebra.div_def, QuadraticAlgebra.inv_def,
          QuadraticAlgebra.norm_def, pow_two] <;> norm_num
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
      congr 1
      · rw [hslope]
        simp [WeierstrassCurve.Affine.addX, ExampleCurve, conjF2]
        ext <;> simp [pow_two] <;> norm_num
      · rw [hslope]
        simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.addX, ExampleCurve, conjF2]
        ext <;> simp [pow_two] <;> norm_num
    have ht_diff : t - σ t = T0 := by
      have h1 : P - σ P = T0 := (eq_sub_of_add_eq' hσP_T0).symm
      calc t - σ t = P - σ P := by
            have := congrArg (fun z => z + t - σ P) hσ_diff
            abel_nf at this ⊢
            exact this
        _ = T0 := h1
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at ht
    rcases ht with ⟨n, hn, hnt⟩
    let k := n.factorization 2
    let m := n / 2 ^ k
    have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have hkm : 2 ^ k * m = n := Nat.mul_div_cancel' h2k_dvd
    have hm_odd : m % 2 = 1 := by
      have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
      omega
    let t' := m • t
    have h2k_t' : (2 ^ k) • t' = 0 := by
      dsimp only [t']
      rw [← mul_smul, hkm]
      exact hnt
    have ht'_cases : t' = 0 ∨ t' = T0 := two_pow_smul_eq_zero k t' h2k_t'
    have hσT0 : σ T0 = T0 := by
      dsimp only [σ, T0]
      rw [WeierstrassCurve.Affine.Point.map_some]
      simp [map_zero]
    have hσt' : σ t' = t' := by
      rcases ht'_cases with h0 | hT
      · rw [h0, map_zero]
      · rw [hT, hσT0]
    have h2T0 : (2 : ℕ) • T0 = 0 := by
      rw [two_smul]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by simp [WeierstrassCurve.Affine.negY, ExampleCurve])
    have hmT0 : m • T0 = T0 := by
      have hm_eq : m = (m / 2) * 2 + 1 := by omega
      rw [hm_eq, add_smul, mul_smul, h2T0, smul_zero, zero_add, one_smul]
    have hcontra : T0 = 0 := by
      calc T0 = m • T0 := hmT0.symm
        _ = m • (t - σ t) := by rw [ht_diff]
        _ = m • t - m • σ t := smul_sub m t (σ t)
        _ = t' - σ t' := by rw [← map_nsmul]
        _ = 0 := by rw [hσt', sub_self]
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hcontra

end Part2

end OMA.P_mo_397717

theorem OMA.solution : type_of% @OMA.S_mo_397717.main := by
  refine ⟨?_, OMA.P_mo_397717.part2⟩
  intro K L _ _ _ _ _ _ _ W _
  exact ⟨OMA.P_mo_397717.part1a K L W, OMA.P_mo_397717.part1b K L W⟩
