import OMAStatements.S_mo_258954
import Mathlib

open Polynomial NumberField InfinitePlace ComplexEmbedding Complex ComplexConjugate

namespace MO258954

noncomputable def fZ : ℤ[X] := X ^ 4 - C 2 * X ^ 2 + C 2

theorem fZ_monic : fZ.Monic := by unfold fZ; monicity!

theorem fZ_natDegree : fZ.natDegree = 4 := by unfold fZ; compute_degree!

theorem fZ_irreducible : Irreducible fZ := by
  have hprime : (Ideal.span ({2} : Set ℤ)).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num)]; exact Int.prime_two
  apply irreducible_of_eisenstein_criterion hprime
  · rw [fZ_monic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [degree_eq_natDegree fZ_monic.ne_zero, fZ_natDegree] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [fZ, coeff_X_pow]
  · rw [degree_eq_natDegree fZ_monic.ne_zero, fZ_natDegree]; norm_num
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [fZ, coeff_X_pow]
  · exact fZ_monic.isPrimitive

noncomputable def f : ℚ[X] := X ^ 4 - C 2 * X ^ 2 + C 2

theorem f_eq : f = fZ.map (Int.castRingHom ℚ) := by
  rw [f, fZ]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp only [map_ofNat]

theorem f_irreducible : Irreducible f := by
  rw [f_eq]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive).mp
    fZ_irreducible

instance f_fact : Fact (Irreducible f) := ⟨f_irreducible⟩

abbrev K : Type := AdjoinRoot f

noncomputable def α : K := AdjoinRoot.root f

theorem eval₂_f {A : Type*} [CommRing A] (i : ℚ →+* A) (x : A) :
    f.eval₂ i x = x ^ 4 - 2 * x ^ 2 + 2 := by
  simp only [f, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_ofNat]

theorem α_rel : α ^ 4 - 2 * α ^ 2 + 2 = 0 := by
  rw [← eval₂_f (AdjoinRoot.of f)]
  exact AdjoinRoot.eval₂_root f

theorem α_integral : IsIntegral ℤ α := by
  refine ⟨fZ, fZ_monic, ?_⟩
  have h := α_rel
  simp only [fZ, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  simp only [map_ofNat]
  exact h

noncomputable def αO : 𝓞 K := ⟨α, α_integral⟩

theorem αO_rel : αO ^ 4 - 2 * αO ^ 2 + 2 = 0 := by
  apply RingOfIntegers.coe_injective
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero]
  exact α_rel

noncomputable def ε0 : (𝓞 K)ˣ where
  val := αO - 1
  inv := -(αO + 1) * (αO ^ 2 - 1)
  val_inv := by linear_combination (-1 : 𝓞 K) * αO_rel
  inv_val := by linear_combination (-1 : 𝓞 K) * αO_rel

theorem ε0_coe : algebraMap (𝓞 K) K (ε0 : 𝓞 K) = α - 1 := by
  change algebraMap (𝓞 K) K (αO - 1) = α - 1
  rw [map_sub, map_one]
  rfl

theorem α_sub_one_ne_zero : α - 1 ≠ 0 := by
  intro h
  have h1 : α = 1 := by linear_combination h
  have h2 := α_rel
  rw [h1] at h2
  norm_num at h2

theorem root_cases {β z : ℂ} (hβ : β ^ 2 = 1 + I) (hz : z ^ 4 - 2 * z ^ 2 + 2 = 0) :
    z = β ∨ z = -β ∨ z = conj β ∨ z = -conj β := by
  have h1 : (z ^ 2 - 1) ^ 2 = I ^ 2 := by rw [I_sq]; linear_combination hz
  have h2 : (z ^ 2 - 1 - I) * (z ^ 2 - 1 + I) = 0 := by linear_combination h1
  have hc : (conj β) ^ 2 = 1 - I := by
    rw [← map_pow, hβ]; simp [sub_eq_add_neg]
  rcases mul_eq_zero.mp h2 with h | h
  · have h3 : (z - β) * (z + β) = 0 := by linear_combination h - hβ
    rcases mul_eq_zero.mp h3 with h4 | h4
    · left; linear_combination h4
    · right; left; linear_combination h4
  · have h3 : (z - conj β) * (z + conj β) = 0 := by linear_combination h - hc
    rcases mul_eq_zero.mp h3 with h4 | h4
    · right; right; left; linear_combination h4
    · right; right; right; linear_combination h4

theorem conj_sq_ne {β : ℂ} (hβ : β ^ 2 = 1 + I) : (conj β) ^ 2 ≠ β ^ 2 := by
  intro h
  rw [← map_pow, hβ] at h
  have h2 := congrArg Complex.im h
  simp at h2
  norm_num at h2

theorem β_ne_zero {β : ℂ} (hβ : β ^ 2 = 1 + I) : β ≠ 0 := by
  rintro rfl
  have h2 := congrArg Complex.im hβ
  simp at h2

theorem β_ne_neg {β : ℂ} (hβ : β ^ 2 = 1 + I) : β ≠ -β := by
  intro h
  apply β_ne_zero hβ
  have : (2 : ℂ) * β = 0 := by linear_combination h
  simpa using this

theorem conj_ne_self {β : ℂ} (hβ : β ^ 2 = 1 + I) : conj β ≠ β := by
  intro h
  apply conj_sq_ne hβ
  rw [h]

theorem conj_ne_neg {β : ℂ} (hβ : β ^ 2 = 1 + I) : conj β ≠ -β := by
  intro h
  apply conj_sq_ne hβ
  rw [h]; ring

theorem norm_β_sub_one_ne_one {β : ℂ} (hβ : β ^ 2 = 1 + I) : ‖β - 1‖ ≠ 1 := by
  intro h
  have hre := congrArg Complex.re hβ
  have him := congrArg Complex.im hβ
  have hn : Complex.normSq (β - 1) = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  rw [Complex.normSq_apply] at hn
  simp [pow_two] at hre him hn
  set a := β.re
  set b := β.im
  have e1 : 2 * a ^ 2 = 2 * a + 1 := by linear_combination hre + hn
  have e2 : 2 * b ^ 2 = 2 * a - 1 := by linear_combination hn - hre
  have e3 : 4 * a ^ 2 * b ^ 2 = 1 := by linear_combination (2 * a * b + 1) * him
  have e4 : 4 * a ^ 2 = 2 := by
    have : (2 * a + 1) * (2 * a - 1) = 1 := by rw [← e1, ← e2]; linear_combination e3
    linear_combination this
  have e5 : a = 0 := by linear_combination (-1 / 2 : ℝ) * e1 + (1 / 4 : ℝ) * e4
  rw [e5] at e4
  norm_num at e4

theorem angle_core {x y : ℂ} (hxy : x * y = -I) :
    (4 : ℤ) • ((arg x : Real.Angle) + (arg y : Real.Angle)) = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at hxy
  have hy : y ≠ 0 := by rintro rfl; simp at hxy
  rw [← Complex.arg_mul_coe_angle hx hy, hxy, Complex.arg_neg_I, ← Real.Angle.coe_zsmul,
    Real.Angle.coe_eq_zero_iff]
  refine ⟨-1, ?_⟩
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem rel_exists {β : ℂ} (u1 u2 : ℂ) (h : (β - 1) * (-β - 1) = -I)
    (hu1 : u1 = β - 1 ∨ u1 = conj (β - 1)) (hu2 : u2 = -β - 1 ∨ u2 = conj (-β - 1)) :
    ∃ (n1 n2 m : ℤ), n1 ≠ 0 ∧
      2 * Real.pi * m - ((n1 : ℝ) * arg u1 + (n2 : ℝ) * arg u2) = 0 := by
  obtain ⟨n1, hn1, e1⟩ : ∃ n1 : ℤ, n1 ≠ 0 ∧
      n1 • (arg u1 : Real.Angle) = (4 : ℤ) • (arg (β - 1) : Real.Angle) := by
    rcases hu1 with rfl | rfl
    · exact ⟨4, by norm_num, rfl⟩
    · refine ⟨-4, by norm_num, ?_⟩
      rw [Complex.arg_conj_coe_angle]; simp
  obtain ⟨n2, e2⟩ : ∃ n2 : ℤ,
      n2 • (arg u2 : Real.Angle) = (4 : ℤ) • (arg (-β - 1) : Real.Angle) := by
    rcases hu2 with rfl | rfl
    · exact ⟨4, rfl⟩
    · refine ⟨-4, ?_⟩
      rw [Complex.arg_conj_coe_angle]; simp
  have key : (((n1 : ℝ) * arg u1 + (n2 : ℝ) * arg u2 : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_add, Real.Angle.intCast_mul_eq_zsmul, Real.Angle.intCast_mul_eq_zsmul,
      e1, e2, ← smul_add]
    exact angle_core h
  obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.mp key
  refine ⟨n1, n2, m, hn1, ?_⟩
  rw [← hm]
  simp only [zsmul_eq_mul]
  ring

theorem arg_div_norm {z : ℂ} (hz : z ≠ 0) : arg (z / ((‖z‖ : ℝ) : ℂ)) = arg z := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.arg_mul_real (inv_pos.mpr (norm_pos_iff.mpr hz))]

theorem prod_eq {β : ℂ} (hβ : β ^ 2 = 1 + I) : (β - 1) * (-β - 1) = -I := by
  linear_combination (-1 : ℂ) * hβ


noncomputable def βc : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (1 + I : ℂ) (n := 2) (by norm_num))

theorem βc_sq : βc ^ 2 = 1 + I :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (1 + I : ℂ) (n := 2) (by norm_num))

theorem root_of_sq {z : ℂ} (h : z ^ 2 = 1 + I) : z ^ 4 - 2 * z ^ 2 + 2 = 0 := by
  linear_combination (z ^ 2 - 1 + I) * h + Complex.I_sq

theorem emb_root (φ : K →+* ℂ) : (φ α) ^ 4 - 2 * (φ α) ^ 2 + 2 = 0 := by
  have h := congrArg φ α_rel
  simpa [map_ofNat] using h

noncomputable def emb (z : ℂ) (hz : z ^ 4 - 2 * z ^ 2 + 2 = 0) : K →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) z (by rw [eval₂_f]; exact hz)

theorem emb_α (z : ℂ) (hz : z ^ 4 - 2 * z ^ 2 + 2 = 0) : emb z hz α = z :=
  AdjoinRoot.lift_root _

theorem emb_ext {φ ψ : K →+* ℂ} (h : φ α = ψ α) : φ = ψ := by
  have h2 : φ.toRatAlgHom = ψ.toRatAlgHom := AdjoinRoot.algHom_ext h
  exact RingHom.ext fun x => DFunLike.congr_fun h2 x

noncomputable def φ₁ : K →+* ℂ := emb βc (root_of_sq βc_sq)

noncomputable def φ₂ : K →+* ℂ := emb (-βc) (root_of_sq (by rw [neg_sq]; exact βc_sq))

theorem φ₁_α : φ₁ α = βc := emb_α _ _

theorem φ₂_α : φ₂ α = -βc := emb_α _ _

theorem place_cases (w : InfinitePlace K) : w = mk φ₁ ∨ w = mk φ₂ := by
  rcases root_cases βc_sq (emb_root w.embedding) with h | h | h | h
  · have e : w.embedding = φ₁ := emb_ext (by rw [h, φ₁_α])
    exact Or.inl (by rw [← mk_embedding w, e])
  · have e : w.embedding = φ₂ := emb_ext (by rw [h, φ₂_α])
    exact Or.inr (by rw [← mk_embedding w, e])
  · have e : w.embedding = conjugate φ₁ := emb_ext (by rw [h, conjugate_coe_eq, φ₁_α])
    exact Or.inl (by rw [← mk_embedding w, e, mk_conjugate_eq])
  · have e : w.embedding = conjugate φ₂ :=
      emb_ext (by rw [h, conjugate_coe_eq, φ₂_α, map_neg])
    exact Or.inr (by rw [← mk_embedding w, e, mk_conjugate_eq])

theorem places_ne : (mk φ₁ : InfinitePlace K) ≠ mk φ₂ := by
  rw [Ne, mk_eq_iff]
  rintro (h | h)
  · have h2 := congrArg (fun φ : K →+* ℂ => φ α) h
    simp only [φ₁_α, φ₂_α] at h2
    exact β_ne_neg βc_sq h2
  · have h2 := congrArg (fun φ : K →+* ℂ => φ α) h
    simp only [conjugate_coe_eq, φ₁_α, φ₂_α] at h2
    exact conj_ne_neg βc_sq h2

theorem φ₁_not_real : ¬ ComplexEmbedding.IsReal φ₁ := by
  rw [ComplexEmbedding.isReal_iff]
  intro h
  have h2 := congrArg (fun φ : K →+* ℂ => φ α) h
  simp only [conjugate_coe_eq, φ₁_α] at h2
  exact conj_ne_self βc_sq h2

theorem φ₂_not_real : ¬ ComplexEmbedding.IsReal φ₂ := by
  rw [ComplexEmbedding.isReal_iff]
  intro h
  have h2 := congrArg (fun φ : K →+* ℂ => φ α) h
  simp only [conjugate_coe_eq, φ₂_α, map_neg, neg_inj] at h2
  exact conj_ne_self βc_sq h2

theorem w₁_complex : (mk φ₁ : InfinitePlace K).IsComplex := isComplex_mk_iff.mpr φ₁_not_real

theorem w₂_complex : (mk φ₂ : InfinitePlace K).IsComplex := isComplex_mk_iff.mpr φ₂_not_real

theorem sum_complex_places [Fintype {w : InfinitePlace K // w.IsComplex}]
    (g : {w : InfinitePlace K // w.IsComplex} → ℝ) :
    ∑ w, g w = g ⟨mk φ₁, w₁_complex⟩ + g ⟨mk φ₂, w₂_complex⟩ := by
  classical
  have huniv : (Finset.univ : Finset {w : InfinitePlace K // w.IsComplex}) =
      {⟨mk φ₁, w₁_complex⟩, ⟨mk φ₂, w₂_complex⟩} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases place_cases w.1 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  rw [huniv, Finset.sum_pair]
  intro h
  exact places_ne (congrArg Subtype.val h)

theorem card_places : Fintype.card (InfinitePlace K) = 2 := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_two]
  refine ⟨mk φ₁, mk φ₂, places_ne, ?_⟩
  ext w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact place_cases w

theorem rank_eq : Units.rank K = 1 := by
  rw [Units.rank, card_places]

theorem ε0_zpow {k : ℤ} (h : ε0 ^ k = 1) : k = 0 := by
  let ψ : (𝓞 K)ˣ →* ℂˣ := Units.map (φ₁.comp (algebraMap (𝓞 K) K)).toMonoidHom
  have h1 : (ψ ε0) ^ k = 1 := by rw [← map_zpow, h, map_one]
  have h2 : ((ψ ε0 : ℂˣ) : ℂ) = βc - 1 := by
    show φ₁ (algebraMap (𝓞 K) K (ε0 : 𝓞 K)) = βc - 1
    rw [ε0_coe, map_sub, map_one, φ₁_α]
  have h3 : (βc - 1) ^ k = 1 := by
    rw [← h2, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
  have h4 : ‖βc - 1‖ ^ k = 1 := by rw [← norm_zpow, h3, norm_one]
  exact (zpow_eq_one_iff_right₀ (norm_nonneg _) (norm_β_sub_one_ne_one βc_sq)).mp h4

theorem indep_aux (n : ℕ) (hn : n = 1) (a : Fin n → ℤ) (h : ∏ j, ε0 ^ a j = 1) : a = 0 := by
  subst hn
  rw [Fin.prod_univ_one] at h
  funext j
  rw [Subsingleton.elim j 0]
  exact ε0_zpow h

theorem σ_val₁ (τ : K →+* ℂ) (h : InfinitePlace.mk τ = mk φ₁) :
    τ (α - 1) = βc - 1 ∨ τ (α - 1) = conj (βc - 1) := by
  rcases mk_eq_iff.mp h with h | h
  · left; rw [h, map_sub, map_one, φ₁_α]
  · right
    have h2 : τ (α - 1) = conj (φ₁ (α - 1)) := by
      rw [← h, conjugate_coe_eq, Complex.conj_conj]
    rw [h2, map_sub φ₁, map_one, φ₁_α]

theorem σ_val₂ (τ : K →+* ℂ) (h : InfinitePlace.mk τ = mk φ₂) :
    τ (α - 1) = -βc - 1 ∨ τ (α - 1) = conj (-βc - 1) := by
  rcases mk_eq_iff.mp h with h | h
  · left; rw [h, map_sub, map_one, φ₂_α]
  · right
    have h2 : τ (α - 1) = conj (φ₂ (α - 1)) := by
      rw [← h, conjugate_coe_eq, Complex.conj_conj]
    rw [h2, map_sub φ₂, map_one, φ₂_α]

theorem normSq_root {z : ℂ} (hz : z ^ 4 - 2 * z ^ 2 + 2 = 0) :
    Complex.normSq z = Real.sqrt 2 := by
  have hb : Complex.normSq βc = Real.sqrt 2 := by
    have h2 : Complex.normSq βc ^ 2 = 2 := by
      rw [← map_pow, βc_sq, Complex.normSq_apply]
      simp
      norm_num
    rw [← h2, Real.sqrt_sq (Complex.normSq_nonneg _)]
  rcases root_cases βc_sq hz with h | h | h | h
  · rw [h, hb]
  · rw [h, Complex.normSq_neg, hb]
  · rw [h, Complex.normSq_conj, hb]
  · rw [h, Complex.normSq_neg, Complex.normSq_conj, hb]

theorem notCM : ¬ IsCMField K := by
  intro hCM
  have := hCM
  have ht : ∀ φ : K →+* ℂ,
      φ (α * IsCMField.complexConj K α) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    intro φ
    rw [map_mul, IsCMField.complexEmbedding_complexConj, Complex.mul_conj,
      normSq_root (emb_root φ)]
  have htr := trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ
    (x := α * IsCMField.complexConj K α)
  have hsum : ∀ σ : K →ₐ[ℚ] ℂ,
      σ (α * IsCMField.complexConj K α) = ((Real.sqrt 2 : ℝ) : ℂ) := fun σ => ht σ.toRingHom
  simp only [hsum, Finset.sum_const, nsmul_eq_mul, eq_ratCast] at htr
  have hpos : 0 < (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card :=
    Finset.card_pos.mpr ⟨φ₁.toRatAlgHom, Finset.mem_univ _⟩
  apply irrational_sqrt_two
  refine ⟨Algebra.trace ℚ K (α * IsCMField.complexConj K α) /
    (Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card, ?_⟩
  have h3 : ((Algebra.trace ℚ K (α * IsCMField.complexConj K α) : ℚ) : ℝ) =
      ((Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card : ℝ) * Real.sqrt 2 := by
    exact_mod_cast htr
  have hne : (((Finset.univ : Finset (K →ₐ[ℚ] ℂ)).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  push_cast
  rw [h3]
  field_simp

end MO258954

open MO258954

theorem OMA.solution : type_of% @OMA.S_mo_258954.main := by
  classical
  refine ⟨K, inferInstance, inferInstance, notCM, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨mk φ₁, w₁_complex⟩⟩
  · rw [rank_eq]
  · refine ⟨fun _ => ε0, ?_, ?_⟩
    · intro a ha
      exact indep_aux _ rank_eq a ha
    · intro σ hσ
      have hba : (⟨mk φ₂, w₂_complex⟩ : {w : InfinitePlace K // w.IsComplex}) ≠
          ⟨mk φ₁, w₁_complex⟩ := fun h => places_ne (congrArg Subtype.val h).symm
      obtain ⟨n1, n2, m, hn1, hrel⟩ := rel_exists
        (σ ⟨mk φ₁, w₁_complex⟩ (α - 1)) (σ ⟨mk φ₂, w₂_complex⟩ (α - 1)) (prod_eq βc_sq)
        (σ_val₁ _ (hσ ⟨mk φ₁, w₁_complex⟩)) (σ_val₂ _ (hσ ⟨mk φ₂, w₂_complex⟩))
      refine ⟨fun _ => m, fun w => if w = ⟨mk φ₁, w₁_complex⟩ then n1 else n2, Or.inr ?_,
        fun j => ?_⟩
      · intro h0
        apply hn1
        have h1 := congrFun h0 ⟨mk φ₁, w₁_complex⟩
        simpa using h1
      · rw [sum_complex_places]
        simp only [if_neg hba]
        have e : ((ε0 : 𝓞 K) : K) = α - 1 := ε0_coe
        rw [e, arg_div_norm ((_root_.map_ne_zero _).mpr α_sub_one_ne_zero),
          arg_div_norm ((_root_.map_ne_zero _).mpr α_sub_one_ne_zero)]
        exact hrel
