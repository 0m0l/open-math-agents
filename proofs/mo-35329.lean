import OMAStatements.S_mo_35329

-- Credit: @mjkang-estrella

open scoped InnerProductSpace
open ContinuousLinearMap
open OMA.S_mo_35329

noncomputable section
namespace SymmetricHaagerup

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private abbrev Pair (H K : Type*) := WithLp 2 (H × K)

private def joinMaps {σ : ℂ →+* ℂ} (f : E →SL[σ] H) (g : E →SL[σ] K) :
    E →SL[σ] Pair H K where
  toFun x := WithLp.toLp 2 (f x, g x)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' c x := by rw [map_smulₛₗ, map_smulₛₗ]; rfl
  cont := by fun_prop

omit [CompleteSpace H] in
private theorem product_apply (X Y : H →L[ℂ] H) (x : H) : (X * Y) x = X (Y x) := rfl

private theorem sqrt_pair (B : H →L[ℂ] H) (hB : 0 ≤ B) (x y : H) :
    ⟪CFC.sqrt B x, CFC.sqrt B y⟫_ℂ = ⟪x, B y⟫_ℂ := by
  rw [← adjoint_inner_right, (CFC.sqrt_nonneg B).isSelfAdjoint.adjoint_eq, ← product_apply,
    CFC.sqrt_mul_sqrt_self B hB]

private theorem abs_norm (C : H →L[ℂ] H) (x : H) : ‖CFC.abs C x‖ = ‖C x‖ := by
  simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  rw [← adjoint_inner_right, (CFC.abs_nonneg C).isSelfAdjoint.adjoint_eq, ← product_apply,
    CFC.abs_mul_abs, product_apply, star_eq_adjoint, adjoint_inner_right]

-- Write C as the difference of its positive and negative parts. Pair the
-- two square roots with opposite signs on the second component. The sum
-- of their squared norms is the quadratic form of |C|.
private theorem split_operator (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) :
    ∃ L R : H →L[ℂ] Pair H H,
      (∀ x y, ⟪L x, R y⟫_ℂ = ⟪x, C y⟫_ℂ) ∧
      (∀ x, ‖L x‖ ^ 2 ≤ ‖x‖ * ‖C x‖) ∧
      (∀ y, ‖R y‖ ^ 2 ≤ ‖y‖ * ‖C y‖) := by
  let A := CFC.sqrt C⁺
  let B := CFC.sqrt C⁻
  have hp := sqrt_pair C⁺ (CFC.posPart_nonneg C)
  have hn := sqrt_pair C⁻ (CFC.negPart_nonneg C)
  have hL (x : H) : ‖joinMaps A B x‖ ^ 2 ≤ ‖x‖ * ‖C x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← abs_norm C x]
    change RCLike.re (⟪A x, A x⟫_ℂ + ⟪B x, B x⟫_ℂ) ≤ _
    rw [hp, hn, ← inner_add_right, ← add_apply, CFC.posPart_add_negPart C hC]
    exact re_inner_le_norm _ _
  refine ⟨joinMaps A B, joinMaps A (-B), fun x y => ?_, hL, fun y => ?_⟩
  · change ⟪A x, A y⟫_ℂ + ⟪B x, -(B y)⟫_ℂ = _
    rw [inner_neg_right, hp, hn, ← sub_eq_add_neg, ← inner_sub_right, ← sub_apply,
      CFC.posPart_sub_negPart C hC]
  · have h := hL y
    rw [WithLp.prod_norm_sq_eq_of_L2] at h ⊢
    change ‖A y‖ ^ 2 + ‖-(B y)‖ ^ 2 ≤ _
    rwa [norm_neg]

private def coord : Pair H K →L[ℂ] Pair H K :=
  joinMaps (WithLp.fstL 2 ℂ H K) (0 : Pair H K →L[ℂ] K)

omit [CompleteSpace H] [CompleteSpace K] in
private theorem coord_inner (x y : Pair H K) :
    ⟪x, coord y⟫_ℂ = ⟪x.fst, y.fst⟫_ℂ := by
  change ⟪x.fst, y.fst⟫_ℂ + ⟪x.snd, (0 : K)⟫_ℂ = _
  rw [inner_zero_right, add_zero]

private theorem coord_sa : IsSelfAdjoint (coord : Pair H K →L[ℂ] Pair H K) := by
  rw [IsSelfAdjoint, star_eq_adjoint, eq_comm, eq_adjoint_iff]
  intro x y
  rw [coord_inner, ← inner_conj_symm, coord_inner, inner_conj_symm]

-- For complementary projections P,Q and x in ran(P), project the first
-- coordinate of x across the decomposition. Its norm is bounded by the
-- product of the two coordinate norms divided by the norm of x.
private theorem cross_le (P Q : Pair H K →L[ℂ] Pair H K)
    (hP : IsSelfAdjoint P) (hE : ∀ z, ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2)
    (x : Pair H K) (hx : P x = x) :
    ‖x‖ * ‖Q (coord x)‖ ≤ ‖x.fst‖ * ‖x.snd‖ := by
  have h := re_inner_le_norm (𝕜 := ℂ) x (P (coord x))
  rw [← hP.adjoint_eq, adjoint_inner_right, hP.adjoint_eq, hx, coord_inner,
    inner_self_eq_norm_sq] at h
  have h3 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at h3
  have hj := hE (coord x)
  rw [show ‖coord x‖ = _ from WithLp.norm_toLp_fst 2 H K x.fst] at hj
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
    show ‖Q (coord x)‖ ^ 2 = ‖x.fst‖ ^ 2 - ‖P (coord x)‖ ^ 2 by linarith]
  nlinarith [h3]

private abbrev Joint (H K : Type*) := Pair (Pair H K) (Pair H K)

-- The two equal factorizations give orthogonal subspaces containing
-- (U₀,U₁) and (V₀,-V₁). The off-diagonal part of the first coordinate
-- projection retains the pairing and satisfies the cross estimate on both.
private theorem interpolate
    (U₀ : E →L⋆[ℂ] H) (U₁ : E →L⋆[ℂ] K)
    (V₀ : E →L[ℂ] H) (V₁ : E →L[ℂ] K)
    (h : ∀ f g, ⟪U₀ f, V₀ g⟫_ℂ = ⟪U₁ f, V₁ g⟫_ℂ) :
    ∃ (X : E →L⋆[ℂ] Joint H K) (Y : E →L[ℂ] Joint H K),
      (∀ f g, ⟪X f, Y g⟫_ℂ = ⟪U₀ f, V₀ g⟫_ℂ) ∧
      (∀ f, ‖X f‖ ^ 2 ≤ ‖U₀ f‖ * ‖U₁ f‖) ∧
      (∀ g, ‖Y g‖ ^ 2 ≤ ‖V₀ g‖ * ‖V₁ g‖) := by
  let U := joinMaps U₀ U₁
  let V := joinMaps V₀ (-V₁)
  let S := U.rangeᗮ
  have : CompleteSpace S := U.range.isClosed_orthogonal.completeSpace_coe
  have : S.HasOrthogonalProjection := .ofCompleteSpace _
  let P := S.starProjection
  let Q := Sᗮ.starProjection
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection S
  have hQ : IsSelfAdjoint Q := isSelfAdjoint_starProjection _
  have hE (z) : ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 := S.norm_sq_eq_add_norm_sq_starProjection z
  have hV (g) : V g ∈ S := (U.range.mem_orthogonal _).2 <| by
    rintro _ ⟨f, rfl⟩
    change ⟪U₀ f, V₀ g⟫_ℂ + ⟪U₁ f, -(V₁ g)⟫_ℂ = 0
    rw [inner_neg_right, h, add_neg_cancel]
  have hQU (f) : Q (U f) = U f :=
    Submodule.starProjection_eq_self_iff.2 (U.range.le_orthogonal_orthogonal ⟨f, rfl⟩)
  have hPU (f) : P (U f) = 0 :=
    sub_eq_self.1 ((Submodule.starProjection_orthogonal_val _).symm.trans (hQU f))
  have hPV (g) : P (V g) = V g := Submodule.starProjection_eq_self_iff.2 (hV g)
  have hQV (g) : Q (V g) = 0 := Submodule.starProjection_orthogonal_apply_eq_zero (hV g)
  let C := P * coord * Q + Q * coord * P
  have hC : IsSelfAdjoint C := by
    simp only [C, IsSelfAdjoint, star_add, star_mul, hP.star_eq, hQ.star_eq, coord_sa.star_eq,
      mul_assoc, add_comm]
  obtain ⟨L, R, hp, hL, hR⟩ := split_operator C hC
  refine ⟨L.comp U, R.comp V, fun f g => ?_, fun f => (hL (U f)).trans ?_,
    fun g => (hR (V g)).trans ?_⟩ <;>
    simp only [comp_apply, hp, C, add_apply, product_apply, hPU, hQU, hPV, hQV, map_zero,
      add_zero, zero_add]
  · rw [← hQ.adjoint_eq, adjoint_inner_right, hQU, coord_inner]
    rfl
  · exact cross_le Q P hQ (fun z => by rw [add_comm, ← hE]) _ (hQU f)
  · exact (cross_le P Q hP hE _ (hPV g)).trans_eq (by rw [← norm_neg (V₁ g)]; rfl)

private theorem balanced_basis (U₀ : E →L⋆[ℂ] H) (U₁ : E →L⋆[ℂ] K)
    (V₀ : E →L[ℂ] H) (V₁ : E →L[ℂ] K)
    (h : ∀ f g, ⟪U₀ f, V₀ g⟫_ℂ = ⟪U₁ f, V₁ g⟫_ℂ) :
    ∃ (ι : Type (max v w)) (X Y : ι → E →L[ℂ] ℂ),
      (∀ f g, HasSum (fun i => X i f * Y i g) ⟪U₀ f, V₀ g⟫_ℂ) ∧
      (∀ (f : E) (F : Finset ι), ∑ i ∈ F, ‖X i f‖ ^ 2 ≤ ‖U₀ f‖ * ‖U₁ f‖) ∧
      (∀ (g : E) (F : Finset ι), ∑ i ∈ F, ‖Y i g‖ ^ 2 ≤ ‖V₀ g‖ * ‖V₁ g‖) := by
  obtain ⟨U, V, h', hU, hV⟩ := interpolate U₀ U₁ V₀ V₁ h
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ (Joint H K)
  refine ⟨s, fun i => ((innerSL ℂ).flip (b i)).comp U, fun i => (innerSL ℂ (b i)).comp V,
    fun f g => h' f g ▸ b.hasSum_inner_mul_inner (U f) (V g), fun f F => ?_,
    fun g F => (b.orthonormal.sum_inner_products_le (V g)).trans (hV g)⟩
  change ∑ i ∈ F, ‖⟪U f, b i⟫_ℂ‖ ^ 2 ≤ _
  simp only [norm_inner_symm (U f)]
  exact (b.orthonormal.sum_inner_products_le (U f)).trans (hU f)

end SymmetricHaagerup

open scoped lp ComplexConjugate
namespace SymmetricHaagerup

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : H → H → E} {C : ℝ} {ι : Type w} {x : ι → Factor E}

omit [InnerProductSpace ℂ H] in
private theorem norming_flip (hπ : normsDual π) : normsDual (flip π) :=
  fun a c hc h => hπ a c hc fun v u hv hu => h u v hu hv

private theorem coeff_map (hπ : normsDual π) (hC : 0 ≤ C) (hx : row π x C)
    (σ : ℂ →+* ℂ) (hσ : ∀ a : ℂ, ‖σ a‖ = ‖a‖) :
    ∃ X : E →SL[σ] ℓ²(ι, ℂ), (∀ f i, X f i = σ (x i f)) ∧
      ∀ f, HasSum (fun i => ‖x i f‖ ^ 2) (‖X f‖ ^ 2) := by
  -- Pass from unit vector coefficients to arbitrary f in the predual by
  -- testing the single element ∑ᵢ conj(f(xᵢ)) xᵢ in the dual.
  have hd (f : E) (F : Finset ι) : ∑ i ∈ F, ‖x i f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
    let r := ∑ i ∈ F, ‖x i f‖ ^ 2
    have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let a : Factor E := ∑ i ∈ F, conj (x i f) • x i
    have hnorm : ‖a‖ ≤ √(r * C) := hπ a _ (Real.sqrt_nonneg _) fun v u hv hu => by
      rw [show a = _ from rfl, sum_apply]
      refine (norm_sum_le _ _).trans ?_
      simp only [smul_apply, smul_eq_mul, norm_mul, RCLike.norm_conj]
      have h1 : ∑ i ∈ F, ‖x i (π v u)‖ ^ 2 ≤ C := by
        simpa using hx (fun _ : Fin 1 => u) ⟨fun _ => hu, fun i j h => (h (Subsingleton.elim i j)).elim⟩ v hv F
      exact Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq F _ _).trans
        (mul_le_mul_of_nonneg_left h1 hr))
    have haf : a f = r := by
      simp only [a, r, sum_apply, smul_apply, smul_eq_mul, RCLike.conj_mul, Complex.ofReal_sum,
        Complex.ofReal_pow]
      rfl
    have h := a.le_of_opNorm_le hnorm f
    rw [haf, Complex.norm_of_nonneg hr] at h
    have hs := pow_le_pow_left₀ hr h 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hr hC)] at hs
    show r ≤ _
    nlinarith [mul_nonneg hC (sq_nonneg ‖f‖)]
  have hmem (f : E) : Memℓp (fun i => σ (x i f)) 2 :=
    memℓp_gen (by simpa [hσ] using summable_of_sum_le (fun _ => sq_nonneg _) (hd f))
  let X : E →ₛₗ[σ] ℓ²(ι, ℂ) :=
    { toFun := fun f => ⟨_, hmem f⟩
      map_add' := fun f g => lp.ext <| funext fun i =>
        show σ (x i (f + g)) = σ (x i f) + σ (x i g) by rw [map_add, map_add]
      map_smul' := fun c f => lp.ext <| funext fun i =>
        show σ (x i (c • f)) = σ c * σ (x i f) by rw [map_smul, smul_eq_mul, map_mul] }
  have happ (f : E) (i : ι) : X f i = σ (x i f) := rfl
  have hsum (f : E) : HasSum (fun i => ‖x i f‖ ^ 2) (‖X f‖ ^ 2) := by
    simpa [happ, hσ] using lp.hasSum_norm (by norm_num) (X f)
  refine ⟨X.mkContinuous (√C) fun f => le_of_sq_le_sq ?_ (by positivity), happ, hsum⟩
  rw [mul_pow, Real.sq_sqrt hC]
  exact hasSum_le_of_sum_le (hsum f) (hd f)

private def controls (π : H → H → E) (A : E → ℝ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} (u : Fin m → H), Orthonormal ℂ u → ∀ v, ‖v‖ = 1 →
    ∑ j, A (π v (u j)) ^ 2 ≤ C

private theorem row_controls {A : E → ℝ} (hx : row π x C)
    (hs : ∀ f, HasSum (fun i => ‖x i f‖ ^ 2) (A f ^ 2)) : controls π A C :=
  fun u hu v hv => hasSum_le_of_sum_le (hasSum_sum fun j _ => hs (π v (u j)))
    fun F => Finset.sum_comm.trans_le (hx u hu v hv F)

-- Apply Cauchy-Schwarz on the rectangle. Weight each endpoint along
-- the direction in which the opposite endpoint has a uniform square sum.
private theorem weighted {A B : E → ℝ} {a : ι → Factor E}
    (hA : controls π A C) (hB : controls (flip π) B C)
    (ha : ∀ f (F : Finset ι), ∑ i ∈ F, ‖a i f‖ ^ 2 ≤ A f * B f) :
    symmetric π a C := by
  intro m n u v hu hv s t F
  have hp : ∑ j, ∑ k, t k ^ 2 * A (π (v k) (u j)) ^ 2 ≤ (∑ k, t k ^ 2) * C := by
    rw [Finset.sum_comm, Finset.sum_mul]
    gcongr with k
    rw [← Finset.mul_sum]
    gcongr
    exact hA u hu _ (hv.1 k)
  have hq : ∑ j, ∑ k, s j ^ 2 * B (π (v k) (u j)) ^ 2 ≤ (∑ j, s j ^ 2) * C := by
    rw [Finset.sum_mul]
    gcongr with j
    rw [← Finset.mul_sum]
    gcongr
    exact hB v hv _ (hu.1 j)
  refine le_trans ?_ ((mul_le_mul hp hq (by positivity) (le_trans (by positivity) hp)).trans_eq
    (by ring))
  iterate 2
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity)
      (fun _ _ => by positivity) fun _ _ => ?_
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (ha _ F) 2)
    (by positivity)).trans_eq (by ring)

universe w'
private theorem common {κ : Type w'} {T : E → E → ℂ} {y : ι → Factor E} {z w : κ → Factor E}
    (hπ : normsDual π) (hC : 0 ≤ C)
    (h₀ : represents T x y) (hx : row π x C) (hy : row (flip π) y C)
    (h₁ : represents T z w) (hz : row (flip π) z C) (hw : row π w C) :
    ∃ (I : Type (max w w')) (a b : I → Factor E),
      represents T a b ∧ symmetric π a C ∧ symmetric π b C ∧
      (∀ f, Summable (fun i => ‖a i f‖ ^ 2)) ∧ (∀ f, Summable (fun i => ‖b i f‖ ^ 2)) := by
  obtain ⟨U₀, hu₀, hs₀⟩ := coeff_map hπ hC hx (starRingEnd ℂ) (by simp)
  obtain ⟨V₀, hv₀, ht₀⟩ := coeff_map (norming_flip hπ) hC hy (RingHom.id ℂ) (by simp)
  obtain ⟨U₁, hu₁, hs₁⟩ := coeff_map (norming_flip hπ) hC hz (starRingEnd ℂ) (by simp)
  obtain ⟨V₁, hv₁, ht₁⟩ := coeff_map hπ hC hw (RingHom.id ℂ) (by simp)
  have he₀ (f g) : ⟪U₀ f, V₀ g⟫_ℂ = T f g := HasSum.unique
    (by simpa [hu₀, hv₀, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) (U₀ f) (V₀ g)) (h₀ f g)
  have he₁ (f g) : ⟪U₁ f, V₁ g⟫_ℂ = T f g := HasSum.unique
    (by simpa [hu₁, hv₁, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) (U₁ f) (V₁ g)) (h₁ f g)
  obtain ⟨I, a, b, h, ha, hb⟩ := balanced_basis U₀ U₁ V₀ V₁
    fun f g => (he₀ f g).trans (he₁ f g).symm
  exact ⟨I, a, b, fun f g => he₀ f g ▸ h f g,
    weighted (row_controls hx hs₀) (row_controls hz hs₁) ha,
    weighted (row_controls hw ht₁) (row_controls hy ht₀) fun g F => (hb g F).trans_eq (mul_comm _ _),
    fun f => summable_of_sum_le (fun _ => sq_nonneg _) (ha f),
    fun g => summable_of_sum_le (fun _ => sq_nonneg _) (hb g)⟩

private theorem average_bound {m n : ℕ} {s : Fin m → ℝ} {t : Fin n → ℝ}
    {A B D : Fin m → Fin n → ℝ} {R : ℝ}
    (hA : (∑ j, ∑ k, |s j| * |t k| * A j k) ^ 2 ≤ R)
    (hB : (∑ j, ∑ k, |s j| * |t k| * B j k) ^ 2 ≤ R)
    (hD : ∀ j k, 0 ≤ D j k) (h : ∀ j k, 2 * D j k ≤ A j k + B j k) :
    (∑ j, ∑ k, |s j| * |t k| * D j k) ^ 2 ≤ R := by
  have hh : 2 * (∑ j, ∑ k, |s j| * |t k| * D j k) ≤
      (∑ j, ∑ k, |s j| * |t k| * A j k) + ∑ j, ∑ k, |s j| * |t k| * B j k := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    gcongr with j _ k
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h j k) (by positivity)
  refine le_trans (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (hD j k)) ?_ 2) (Real.sq_sqrt ((sq_nonneg _).trans hA)).le
  linarith [Real.le_sqrt_of_sq_le hA, Real.le_sqrt_of_sq_le hB]

private theorem spatial_of_symmetric {a b : ι → Factor E}
    (ha : symmetric π a C) (hb : symmetric π b C) : spatial π a b C := by
  intro m n u u' v v' hu hu' hv hv' s t F
  refine average_bound (ha u v hu hv s t F) (hb u' v' hu' hv' s t F) (fun _ _ => by positivity)
    fun j k => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  gcongr with i
  rw [← mul_assoc]
  exact two_mul_le_add_sq _ _

-- Both families now obey the same estimate. Polarization preserves the
-- constant by the parallelogram identity, even for unpaired finite sets.
private def polar (a b : ι → Factor E) : ι ⊕ ι → Factor E :=
  Sum.elim (fun i => (1 / 2 : ℂ) • (a i + b i)) (fun i => (Complex.I / 2) • (a i - b i))

private theorem polar_symmetric {a b : ι → Factor E}
    (ha : symmetric π a C) (hb : symmetric π b C) : symmetric π (polar a b) C := by
  classical
  intro m n u v hu hv s t F
  let G := F.toLeft ∪ F.toRight
  have hG : F ⊆ G.disjSum G := by rintro (i | i) hi <;> simp [G, hi]
  refine average_bound (ha u v hu hv s t G) (hb u v hu hv s t G) (fun _ _ => by positivity)
    fun j k => le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hG
      fun _ _ _ => sq_nonneg _) zero_le_two) ?_
  rw [Finset.sum_disjSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  gcongr with i
  let f := π (v k) (u j)
  change 2 * (‖(1 / 2 : ℂ) • (a i f + b i f)‖ ^ 2 +
    ‖(Complex.I / 2) • (a i f - b i f)‖ ^ 2) ≤ ‖a i f‖ ^ 2 + ‖b i f‖ ^ 2
  simp only [norm_smul, norm_div, Complex.norm_I, norm_one, Complex.norm_two]
  nlinarith [parallelogram_law_with_norm ℂ (a i f) (b i f)]

private theorem self_pair {a : ι → Factor E}
    (ha : ∀ f, Summable (fun i => ‖a i f‖ ^ 2)) (f g : E) :
    Summable (fun i => a i f * a i g) :=
  .of_norm_bounded ((ha f).add (ha g)) fun i => by
    rw [norm_mul]
    nlinarith [sq_nonneg (‖a i f‖ - ‖a i g‖), sq_nonneg (‖a i f‖ + ‖a i g‖)]

private theorem polar_represents {T : E → E → ℂ} {a b : ι → Factor E}
    (ht : represents T a b) (hs : ∀ f g, T f g = T g f)
    (ha : ∀ f, Summable (fun i => ‖a i f‖ ^ 2)) (hb : ∀ f, Summable (fun i => ‖b i f‖ ^ 2)) :
    represents T (polar a b) (polar a b) := by
  intro f g
  have hp := (self_pair ha f g).hasSum
  have hq := (self_pair hb f g).hasSum
  convert HasSum.sum (f := fun i => polar a b i f * polar a b i g)
    ((((hp.add (ht f g)).add (ht g f)).add hq).mul_left (1 / 4) |>.congr_fun fun i => by
      simp [polar]
      ring)
    ((((hp.sub (ht f g)).sub (ht g f)).add hq).mul_left (-1 / 4) |>.congr_fun fun i => by
      simp [polar]
      linear_combination (a i f - b i f) * (a i g - b i g) / 4 * Complex.I_sq) using 1
  rw [hs g f]
  ring

end SymmetricHaagerup

open SymmetricHaagerup

theorem OMA.solution : type_of% @OMA.S_mo_35329.main := by
  intro E _ _ H _ _ π hπ T C hC ι κ x y z w h₀ hx hy h₁ hz hw
  obtain ⟨I, a, b, ht, ha, hb, hsa, hsb⟩ := common hπ hC h₀ hx hy h₁ hz hw
  exact ⟨⟨I, a, b, ht, ha, hb, spatial_of_symmetric ha hb⟩, fun hs => ⟨I ⊕ I, polar a b,
    polar_represents ht hs hsa hsb, polar_symmetric ha hb,
    spatial_of_symmetric (polar_symmetric ha hb) (polar_symmetric ha hb)⟩⟩
