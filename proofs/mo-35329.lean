import OMAStatements.S_mo_35329

-- Credit: @mjkang-estrella

open scoped InnerProductSpace ComplexOrder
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
  have hs := (CFC.sqrt_nonneg B).isSelfAdjoint
  have h := adjoint_inner_left (CFC.sqrt B) (CFC.sqrt B y) x
  rw [hs.adjoint_eq, ← product_apply, CFC.sqrt_mul_sqrt_self B hB] at h
  exact h

private theorem abs_norm (C : H →L[ℂ] H) (x : H) :
    ‖CFC.abs C x‖ = ‖C x‖ := by
  have h : ⟪CFC.abs C x, CFC.abs C x⟫_ℂ = ⟪C x, C x⟫_ℂ := by
    have hs := (CFC.abs_nonneg C).isSelfAdjoint
    have h := adjoint_inner_left (CFC.abs C) (CFC.abs C x) x
    rw [hs.adjoint_eq, ← product_apply, CFC.abs_mul_abs, product_apply, star_eq_adjoint,
      adjoint_inner_right] at h
    exact h
  have : ‖CFC.abs C x‖ ^ 2 = ‖C x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) (C x), h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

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
  let L := joinMaps A B
  let R := joinMaps A (-B)
  have hp := sqrt_pair C⁺ (CFC.posPart_nonneg C)
  have hn := sqrt_pair C⁻ (CFC.negPart_nonneg C)
  have hL (x : H) : ‖L x‖ ^ 2 ≤ ‖x‖ * ‖C x‖ := by
    have he : ⟪L x, L x⟫_ℂ = ⟪x, CFC.abs C x⟫_ℂ := by
      change ⟪A x, A x⟫_ℂ + ⟪B x, B x⟫_ℂ = _
      rw [hp, hn, ← inner_add_right, ← add_apply, CFC.posPart_add_negPart C hC]
    calc
      ‖L x‖ ^ 2 = ‖⟪L x, L x⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ ≤ ‖x‖ * ‖C x‖ := by
        rw [he, ← abs_norm C x]
        exact norm_inner_le_norm _ _
  refine ⟨L, R, ?_, hL, ?_⟩
  · intro x y
    change ⟪A x, A y⟫_ℂ + ⟪B x, -(B y)⟫_ℂ = _
    rw [inner_neg_right, hp, hn, ← sub_eq_add_neg, ← inner_sub_right, ← sub_apply,
      CFC.posPart_sub_negPart C hC]
  · intro y
    have h := hL y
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
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪x.fst, y.fst⟫_ℂ + ⟪(0 : K), y.snd⟫_ℂ = ⟪x, coord y⟫_ℂ
  rw [inner_zero_left, add_zero, coord_inner]

-- For complementary projections P,Q and x in ran(P), project the first
-- coordinate of x across the decomposition. Its norm is bounded by the
-- product of the two coordinate norms divided by the norm of x.
private theorem cross_le (P Q : Pair H K →L[ℂ] Pair H K)
    (hP : IsSelfAdjoint P) (hE : ∀ z, ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2)
    (x : Pair H K) (hx : P x = x) :
    ‖x‖ * ‖Q (coord x)‖ ≤ ‖x.fst‖ * ‖x.snd‖ := by
  have hin : ⟪x, P (coord x)⟫_ℂ = ⟪x.fst, x.fst⟫_ℂ := by
    have h := adjoint_inner_right P x (coord x)
    rw [hP.adjoint_eq, hx, coord_inner] at h
    exact h
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x (P (coord x))
  rw [hin] at h1
  have h2 : ‖x.fst‖ ^ 2 ≤ ‖x‖ * ‖P (coord x)‖ := by
    simpa [inner_self_eq_norm_sq_to_K] using h1
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h2 2
  have hj : ‖coord x‖ ^ 2 = ‖x.fst‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x.fst‖ ^ 2 + ‖(0 : K)‖ ^ 2 = _
    simp
  rw [hE] at hj
  have he : ‖Q (coord x)‖ ^ 2 = ‖x.fst‖ ^ 2 - ‖P (coord x)‖ ^ 2 := by linarith only [hj]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, he, WithLp.prod_norm_sq_eq_of_L2]
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at h3
  nlinarith only [h3]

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
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  let P := S.starProjection
  let Q := Sᗮ.starProjection
  have hP : IsSelfAdjoint P := isSelfAdjoint_starProjection S
  have hQ : IsSelfAdjoint Q := isSelfAdjoint_starProjection Sᗮ
  have hE (z) : ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 :=
    S.norm_sq_eq_add_norm_sq_starProjection z
  have hQU (f) : Q (U f) = U f := by
    apply Submodule.starProjection_eq_self_iff.mpr
    exact U.range.le_orthogonal_orthogonal (show U f ∈ U.range from ⟨f, rfl⟩)
  have hPU (f) : P (U f) = 0 := by
    have hh := hQU f
    rw [show Q = Sᗮ.starProjection from rfl, Submodule.starProjection_orthogonal_val] at hh
    exact sub_eq_self.mp hh
  have hPV (g) : P (V g) = V g := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply (U.range.mem_orthogonal _).mpr
    rintro _ ⟨f, rfl⟩
    change ⟪U₀ f, V₀ g⟫_ℂ + ⟪U₁ f, -(V₁ g)⟫_ℂ = 0
    rw [inner_neg_right, h, add_neg_cancel]
  have hQV (g) : Q (V g) = 0 := by
    change Sᗮ.starProjection _ = _
    rw [Submodule.starProjection_orthogonal_val, hPV, sub_self]
  let C := P * coord * Q + Q * coord * P
  have hC : IsSelfAdjoint C := by
    change star C = C
    simp only [C, star_add, star_mul, (show star P = P from hP), (show star Q = Q from hQ),
      (show star (coord : Pair H K →L[ℂ] Pair H K) = coord from coord_sa), mul_assoc]
    exact add_comm _ _
  obtain ⟨L, R, hp, hL, hR⟩ := split_operator C hC
  refine ⟨L.comp U, R.comp V, ?_, ?_, ?_⟩
  · intro f g
    change ⟪L (U f), R (V g)⟫_ℂ = _
    rw [hp]
    simp only [C, add_apply, product_apply, hQV, hPV, map_zero, zero_add]
    have hm := adjoint_inner_right Q (U f) (coord (V g))
    rw [hQ.adjoint_eq, hQU, coord_inner] at hm
    exact hm
  · intro f
    refine le_trans (hL (U f)) ?_
    simp only [C, add_apply, product_apply, hPU, hQU, map_zero, add_zero]
    exact cross_le Q P hQ (fun z => by rw [add_comm, ← hE]) _ (hQU f)
  · intro g
    refine le_trans (hR (V g)) ?_
    simp only [C, add_apply, product_apply, hPV, hQV, map_zero, zero_add]
    have h' := cross_le P Q hP hE _ (hPV g)
    change _ ≤ ‖V₀ g‖ * ‖-(V₁ g)‖ at h'
    rwa [norm_neg] at h'

private theorem balanced_basis (U₀ : E →L⋆[ℂ] H) (U₁ : E →L⋆[ℂ] K)
    (V₀ : E →L[ℂ] H) (V₁ : E →L[ℂ] K)
    (h : ∀ f g, ⟪U₀ f, V₀ g⟫_ℂ = ⟪U₁ f, V₁ g⟫_ℂ) :
    ∃ (ι : Type (max v w)) (X Y : ι → E →L[ℂ] ℂ),
      (∀ f g, HasSum (fun i => X i f * Y i g) ⟪U₀ f, V₀ g⟫_ℂ) ∧
      (∀ (f : E) (F : Finset ι), ∑ i ∈ F, ‖X i f‖ ^ 2 ≤ ‖U₀ f‖ * ‖U₁ f‖) ∧
      (∀ (g : E) (F : Finset ι), ∑ i ∈ F, ‖Y i g‖ ^ 2 ≤ ‖V₀ g‖ * ‖V₁ g‖) := by
  obtain ⟨U, V, h', hU, hV⟩ := interpolate U₀ U₁ V₀ V₁ h
  obtain ⟨s, b, _⟩ := exists_hilbertBasis ℂ (Joint H K)
  let X (i : s) : E →L[ℂ] ℂ := ((innerSL ℂ).flip (b i)).comp U
  let Y (i : s) : E →L[ℂ] ℂ := (innerSL ℂ (b i)).comp V
  refine ⟨s, X, Y, ?_, ?_, ?_⟩
  · intro f g
    rw [← h']
    exact b.hasSum_inner_mul_inner (U f) (V g)
  · intro f F
    refine le_trans ?_ (hU f)
    have hi : ∀ i, ‖X i f‖ = ‖⟪b i, U f⟫_ℂ‖ := fun i => norm_inner_symm (𝕜 := ℂ) (U f) (b i)
    simp only [hi]
    exact b.orthonormal.sum_inner_products_le (U f)
  · intro g F
    exact le_trans (b.orthonormal.sum_inner_products_le (V g)) (hV g)

end SymmetricHaagerup

open scoped lp ComplexConjugate
namespace SymmetricHaagerup

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {π : H → H → E} {C : ℝ} {ι : Type w} {x : ι → Factor E}

omit [InnerProductSpace ℂ H] in
private theorem norming_flip (hπ : normsDual π) : normsDual (flip π) := by
  intro a c hc h
  exact hπ a c hc (fun v u hv hu => h u v hu hv)

private theorem single_test (hx : row π x C) (F : Finset ι)
    (v u : H) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ∑ i ∈ F, ‖x i (π v u)‖ ^ 2 ≤ C := by
  have h : Orthonormal ℂ (fun _ : Fin 1 => u) := by
    exact ⟨fun _ => hu, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  simpa only [Fin.sum_univ_one] using hx _ h v hv F

-- Pass from unit vector coefficients to arbitrary f in the predual by
-- testing the single element ∑ᵢ conj(f(xᵢ)) xᵢ in the dual.
private theorem dual_est (hπ : normsDual π) (hC : 0 ≤ C) (hx : row π x C)
    (f : E) (F : Finset ι) : ∑ i ∈ F, ‖x i f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  let r := ∑ i ∈ F, ‖x i f‖ ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let a : Factor E := ∑ i ∈ F, conj (x i f) • x i
  have hnorm : ‖a‖ ≤ Real.sqrt (r * C) := by
    apply hπ a _ (Real.sqrt_nonneg _)
    intro v u hv hu
    calc
      ‖a (π v u)‖ ≤ ∑ i ∈ F, ‖x i f‖ * ‖x i (π v u)‖ := by
        rw [show a = _ from rfl, _root_.sum_apply]
        refine (norm_sum_le _ _).trans ?_
        simp
      _ ≤ Real.sqrt (r * C) := by
        apply Real.le_sqrt_of_sq_le
        exact (Finset.sum_mul_sq_le_sq_mul_sq F (fun i => ‖x i f‖)
          (fun i => ‖x i (π v u)‖)).trans
            (mul_le_mul_of_nonneg_left (single_test hx F v u hv hu) hr)
  have haf : a f = (r : ℂ) := by
    simp only [a, r, _root_.sum_apply, smul_apply, smul_eq_mul,
      RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    rfl
  have h := (a.le_of_opNorm_le hnorm f)
  rw [haf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
  rcases hr.eq_or_lt with hz | hpos
  · change r ≤ _
    rw [← hz]
    positivity
  · have hs := pow_le_pow_left₀ hr h 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hr hC), mul_assoc, sq] at hs
    exact (mul_le_mul_iff_right₀ hpos).mp hs

private theorem coeff_map (hπ : normsDual π) (hC : 0 ≤ C) (hx : row π x C)
    (σ : ℂ →+* ℂ) (hσ : ∀ a : ℂ, ‖σ a‖ = ‖a‖) :
    ∃ X : E →SL[σ] ℓ²(ι, ℂ), (∀ f i, X f i = σ (x i f)) ∧
      ∀ f, HasSum (fun i => ‖x i f‖ ^ 2) (‖X f‖ ^ 2) := by
  have hs (f : E) : Summable (fun i => ‖x i f‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (dual_est hπ hC hx f)
  have hmem (f : E) : Memℓp (fun i => σ (x i f)) 2 := by
    apply memℓp_gen
    simpa [hσ] using hs f
  let X : E →ₛₗ[σ] ℓ²(ι, ℂ) :=
    { toFun := fun f => ⟨_, hmem f⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext i
        change σ (x i (f + g)) = σ (x i f) + σ (x i g)
        rw [map_add, map_add]
      map_smul' := by
        intro c f
        apply lp.ext
        funext i
        change σ (x i (c • f)) = σ c * σ (x i f)
        rw [map_smul, smul_eq_mul, map_mul] }
  have happ (f : E) (i : ι) : X f i = σ (x i f) := rfl
  have hsum (f : E) : HasSum (fun i => ‖x i f‖ ^ 2) (‖X f‖ ^ 2) := by
    simpa [happ, hσ] using (lp.hasSum_norm (by norm_num) (X f))
  have hb (f : E) : ‖X f‖ ≤ Real.sqrt C * ‖f‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hC]
    exact le_of_tendsto (hsum f) (Filter.Eventually.of_forall (dual_est hπ hC hx f))
  exact ⟨X.mkContinuous _ hb, happ, hsum⟩

private def controls (π : H → H → E) (A : E → ℝ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} (u : Fin m → H), Orthonormal ℂ u → ∀ v, ‖v‖ = 1 →
    ∑ j, A (π v (u j)) ^ 2 ≤ C

private theorem row_controls {A : E → ℝ} (hx : row π x C)
    (hs : ∀ f, HasSum (fun i => ‖x i f‖ ^ 2) (A f ^ 2)) : controls π A C := by
  intro m u hu v hv
  have h : Filter.Tendsto (fun F : Finset ι => ∑ j, ∑ i ∈ F, ‖x i (π v (u j))‖ ^ 2)
      Filter.atTop (nhds (∑ j, A (π v (u j)) ^ 2)) :=
    tendsto_finsetSum _ (fun j _ => hs _)
  exact le_of_tendsto h (Filter.Eventually.of_forall (hx u hu v hv))

-- Apply Cauchy-Schwarz on the rectangle. Weight each endpoint along
-- the direction in which the opposite endpoint has a uniform square sum.
private theorem weighted {A B : E → ℝ} {a : ι → Factor E}
    (hA : controls π A C) (hB : controls (flip π) B C)
    (ha : ∀ f (F : Finset ι), ∑ i ∈ F, ‖a i f‖ ^ 2 ≤ A f * B f) :
    symmetric π a C := by
  intro m n u v hu hv s t F
  let entry (j : Fin m) (k : Fin n) := π (v k) (u j)
  let p (j : Fin m) (k : Fin n) := t k ^ 2 * (A (entry j k)) ^ 2
  let q (j : Fin m) (k : Fin n) := s j ^ 2 * (B (entry j k)) ^ 2
  have hp : ∑ j, ∑ k, p j k ≤ (∑ k, t k ^ 2) * C := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    unfold p
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA u hu _ (hv.1 k)) (sq_nonneg _)
  have hq : ∑ j, ∑ k, q j k ≤ (∑ j, s j ^ 2) * C := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    unfold q
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB v hv _ (hu.1 j)) (sq_nonneg _)
  have hp0 : ∀ j k, 0 ≤ p j k := fun j k => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq0 : ∀ j k, 0 ≤ q j k := fun j k => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (∑ j, ∑ k, p j k) * ∑ j, ∑ k, q j k := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun j _ => Finset.sum_nonneg (fun k _ => hp0 j k))
        (fun j _ => Finset.sum_nonneg (fun k _ => hq0 j k))
      intro j _
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun k _ => hp0 j k) (fun k _ => hq0 j k)
      intro k _
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => sq_nonneg _))
          (ha (entry j k) F) 2) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
      unfold p q
      exact le_of_eq (by ring)
    _ ≤ ((∑ k, t k ^ 2) * C) * ((∑ j, s j ^ 2) * C) := by
      have h0 : 0 ≤ ∑ j, ∑ k, p j k := Finset.sum_nonneg (fun j _ =>
        Finset.sum_nonneg (fun k _ => hp0 j k))
      exact mul_le_mul hp hq (Finset.sum_nonneg (fun j _ =>
        Finset.sum_nonneg (fun k _ => hq0 j k))) (h0.trans hp)
    _ = _ := by ring

universe w'
private theorem common {κ : Type w'} {T : E → E → ℂ} {y : ι → Factor E} {z w : κ → Factor E}
    (hπ : normsDual π) (hC : 0 ≤ C)
    (h₀ : represents T x y) (hx : row π x C) (hy : row (flip π) y C)
    (h₁ : represents T z w) (hz : row (flip π) z C) (hw : row π w C) :
    ∃ (I : Type (max w w')) (a b : I → Factor E),
      represents T a b ∧ symmetric π a C ∧ symmetric π b C ∧
      (∀ f, Summable (fun i => ‖a i f‖ ^ 2)) ∧ (∀ f, Summable (fun i => ‖b i f‖ ^ 2)) := by
  obtain ⟨U₀, hu₀, hs₀⟩ := coeff_map hπ hC hx (starRingEnd ℂ) (fun a => by simp)
  obtain ⟨V₀, hv₀, ht₀⟩ := coeff_map (norming_flip hπ) hC hy (RingHom.id ℂ) (fun _ => rfl)
  obtain ⟨U₁, hu₁, hs₁⟩ := coeff_map (norming_flip hπ) hC hz (starRingEnd ℂ) (fun a => by simp)
  obtain ⟨V₁, hv₁, ht₁⟩ := coeff_map hπ hC hw (RingHom.id ℂ) (fun _ => rfl)
  have he₀ (f g) : ⟪U₀ f, V₀ g⟫_ℂ = T f g := by
    apply HasSum.unique _ (h₀ f g)
    simpa [hu₀, hv₀, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) (U₀ f) (V₀ g)
  have he₁ (f g) : ⟪U₁ f, V₁ g⟫_ℂ = T f g := by
    apply HasSum.unique _ (h₁ f g)
    simpa [hu₁, hv₁, mul_comm] using lp.hasSum_inner (𝕜 := ℂ) (U₁ f) (V₁ g)
  obtain ⟨I, a, b, h, ha, hb⟩ := balanced_basis U₀ U₁ V₀ V₁
    (fun f g => (he₀ f g).trans (he₁ f g).symm)
  refine ⟨I, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro f g
    rw [← he₀]
    exact h f g
  · exact weighted (row_controls hx hs₀) (row_controls hz hs₁) ha
  · exact weighted (row_controls hw ht₁) (row_controls hy ht₀)
      (fun g F => (hb g F).trans_eq (mul_comm _ _))
  · exact fun f => summable_of_sum_le (fun _ => sq_nonneg _) (ha f)
  · exact fun g => summable_of_sum_le (fun _ => sq_nonneg _) (hb g)

private theorem average_bound {m n : ℕ} (s : Fin m → ℝ) (t : Fin n → ℝ)
    (A B D : Fin m → Fin n → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hA : (∑ j, ∑ k, |s j| * |t k| * A j k) ^ 2 ≤ R)
    (hB : (∑ j, ∑ k, |s j| * |t k| * B j k) ^ 2 ≤ R)
    (hD : ∀ j k, 0 ≤ D j k) (h : ∀ j k, 2 * D j k ≤ A j k + B j k) :
    (∑ j, ∑ k, |s j| * |t k| * D j k) ^ 2 ≤ R := by
  have hh : 2 * (∑ j, ∑ k, |s j| * |t k| * D j k) ≤
      (∑ j, ∑ k, |s j| * |t k| * A j k) + (∑ j, ∑ k, |s j| * |t k| * B j k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h j k) (by positivity)
  have h0 : 0 ≤ ∑ j, ∑ k, |s j| * |t k| * D j k := by
    exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
      (fun k _ => mul_nonneg (by positivity) (hD j k)))
  apply le_trans _ (Real.sq_sqrt hR).le
  apply pow_le_pow_left₀ h0
  linarith only [hh, Real.le_sqrt_of_sq_le hA, Real.le_sqrt_of_sq_le hB]

private theorem spatial_of_symmetric {a b : ι → Factor E}
    (ha : symmetric π a C) (hb : symmetric π b C) : spatial π a b C := by
  intro m n u u' v v' hu hu' hv hv' s t F
  refine average_bound s t _ _ _ _ (by positivity)
    (ha u v hu hv s t F) (hb u' v' hu' hv' s t F) ?_ ?_
  · intro j k
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro j k
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (‖a i (π (v k) (u j))‖ - ‖b i (π (v' k) (u' j))‖)]

-- Both families now obey the same estimate. Polarization preserves the
-- constant by the parallelogram identity, even for unpaired finite sets.
private def polar (a b : ι → Factor E) : ι ⊕ ι → Factor E :=
  Sum.elim (fun i => (1 / 2 : ℂ) • (a i + b i)) (fun i => (Complex.I / 2) • (a i - b i))

private theorem polar_symmetric {a b : ι → Factor E}
    (ha : symmetric π a C) (hb : symmetric π b C) : symmetric π (polar a b) C := by
  classical
  intro m n u v hu hv s t F
  let G := F.toLeft ∪ F.toRight
  have hG : F ⊆ G.disjSum G := by
    rintro (i | i) hi <;> simp [G, hi]
  refine average_bound s t _ _ _ _ (by positivity)
    (ha u v hu hv s t G) (hb u v hu hv s t G) ?_ ?_
  · intro j k
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro j k
    let f := π (v k) (u j)
    have hs : ∑ i ∈ F, ‖polar a b i f‖ ^ 2 ≤
        ∑ i ∈ G.disjSum G, ‖polar a b i f‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) ?_
    rw [Finset.sum_disjSum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change 2 * (‖(1 / 2 : ℂ) • (a i f + b i f)‖ ^ 2 +
      ‖(Complex.I / 2) • (a i f - b i f)‖ ^ 2) ≤ ‖a i f‖ ^ 2 + ‖b i f‖ ^ 2
    rw [norm_smul, norm_smul, norm_div, norm_div, Complex.norm_I, norm_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    nlinarith only [parallelogram_law_with_norm ℂ (a i f) (b i f)]

private theorem self_pair {a : ι → Factor E}
    (ha : ∀ f, Summable (fun i => ‖a i f‖ ^ 2)) (f g : E) :
    Summable (fun i => a i f * a i g) := by
  apply Summable.of_norm_bounded ((ha f).add (ha g))
  intro i
  rw [norm_mul]
  nlinarith only [sq_nonneg (‖a i f‖ - ‖a i g‖), sq_nonneg (‖a i f‖ + ‖a i g‖)]

private theorem polar_represents {T : E → E → ℂ} {a b : ι → Factor E}
    (ht : represents T a b) (hs : ∀ f g, T f g = T g f)
    (ha : ∀ f, Summable (fun i => ‖a i f‖ ^ 2)) (hb : ∀ f, Summable (fun i => ‖b i f‖ ^ 2)) :
    represents T (polar a b) (polar a b) := by
  intro f g
  let p := ∑' i, a i f * a i g
  let q := ∑' i, b i f * b i g
  let z (i) := polar a b i f * polar a b i g
  have hp : HasSum (fun i => a i f * a i g) p := (self_pair ha f g).hasSum
  have hq : HasSum (fun i => b i f * b i g) q := (self_pair hb f g).hasSum
  have hL : HasSum (z ∘ Sum.inl) ((1 / 4) * (p + T f g + T g f + q)) := by
    refine (((hp.add (ht f g)).add (ht g f)).add hq).mul_left _ |>.congr_fun ?_
    intro i
    simp [z, polar]
    ring
  have hR : HasSum (z ∘ Sum.inr) ((-1 / 4) * (p - T f g - T g f + q)) := by
    refine (((hp.sub (ht f g)).sub (ht g f)).add hq).mul_left _ |>.congr_fun ?_
    intro i
    simp [z, polar]
    linear_combination (a i f - b i f) * (a i g - b i g) / 4 * Complex.I_sq
  have hu := HasSum.sum (f := z) hL hR
  have he : (1 / 4) * (p + T f g + T g f + q) +
      (-1 / 4) * (p - T f g - T g f + q) = T f g := by rw [hs g f]; ring
  rw [he] at hu
  exact hu

end SymmetricHaagerup

open SymmetricHaagerup

theorem OMA.solution : type_of% @OMA.S_mo_35329.main := by
  intro E _ _ H _ _ π hπ T C hC ι κ x y z w h₀ hx hy h₁ hz hw
  obtain ⟨I, a, b, ht, ha, hb, hsa, hsb⟩ := common hπ hC h₀ hx hy h₁ hz hw
  refine ⟨⟨I, a, b, ht, ha, hb, spatial_of_symmetric ha hb⟩, ?_⟩
  intro hs
  have h : symmetric π (polar a b) C := polar_symmetric ha hb
  exact ⟨I ⊕ I, polar a b, polar_represents ht hs hsa hsb, h, spatial_of_symmetric h h⟩
