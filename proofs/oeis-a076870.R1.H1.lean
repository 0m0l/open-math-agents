import OMAReductions.R_oeis_a076870_R1

-- Step oeis-a076870.R1.H1: hypothesis H1 of reduction oeis-a076870.R1
-- Credit: @pankajarm
-- H1 := a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5

open MeasureTheory Finset
open scoped Pointwise
open OMA.S_oeis_a076870

namespace OMA_a076870_H1

abbrev E4 := EuclideanSpace ℝ (Fin 4)
noncomputable abbrev μS : Measure S3 := volume.toSphere

private instance : NeZero μS := ⟨Measure.toSphere_ne_zero volume⟩

private lemma finrank_E4 : Module.finrank ℝ E4 = 4 := by
  simp [E4, finrank_euclideanSpace]

private lemma norm_sq_E4 (x : E4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_sq_eq_one_of_mem_S3 (x : S3) :
    (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = 1 := by
  have hx : ‖(x : E4)‖ = 1 := by simpa [S3] using x.property
  rw [← norm_sq_E4, hx, one_pow]

private noncomputable def sphereHomeomorph (L : E4 ≃ₗᵢ[ℝ] E4) : S3 ≃ₜ S3 where
  toFun x := ⟨L x, by
    have hx : ‖(x : E4)‖ = 1 := by simpa [S3] using x.property
    simp [S3, hx]⟩
  invFun x := ⟨L.symm x, by
    have hx : ‖(x : E4)‖ = 1 := by simpa [S3] using x.property
    simp [S3, hx]⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x)
  right_inv x := Subtype.ext (L.apply_symm_apply x)
  continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma sphere_measurePreserving (L : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving (sphereHomeomorph L) μS μS := by
  refine ⟨(sphereHomeomorph L).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereHomeomorph L).continuous.measurable hs]
  have hs' : MeasurableSet ((sphereHomeomorph L) ⁻¹' s) :=
    hs.preimage (sphereHomeomorph L).continuous.measurable
  rw [Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S3 → E4) '' ((sphereHomeomorph L) ⁻¹' s)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S3 → E4) '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r, hr, L x, ⟨sphereHomeomorph L x, hx, rfl⟩, ?_⟩
      simp [map_smul]
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hrz⟩
      refine ⟨r, hr, L.symm z, ⟨sphereHomeomorph L.symm z, ?_, rfl⟩, ?_⟩
      · simpa [sphereHomeomorph] using hz
      · apply L.injective
        simpa [map_smul] using hrz
  rw [hset]
  exact L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding _

private lemma sphere_average_comp (L : E4 ≃ₗᵢ[ℝ] E4) (g : S3 → ℝ) :
    ⨍ x : S3, g (sphereHomeomorph L x) ∂μS = ⨍ x : S3, g x ∂μS := by
  simp only [average_eq]
  congr 1
  exact (sphere_measurePreserving L).integral_comp (sphereHomeomorph L).measurableEmbedding g

private lemma integrable_of_continuous_S3 {g : S3 → ℝ} (hg : Continuous g) :
    Integrable g μS :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

private lemma average_one_S3 : ⨍ _ : S3, (1 : ℝ) ∂μS = 1 :=
  average_const μS (1 : ℝ)

private noncomputable def Lflip (k : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun j => if j = k then -x j else x j)
  invFun x := WithLp.toLp 2 (fun j => if j = k then -x j else x j)
  left_inv x := by
    ext j
    by_cases h : j = k <;> simp [h]
  right_inv x := by
    ext j
    by_cases h : j = k <;> simp [h]
  map_add' x y := by
    ext j
    by_cases h : j = k <;> simp [h] <;> ring
  map_smul' r x := by
    ext j
    by_cases h : j = k <;> simp [h]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun j => if j = k then -x j else x j)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun j => if j = k then -x j else x j)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_E4, norm_sq_E4]
      fin_cases k <;> simp <;> ring
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun j => if j = k then -x j else x j))]

private lemma Lflip_apply (k : Fin 4) (x : E4) (j : Fin 4) :
    (Lflip k x) j = if j = k then -x j else x j := rfl

private noncomputable def Lswap (i j : Fin 4) : E4 ≃ₗᵢ[ℝ] E4 where
  toFun x := WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
  invFun x := WithLp.toLp 2 (fun k => x (Equiv.swap i j k))
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun k => x (Equiv.swap i j k))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun k => x (Equiv.swap i j k))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_E4, norm_sq_E4]
      fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] <;> ring
    nlinarith [norm_nonneg x, norm_nonneg (WithLp.toLp 2 (fun k => x (Equiv.swap i j k)))]

private lemma Lswap_apply (i j : Fin 4) (x : E4) (k : Fin 4) :
    (Lswap i j x) k = x (Equiv.swap i j k) := rfl

private lemma average_coord_S3 (i : Fin 4) :
    ⨍ x : S3, (x : E4) i ∂μS = 0 := by
  have h := sphere_average_comp (Lflip i) (fun x : S3 => (x : E4) i)
  have hval : (fun x : S3 => ((sphereHomeomorph (Lflip i) x : S3) : E4) i) =
      fun x : S3 => -((x : E4) i) := by
    ext x
    simp [sphereHomeomorph, Lflip_apply]
  rw [hval, average_neg] at h
  linarith

private lemma average_coord_mul_S3 {i j : Fin 4} (hij : i ≠ j) :
    ⨍ x : S3, (x : E4) i * (x : E4) j ∂μS = 0 := by
  have h := sphere_average_comp (Lflip i) (fun x : S3 => (x : E4) i * (x : E4) j)
  have hval : (fun x : S3 => ((sphereHomeomorph (Lflip i) x : S3) : E4) i *
        ((sphereHomeomorph (Lflip i) x : S3) : E4) j) =
      fun x : S3 => -((x : E4) i * (x : E4) j) := by
    ext x
    simp [sphereHomeomorph, Lflip_apply, hij.symm]
  rw [hval, average_neg] at h
  linarith

private lemma average_coord_sq_eq (i j : Fin 4) :
    ⨍ x : S3, (x : E4) i ^ 2 ∂μS = ⨍ x : S3, (x : E4) j ^ 2 ∂μS := by
  have h := sphere_average_comp (Lswap i j) (fun x : S3 => (x : E4) j ^ 2)
  have hval : (fun x : S3 => ((sphereHomeomorph (Lswap i j) x : S3) : E4) j ^ 2) =
      fun x : S3 => (x : E4) i ^ 2 := by
    ext x
    simp [sphereHomeomorph, Lswap_apply]
  rw [hval] at h
  exact h

private lemma average_coord_sq_S3 (i : Fin 4) :
    ⨍ x : S3, (x : E4) i ^ 2 ∂μS = 1 / 4 := by
  have hint : ∀ k : Fin 4, Integrable (fun x : S3 => (x : E4) k ^ 2) μS := fun k =>
    integrable_of_continuous_S3
      (((EuclideanSpace.proj k).continuous.comp continuous_subtype_val).pow 2)
  have hsum : ⨍ x : S3, (∑ k : Fin 4, (x : E4) k ^ 2) ∂μS =
      ∑ k : Fin 4, ⨍ x : S3, (x : E4) k ^ 2 ∂μS := by
    simp only [average_eq, integral_finset_sum _ (fun k _ => hint k), smul_sum]
  have hone : (fun x : S3 => ∑ k : Fin 4, (x : E4) k ^ 2) = fun _ => (1 : ℝ) := by
    ext x
    rw [Fin.sum_univ_four]
    exact sum_sq_eq_one_of_mem_S3 x
  rw [hone, average_one_S3] at hsum
  have hsame : ∑ k : Fin 4, ⨍ x : S3, (x : E4) k ^ 2 ∂μS =
      4 * ⨍ x : S3, (x : E4) i ^ 2 ∂μS := by
    rw [Fin.sum_univ_four]
    rw [average_coord_sq_eq 0 i, average_coord_sq_eq 1 i,
        average_coord_sq_eq 2 i, average_coord_sq_eq 3 i]
    ring
  linarith

private lemma ev_continuous (f : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun x : S3 => ev f (x : E4)) := by
  unfold ev
  exact (MvPolynomial.continuous_eval f).comp
    (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

private lemma ev_integrable (f : MvPolynomial (Fin 4) ℝ) :
    Integrable (fun x : S3 => ev f (x : E4)) μS :=
  integrable_of_continuous_S3 (ev_continuous f)

private lemma isSphericalDesign_of_monomials {t : ℕ} {X : Finset E4}
    (hnorm : ∀ x ∈ X, ‖x‖ = 1)
    (hmon : ∀ d : Fin 4 →₀ ℕ, d 0 + d 1 + d 2 + d 3 ≤ t →
      (∑ x ∈ X, ev (MvPolynomial.monomial d 1) x) / (X.card : ℝ) =
        ⨍ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂μS) :
    IsSphericalDesign t X := by
  refine ⟨hnorm, fun f hf => ?_⟩
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  have hev_sum : ∀ x : E4,
      ev (∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d)) x =
        ∑ d ∈ f.support, f.coeff d * ev (MvPolynomial.monomial d 1) x := by
    intro x
    simp only [ev, map_sum, MvPolynomial.eval_monomial, one_mul]
  simp_rw [hev_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  have hrhs : ⨍ x : S3, (∑ d ∈ f.support, f.coeff d * ev (MvPolynomial.monomial d 1) (x : E4)) ∂μS =
      ∑ d ∈ f.support, f.coeff d * ⨍ x : S3, ev (MvPolynomial.monomial d 1) (x : E4) ∂μS := by
    simp only [average_eq]
    rw [integral_finset_sum _ (fun d _ => (ev_integrable _).const_mul _), smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum, mul_div_assoc]
  congr 1
  have hd_le : d 0 + d 1 + d 2 + d 3 ≤ t := by
    have h1 : d.sum (fun _ k => k) ≤ f.totalDegree := MvPolynomial.le_totalDegree hd
    have h2 : d.sum (fun _ k => k) = d 0 + d 1 + d 2 + d 3 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
    omega
  exact hmon d hd_le

private lemma ev_monomial_one (d : Fin 4 →₀ ℕ) (x : E4) :
    ev (MvPolynomial.monomial d 1) x =
      x 0 ^ d 0 * x 1 ^ d 1 * x 2 ^ d 2 * x 3 ^ d 3 := by
  simp only [ev, MvPolynomial.eval_monomial, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]

private lemma not_design_empty (t : ℕ) : ¬ IsSphericalDesign t ∅ := by
  intro h
  have h1 := h.2 1 (by simp)
  have hev1 : ∀ x : E4, ev (1 : MvPolynomial (Fin 4) ℝ) x = 1 := fun x => by
    simp [ev]
  simp [hev1, average_one_S3] at h1

private lemma not_design_card_one {X : Finset E4} (hcard : X.card = 1) :
    ¬ IsSphericalDesign 1 X := by
  intro h
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
  have hp : ‖p‖ = 1 := h.1 p (mem_singleton_self p)
  let f : MvPolynomial (Fin 4) ℝ := ∑ i : Fin 4, MvPolynomial.C (p i) * MvPolynomial.X i
  have hdeg : f.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) (Finset.sup_le fun i _ => ?_)
    calc (MvPolynomial.C (p i) * MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (p i)).totalDegree + (MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
      _ = 1 := by norm_num
  have havg := h.2 f hdeg
  have hev_f : ∀ x : E4, ev f x = p 0 * x 0 + p 1 * x 1 + p 2 * x 2 + p 3 * x 3 := by
    intro x
    simp [f, ev, Fin.sum_univ_four]
  have hlhs : (∑ x ∈ ({p} : Finset E4), ev f x) / (({p} : Finset E4).card : ℝ) = 1 := by
    simp only [sum_singleton, card_singleton, Nat.cast_one, div_one, hev_f]
    have hsq := norm_sq_E4 p
    rw [hp, one_pow] at hsq
    nlinarith
  have hrhs : ⨍ x : S3, ev f (x : E4) ∂μS = 0 := by
    have heq : (fun x : S3 => ev f (x : E4)) =
        fun x : S3 => ∑ i : Fin 4, p i * (x : E4) i := by
      ext x
      rw [hev_f, Fin.sum_univ_four]
    rw [heq]
    have hint : ∀ i : Fin 4, Integrable (fun x : S3 => p i * (x : E4) i) μS := fun i =>
      integrable_of_continuous_S3
        (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))
    simp only [average_eq, integral_finset_sum _ (fun i _ => hint i), smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, smul_eq_mul, ← mul_assoc, mul_comm _ (p i), mul_assoc]
    have hz := average_coord_S3 i
    simp only [average_eq, smul_eq_mul] at hz
    rw [hz, mul_zero]
  linarith

private lemma exists_hyperplane_of_card_le_four {X : Finset E4}
    (hne : X.Nonempty) (hcard : X.card ≤ 4) :
    ∃ (u : E4) (c : ℝ), u ≠ 0 ∧ ∀ x ∈ X,
      u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = c := by
  obtain ⟨p₀, hp₀⟩ := hne
  let Y := X.erase p₀
  have hYcard : Y.card ≤ 3 := by
    have : Y.card = X.card - 1 := Finset.card_erase_of_mem hp₀
    omega
  let T : E4 →ₗ[ℝ] (↥Y → ℝ) :=
    { toFun := fun u q => ∑ i : Fin 4, u i * (q.val i - p₀ i)
      map_add' := fun u v => by
        ext q
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        ext q
        simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (↥Y → ℝ) < Module.finrank ℝ E4 := by
    rw [Module.finrank_pi, finrank_E4, Fintype.card_coe]
    omega
  have hnotinj : ¬ Function.Injective T := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [← LinearMap.ker_eq_bot] at hnotinj
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnotinj
  refine ⟨u, u 0 * p₀ 0 + u 1 * p₀ 1 + u 2 * p₀ 2 + u 3 * p₀ 3, hu_ne, fun x hx => ?_⟩
  by_cases hxp : x = p₀
  · subst hxp; rfl
  · have hxY : x ∈ Y := Finset.mem_erase.mpr ⟨hxp, hx⟩
    have h0 : T u ⟨x, hxY⟩ = 0 := congrFun (LinearMap.mem_ker.mp hu_ker) ⟨x, hxY⟩
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four] at h0
    linarith

private lemma not_design_two_of_card_le_four {X : Finset E4} (hcard : X.card ≤ 4) :
    ¬ IsSphericalDesign 2 X := by
  intro h
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact not_design_empty 2 h
  obtain ⟨u, c, hu_ne, hplane⟩ := exists_hyperplane_of_card_le_four hne hcard
  let L : MvPolynomial (Fin 4) ℝ :=
    (∑ i : Fin 4, MvPolynomial.C (u i) * MvPolynomial.X i) - MvPolynomial.C c
  let f : MvPolynomial (Fin 4) ℝ := L ^ 2
  have hLdeg : L.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (by simp))
    refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) (Finset.sup_le fun i _ => ?_)
    calc (MvPolynomial.C (u i) * MvPolynomial.X i).totalDegree
        ≤ (MvPolynomial.C (u i)).totalDegree + (MvPolynomial.X i).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [MvPolynomial.totalDegree_X]
      _ = 1 := by norm_num
  have hfdeg : f.totalDegree ≤ 2 := by
    calc (L ^ 2).totalDegree ≤ 2 * L.totalDegree := MvPolynomial.totalDegree_pow L 2
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hLdeg
      _ = 2 := by norm_num
  have havg := h.2 f hfdeg
  have hev_L : ∀ x : E4, ev L x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 - c := by
    intro x
    simp [L, ev, Fin.sum_univ_four]
  have hev_f : ∀ x : E4, ev f x = (u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 - c) ^ 2 := by
    intro x
    simp [f, ev, ← hev_L]
  have hlhs : (∑ x ∈ X, ev f x) / (X.card : ℝ) = 0 := by
    have hzero : ∑ x ∈ X, ev f x = 0 := Finset.sum_eq_zero fun x hx => by
      rw [hev_f, hplane x hx, sub_self, sq, mul_zero]
    rw [hzero, zero_div]
  have hexpand : ∀ x : E4, ev f x =
      (∑ i : Fin 4, u i ^ 2 * x i ^ 2) +
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), u i * u j * (x i * x j)) -
      (∑ i : Fin 4, (2 * c * u i) * x i) + c ^ 2 := by
    intro x
    rw [hev_f]
    simp [Fin.sum_univ_four, Finset.filter_eq', Finset.sum_filter]
    ring
  have hrhs : ⨍ x : S3, ev f (x : E4) ∂μS =
      (1 / 4) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) + c ^ 2 := by
    have h1 : ∀ i : Fin 4, ⨍ x : S3, u i ^ 2 * (x : E4) i ^ 2 ∂μS = u i ^ 2 * (1 / 4) := fun i => by
      simp only [average_eq, integral_const_mul, smul_eq_mul]
      have hsq := average_coord_sq_S3 i
      simp only [average_eq, smul_eq_mul] at hsq
      rw [← mul_assoc, mul_comm _ (u i ^ 2), mul_assoc, hsq]
    have h2 : ∀ i j : Fin 4, i ≠ j →
        ⨍ x : S3, u i * u j * ((x : E4) i * (x : E4) j) ∂μS = 0 := fun i j hij => by
      simp only [average_eq, integral_const_mul, smul_eq_mul]
      have hm := average_coord_mul_S3 hij
      simp only [average_eq, smul_eq_mul] at hm
      rw [← mul_assoc, mul_comm _ (u i * u j), mul_assoc, hm, mul_zero]
    have h3 : ∀ i : Fin 4, ⨍ x : S3, (2 * c * u i) * (x : E4) i ∂μS = 0 := fun i => by
      simp only [average_eq, integral_const_mul, smul_eq_mul]
      have hc := average_coord_S3 i
      simp only [average_eq, smul_eq_mul] at hc
      rw [← mul_assoc, mul_comm _ (2 * c * u i), mul_assoc, hc, mul_zero]
    have hint1 : Integrable (fun x : S3 => ∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) μS :=
      integrable_of_continuous_S3 (continuous_finset_sum _ fun i _ =>
        continuous_const.mul (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow 2))
    have hint2 : Integrable (fun x : S3 => ∑ i : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), u i * u j * ((x : E4) i * (x : E4) j)) μS :=
      integrable_of_continuous_S3 (continuous_finset_sum _ fun i _ =>
        continuous_finset_sum _ fun j _ => continuous_const.mul
          (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)))
    have hint3 : Integrable (fun x : S3 => ∑ i : Fin 4, (2 * c * u i) * (x : E4) i) μS :=
      integrable_of_continuous_S3 (continuous_finset_sum _ fun i _ =>
        continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))
    have hint4 : Integrable (fun _ : S3 => c ^ 2) μS := integrable_const _
    simp_rw [hexpand]
    have hsplit : ⨍ x : S3, ((∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) +
        (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), u i * u j * ((x : E4) i * (x : E4) j)) -
        (∑ i : Fin 4, (2 * c * u i) * (x : E4) i) + c ^ 2) ∂μS =
        (⨍ x : S3, (∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) ∂μS) +
        (⨍ x : S3, (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
          u i * u j * ((x : E4) i * (x : E4) j)) ∂μS) -
        (⨍ x : S3, (∑ i : Fin 4, (2 * c * u i) * (x : E4) i) ∂μS) +
        (⨍ _ : S3, c ^ 2 ∂μS) := by
      simp only [average_eq]
      have h12 : Integrable (fun x : S3 =>
          (∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) +
          (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
            u i * u j * ((x : E4) i * (x : E4) j))) μS := hint1.add hint2
      have h123 : Integrable (fun x : S3 =>
          (∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) +
          (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j),
            u i * u j * ((x : E4) i * (x : E4) j)) -
          (∑ i : Fin 4, (2 * c * u i) * (x : E4) i)) μS := h12.sub hint3
      rw [integral_add h123 hint4, integral_sub h12 hint3, integral_add hint1 hint2]
      simp only [smul_eq_mul]
      ring
    rw [hsplit, average_const]
    have hsum1 : ⨍ x : S3, (∑ i : Fin 4, u i ^ 2 * (x : E4) i ^ 2) ∂μS =
        (1 / 4) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
      have hint1i : ∀ i : Fin 4, Integrable (fun x : S3 => u i ^ 2 * (x : E4) i ^ 2) μS := fun i =>
        integrable_of_continuous_S3 (continuous_const.mul
          (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).pow 2))
      rw [average_eq, integral_finset_sum _ (fun i _ => hint1i i), smul_sum]
      have : ∀ i : Fin 4, (μS.real Set.univ)⁻¹ • ∫ x : S3, u i ^ 2 * (x : E4) i ^ 2 ∂μS =
          u i ^ 2 * (1 / 4) := fun i => by simpa [average_eq] using h1 i
      simp_rw [this, Fin.sum_univ_four]
      ring
    have hsum2 : ⨍ x : S3, (∑ i : Fin 4,
        ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), u i * u j * ((x : E4) i * (x : E4) j)) ∂μS = 0 := by
      have hint2j : ∀ i j : Fin 4,
          Integrable (fun x : S3 => u i * u j * ((x : E4) i * (x : E4) j)) μS := fun i j =>
        integrable_of_continuous_S3 (continuous_const.mul
          (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).mul
            ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val)))
      have hint2i : ∀ i : Fin 4,
          Integrable (fun x : S3 =>
            ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), u i * u j * ((x : E4) i * (x : E4) j)) μS :=
        fun i => integrable_finset_sum _ (fun j _ => hint2j i j)
      rw [average_eq, integral_finset_sum _ (fun i _ => hint2i i), smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finset_sum _ (fun j _ => hint2j i j), smul_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_filter.mp hj).2
      simpa [average_eq] using h2 i j hij
    have hsum3 : ⨍ x : S3, (∑ i : Fin 4, (2 * c * u i) * (x : E4) i) ∂μS = 0 := by
      have hint3' : ∀ i : Fin 4, Integrable (fun x : S3 => (2 * c * u i) * (x : E4) i) μS := fun i =>
        integrable_of_continuous_S3 (continuous_const.mul
          ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))
      rw [average_eq, integral_finset_sum _ (fun i _ => hint3' i), smul_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      simpa [average_eq] using h3 i
    rw [hsum1, hsum2, hsum3]
    ring
  have hu_pos : 0 < u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
    rw [← norm_sq_E4]
    exact pow_pos (norm_pos_iff.mpr hu_ne) 2
  nlinarith

private noncomputable def e0 : E4 := WithLp.toLp 2 ![1, 0, 0, 0]

private lemma norm_e0 : ‖e0‖ = 1 := by
  have hsq : ‖e0‖ ^ 2 = 1 := by
    rw [norm_sq_E4]
    simp [e0]
  nlinarith [norm_nonneg e0]

private lemma a_zero : a 0 = 1 := by
  unfold a
  have hmem : 1 ∈ {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 0 X} := by
    refine ⟨{e0}, card_singleton _, ?_⟩
    refine isSphericalDesign_of_monomials (fun x hx => by
      rw [mem_singleton.mp hx]; exact norm_e0) (fun d hd => ?_)
    have hd0 : d 0 = 0 := by omega
    have hd1 : d 1 = 0 := by omega
    have hd2 : d 2 = 0 := by omega
    have hd3 : d 3 = 0 := by omega
    simp [ev_monomial_one, hd0, hd1, hd2, hd3, average_one_S3]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ ?_)
  rintro m ⟨X, rfl, hX⟩
  by_contra hlt
  have h0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
  exact not_design_empty 0 (h0 ▸ hX)

private lemma a_one : a 1 = 2 := by
  unfold a
  have hne : e0 ≠ -e0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [e0] at h0
    linarith
  have hmem : 2 ∈ {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 1 X} := by
    refine ⟨{e0, -e0}, card_pair hne, ?_⟩
    refine isSphericalDesign_of_monomials (fun x hx => ?_) (fun d hd => ?_)
    · rcases mem_insert.mp hx with rfl | hx
      · exact norm_e0
      · rw [mem_singleton.mp hx, norm_neg]; exact norm_e0
    · simp only [sum_pair hne, card_pair hne, Nat.cast_ofNat, ev_monomial_one]
      have h0 : d 0 ≤ 1 := by omega
      have h1 : d 1 ≤ 1 := by omega
      have h2 : d 2 ≤ 1 := by omega
      have h3 : d 3 ≤ 1 := by omega
      interval_cases h0v : d 0 <;> interval_cases h1v : d 1 <;>
        interval_cases h2v : d 2 <;> interval_cases h3v : d 3 <;> try omega
      · simp [average_one_S3]
      · simp [e0, average_coord_S3 3]
      · simp [e0, average_coord_S3 2]
      · simp [e0, average_coord_S3 1]
      · simp [e0, average_coord_S3 0]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ ?_)
  rintro m ⟨X, rfl, hX⟩
  by_contra hlt
  have hle : X.card = 0 ∨ X.card = 1 := by omega
  rcases hle with h0 | h1
  · exact not_design_empty 1 (Finset.card_eq_zero.mp h0 ▸ hX)
  · exact not_design_card_one h1 hX

private noncomputable def c5 : ℝ := Real.sqrt 5 / 4

private lemma c5_sq : c5 ^ 2 = 5 / 16 := by
  unfold c5
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma c5_pos : 0 < c5 := by
  unfold c5
  positivity

private noncomputable def v0 : E4 := WithLp.toLp 2 ![0, 0, 0, 1]
private noncomputable def v1 : E4 := WithLp.toLp 2 ![c5, c5, c5, -1 / 4]
private noncomputable def v2 : E4 := WithLp.toLp 2 ![c5, -c5, -c5, -1 / 4]
private noncomputable def v3 : E4 := WithLp.toLp 2 ![-c5, c5, -c5, -1 / 4]
private noncomputable def v4 : E4 := WithLp.toLp 2 ![-c5, -c5, c5, -1 / 4]

private lemma norm_v0 : ‖v0‖ = 1 := by
  have hsq : ‖v0‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [v0]
  nlinarith [norm_nonneg v0]

private lemma norm_v1 : ‖v1‖ = 1 := by
  have hsq : ‖v1‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [v1]; linarith [c5_sq]
  nlinarith [norm_nonneg v1]

private lemma norm_v2 : ‖v2‖ = 1 := by
  have hsq : ‖v2‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [v2]; linarith [c5_sq]
  nlinarith [norm_nonneg v2]

private lemma norm_v3 : ‖v3‖ = 1 := by
  have hsq : ‖v3‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [v3]; linarith [c5_sq]
  nlinarith [norm_nonneg v3]

private lemma norm_v4 : ‖v4‖ = 1 := by
  have hsq : ‖v4‖ ^ 2 = 1 := by rw [norm_sq_E4]; simp [v4]; linarith [c5_sq]
  nlinarith [norm_nonneg v4]

private lemma v_ne_01 : v0 ≠ v1 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 3; simp [v0, v1] at this; norm_num at this
private lemma v_ne_02 : v0 ≠ v2 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 3; simp [v0, v2] at this; norm_num at this
private lemma v_ne_03 : v0 ≠ v3 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 3; simp [v0, v3] at this; norm_num at this
private lemma v_ne_04 : v0 ≠ v4 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 3; simp [v0, v4] at this; norm_num at this
private lemma v_ne_12 : v1 ≠ v2 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 1; simp [v1, v2] at this; linarith [c5_pos]
private lemma v_ne_13 : v1 ≠ v3 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [v1, v3] at this; linarith [c5_pos]
private lemma v_ne_14 : v1 ≠ v4 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [v1, v4] at this; linarith [c5_pos]
private lemma v_ne_23 : v2 ≠ v3 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [v2, v3] at this; linarith [c5_pos]
private lemma v_ne_24 : v2 ≠ v4 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [v2, v4] at this; linarith [c5_pos]
private lemma v_ne_34 : v3 ≠ v4 := by
  intro h; have := congrFun (congrArg WithLp.ofLp h) 1; simp [v3, v4] at this; linarith [c5_pos]

private noncomputable def simplex5 : Finset E4 := {v0, v1, v2, v3, v4}

private lemma card_simplex5 : simplex5.card = 5 := by
  unfold simplex5
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair v_ne_34]
  · simp [v_ne_23, v_ne_24]
  · simp [v_ne_12, v_ne_13, v_ne_14]
  · simp [v_ne_01, v_ne_02, v_ne_03, v_ne_04]

private lemma sum_simplex5 (g : E4 → ℝ) :
    ∑ x ∈ simplex5, g x = g v0 + g v1 + g v2 + g v3 + g v4 := by
  unfold simplex5
  rw [sum_insert, sum_insert, sum_insert, sum_pair v_ne_34]
  · ring
  · simp [v_ne_23, v_ne_24]
  · simp [v_ne_12, v_ne_13, v_ne_14]
  · simp [v_ne_01, v_ne_02, v_ne_03, v_ne_04]

private lemma a_two : a 2 = 5 := by
  unfold a
  have hmem : 5 ∈ {m : ℕ | ∃ X : Finset E4, X.card = m ∧ IsSphericalDesign 2 X} := by
    refine ⟨simplex5, card_simplex5, ?_⟩
    refine isSphericalDesign_of_monomials (fun x hx => ?_) (fun d hd => ?_)
    · simp only [simplex5, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact norm_v0
      · exact norm_v1
      · exact norm_v2
      · exact norm_v3
      · exact norm_v4
    · rw [sum_simplex5, card_simplex5]
      simp only [Nat.cast_ofNat, ev_monomial_one]
      have h0 : d 0 ≤ 2 := by omega
      have h1 : d 1 ≤ 2 := by omega
      have h2 : d 2 ≤ 2 := by omega
      have h3 : d 3 ≤ 2 := by omega
      interval_cases h0v : d 0 <;> interval_cases h1v : d 1 <;>
        interval_cases h2v : d 2 <;> interval_cases h3v : d 3 <;> try omega
      · simp; norm_num
      · simp [v0, v1, v2, v3, v4, average_coord_S3 3]; ring
      · simp [v0, v1, v2, v3, v4, average_coord_sq_S3 3]; norm_num
      · simp [v0, v1, v2, v3, v4, average_coord_S3 2]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (2 : Fin 4) ≠ 3 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_sq_S3 2]; linarith [c5_sq]
      · simp [v0, v1, v2, v3, v4, average_coord_S3 1]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (1 : Fin 4) ≠ 3 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (1 : Fin 4) ≠ 2 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_sq_S3 1]; linarith [c5_sq]
      · simp [v0, v1, v2, v3, v4, average_coord_S3 0]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (0 : Fin 4) ≠ 3 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (0 : Fin 4) ≠ 2 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_mul_S3 (show (0 : Fin 4) ≠ 1 by decide)]
      · simp [v0, v1, v2, v3, v4, average_coord_sq_S3 0]; linarith [c5_sq]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨5, hmem⟩ ?_)
  rintro m ⟨X, rfl, hX⟩
  by_contra hlt
  exact not_design_two_of_card_le_four (by omega) hX

end OMA_a076870_H1

theorem OMA.solution : OMA.R_oeis_a076870_R1.H1 :=
  ⟨OMA_a076870_H1.a_zero, OMA_a076870_H1.a_one, OMA_a076870_H1.a_two⟩
