import OMAStatements.S_mo_444848

open OMA.S_mo_444848
open MeasureTheory
open scoped InnerProductSpace FourierTransform

namespace OMA.P_mo_444848

noncomputable def U (a : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : ℝ => x - a) (measurePreserving_sub_right volume a)

noncomputable def V (a : ℝ) : S →L[ℂ] S := SchwartzMap.compSubConstCLM ℂ a

lemma inverseU (a : ℝ) (f : H) : U a (U (-a) f) = f := by
  apply Lp.ext
  have h := (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume (-a)))
  filter_upwards [Lp.coeFn_compMeasurePreserving (U (-a) f)
    (measurePreserving_sub_right volume a), h] with x hx hy
  change U a (U (-a) f) x = f x
  change U a (U (-a) f) x = U (-a) f (x-a) at hx
  change U (-a) f (x-a) = f (x-a-(-a)) at hy
  rw [hx, hy]
  congr 1
  ring

lemma U_inner (a : ℝ) (f g : H) : ⟪U a f, g⟫_ℂ = ⟪f, U (-a) g⟫_ℂ := by
  conv_lhs => rw [← inverseU a g]
  exact (U a).inner_map_map _ _

lemma U_V (a : ℝ) (f : S) : U a (f.toLp 2 volume) = (V a f).toLp 2 volume := by
  rfl

lemma D_V (a : ℝ) (f : S) : D (V a f) = V a (D f) := by
  ext x
  simp only [D, V, SchwartzMap.derivCLM_apply, SchwartzMap.compSubConstCLM_apply]
  exact deriv_comp_sub_const _ _ _

lemma F_V (a : ℝ) (f : S) (ξ : ℝ) :
    𝓕 (⇑(V a f)) ξ = ((Real.fourierChar (⟪-a, ξ⟫_ℝ) : Circle) : ℂ) * 𝓕 (⇑f) ξ := by
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    (f ∘ fun x => x - a) ξ = _
  simp only [sub_eq_add_neg]
  rw [VectorFourier.fourierIntegral_comp_add_right]
  rfl

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

noncomputable def test : S :=
  (bump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

lemma test_zero : test 0 = 1 := by
  change (Complex.ofReal (bump 0)) = 1
  rw [bump.one_of_mem_closedBall (by norm_num [bump, Metric.mem_closedBall])]
  simp

lemma test_far (x : ℝ) (hx : (1/2 : ℝ) ≤ |x|) : test x = 0 := by
  change (Complex.ofReal (bump x)) = 0
  rw [bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using hx)]
  simp

noncomputable def bad : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun x => (↑(x⁻¹) : ℂ))

lemma bad_meas : AEStronglyMeasurable bad volume :=
  ((Complex.continuous_ofReal.measurable.comp measurable_id.inv).indicator measurableSet_Ioi).aestronglyMeasurable

lemma bad_norm (x : ℝ) : ‖bad x‖ = (Set.Ioi (1 : ℝ)).indicator (fun x => x⁻¹) x := by
  by_cases h : x ∈ Set.Ioi (1 : ℝ)
  · have hx : 0 ≤ x := le_of_lt (lt_trans zero_lt_one h)
    simp [bad, h, hx]
  · simp [bad, h]

lemma bad_L2 : MemLp bad 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm bad_meas]
  simp_rw [bad_norm]
  have h : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  apply (h.integrable_indicator measurableSet_Ioi).congr
  filter_upwards with x
  by_cases hx : x ∈ Set.Ioi (1 : ℝ)
  · simp [hx, show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by linarith [show 1 < x from hx] : 0 ≤ x), Real.rpow_natCast, inv_pow]
  · simp [hx]

lemma bad_not_L1 : ¬ Integrable bad volume := by
  intro hb
  have h := hb.norm
  simp_rw [bad_norm] at h
  rw [integrable_indicator_iff measurableSet_Ioi] at h
  have h' : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioi 1) := by
    simpa [Real.rpow_neg_one] using h
  have := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) (t := 1) zero_lt_one).mp h'
  linarith

lemma basis_bad : ∃ (w : Set H) (b : HilbertBasis w ℂ H) (i : w),
    Countable w ∧ ¬ Integrable (fun x : ℝ => ⟪b i x, (2 : ℂ)⟫_ℂ) volume := by
  let v := bad_L2.toLp bad
  have hv : ¬ Integrable (⇑v) volume := fun h => bad_not_L1 (h.congr bad_L2.coeFn_toLp)
  have hn : v ≠ 0 := by
    intro h
    apply hv
    rw [h]
    exact (integrable_zero ℝ ℂ volume).congr (Lp.coeFn_zero ℂ 2 volume).symm
  let c : ℂ := (↑‖v‖)⁻¹
  have hc : c ≠ 0 := by simp [c, hn]
  let z := c • v
  have hz : ‖z‖ = 1 := by simp [z, c, norm_smul, norm_inv, Complex.norm_real, hn, abs_of_nonneg (norm_nonneg v)]
  have ho : Orthonormal ℂ ((↑) : ({z} : Set H) → H) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    have hi : (i : H) = z := i.property
    rw [hi, hz]
  obtain ⟨w, b, hw, hb⟩ := ho.exists_hilbertBasis_extension
  let i : w := ⟨z, hw (Set.mem_singleton z)⟩
  have hi : b i = z := congrFun hb i
  refine ⟨w,b,i,?_,?_⟩
  · letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
    apply Pairwise.countable_of_isOpen_disjoint (s := fun j : w => Metric.ball (b j) (1/2))
    · intro j k hjk
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hd := dist_triangle (b j) x (b k)
      have hn := b.orthonormal.norm_eq_one j
      have hm := b.orthonormal.norm_eq_one k
      have hh := b.orthonormal.inner_eq_zero hjk
      have hs := norm_sub_sq (𝕜 := ℂ) (b j) (b k)
      rw [hn, hm, hh] at hs
      simp at hs
      rw [Metric.mem_ball, dist_comm] at hx
      rw [Metric.mem_ball] at hy
      rw [dist_eq_norm] at hd
      nlinarith [norm_nonneg (b j - b k)]
    · intro j; exact Metric.isOpen_ball
    · intro j; exact ⟨b j, Metric.mem_ball_self (by norm_num)⟩
  · intro h
    rw [hi] at h
    have hnorm := h.norm
    have hnorm' : Integrable (fun x => (2 * ‖c‖) * ‖v x‖) volume := by
      apply hnorm.congr
      filter_upwards [Lp.coeFn_smul c v] with x hx
      change ‖⟪z x, (2 : ℂ)⟫_ℂ‖ = _
      rw [show z x = c * v x from hx]
      simp [Complex.inner, norm_mul]
      ring
    apply hv
    apply (integrable_norm_iff (Lp.aestronglyMeasurable v)).mp
    apply (hnorm'.const_mul (2 * ‖c‖)⁻¹).congr
    filter_upwards with x
    have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    field_simp

end OMA.P_mo_444848

open OMA.P_mo_444848

theorem OMA.solution : type_of% @OMA.S_mo_444848.main := by
  classical
  let A : H →L[ℂ] H := (U 1).toContinuousLinearMap + (U (-1)).toContinuousLinearMap
  let T : S →L[ℂ] S := V 1 + V (-1)
  let m : ℝ → ℂ := fun ξ => (Real.fourierChar ⟪(-1 : ℝ), ξ⟫_ℝ : Circle) +
    (Real.fourierChar ⟪(1 : ℝ), ξ⟫_ℝ : Circle)
  have hA (f : S) : A (f.toLp 2 volume) = (T f).toLp 2 volume := by
    change U 1 (f.toLp 2 volume) + U (-1) (f.toLp 2 volume) = _
    rw [U_V, U_V]
    exact ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _).symm
  refine ⟨A,T,m,?_,hA,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro f g
    change ⟪U 1 f + U (-1) f, g⟫_ℂ = ⟪f, U 1 g + U (-1) g⟫_ℂ
    simp [inner_add_left, inner_add_right, U_inner, add_comm]
  · intro f
    simp [T, D_V]
  · intro f ξ
    change 𝓕 (⇑(V 1 f + V (-1) f)) ξ = _
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_add]
    simp [m, SchwartzMap.fourier_coe, F_V]
    ring
  · refine ⟨test, test_far 1 (by norm_num), ?_⟩
    change test (1-1) + test (1-(-1)) ≠ 0
    rw [sub_self, test_zero, test_far _ (by norm_num)]
    norm_num
  · intro h
    have hh := congrFun (congrArg DFunLike.coe h) test
    change oneWave test = 0 at hh
    change (∫ x, (↑(bump x) : ℂ)) = 0 at hh
    rw [integral_complex_ofReal] at hh
    exact (ne_of_gt (bump.integral_pos (μ := volume))) (by exact_mod_cast hh)
  · rw [memLp_const_iff (by norm_num) (by simp)]
    simp [Real.volume_univ]
  · intro f
    change (∫ x, V 1 f x + V (-1) f x) = 2 * ∫ x, f x
    rw [integral_add (V 1 f).integrable (V (-1) f).integrable]
    change (∫ x, f (x - 1)) + (∫ x, f (x - (-1))) = _
    rw [integral_sub_right_eq_self, integral_sub_right_eq_self]
    ring
  · obtain ⟨w,b,i,hw,hi⟩ := basis_bad
    refine ⟨w,b,i,hw,fun f => b.hasSum_repr _,?_ ,hi⟩
    intro f j
    rw [hA, b.repr_apply_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(T f).coeFn_toLp 2 volume] with x hx
    rw [hx]
