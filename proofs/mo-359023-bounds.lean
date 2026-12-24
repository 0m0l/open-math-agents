import OMAStatements.S_mo_359023_bounds

open OMA.S_mo_359023_bounds
open Matrix MeasureTheory
open scoped ComplexOrder

namespace P
variable {n : ℕ}

noncomputable def N (x : Fin n → ℂ) : ℝ := √(∑ i, ‖x i‖ ^ 2)

lemma star_dot_self (x : Fin n → ℂ) : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sq_pos_of_ne {v : Fin n → ℂ} (hv : v ≠ 0) : 0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, by
    have : v i ≠ 0 := hi
    positivity⟩

/-- rank one perturbation of the identity -/
noncomputable def R (v : Fin n → ℂ) (ω : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + ((ω - 1) / (star v ⬝ᵥ v)) • vecMulVec v (star v)

lemma R_mem (v : Fin n → ℂ) (hv : v ≠ 0) (ω : ℂ) (hω : ‖ω‖ = 1) :
    R v ω ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff']
  have h0 : star v ⬝ᵥ v ≠ 0 := by
    rw [star_dot_self]
    exact_mod_cast (sq_pos_of_ne hv).ne'
  have hr : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    rw [star_dot_self]; simp
  have hs : star (vecMulVec v (star v)) = vecMulVec v (star v) := by
    ext i j
    simp [vecMulVec_apply, star_apply, mul_comm]
  have hm : vecMulVec v (star v) * vecMulVec v (star v)
      = (star v ⬝ᵥ v) • vecMulVec v (star v) := by
    ext i j
    rw [Matrix.smul_apply, mul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
    simp only [vecMulVec_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hw : star ω * ω = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp
  unfold R
  rw [star_add, star_one, star_smul, hs, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
    smul_mul_smul_comm, hm, smul_smul, add_assoc, ← add_smul, ← add_smul]
  have : (ω - 1) / (star v ⬝ᵥ v) + (star ((ω - 1) / (star v ⬝ᵥ v)) +
      star ((ω - 1) / (star v ⬝ᵥ v)) * ((ω - 1) / (star v ⬝ᵥ v)) * (star v ⬝ᵥ v)) = 0 := by
    rw [star_div₀, hr, star_sub, star_one]
    field_simp
    linear_combination hw
  rw [this, zero_smul, add_zero]

lemma R_mulVec (v x : Fin n → ℂ) (ω : ℂ) :
    R v ω *ᵥ x = x + ((ω - 1) / (star v ⬝ᵥ v) * (star v ⬝ᵥ x)) • v := by
  unfold R
  rw [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext i
  simp [mul_comm, mul_left_comm]

lemma exists_unitary (x y : Fin n → ℂ) (h : N x = N y) :
    ∃ V ∈ unitaryGroup (Fin n) ℂ, V *ᵥ x = y := by
  by_cases hxy : x = y
  · exact ⟨1, one_mem _, by simp [hxy]⟩
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hN : star x ⬝ᵥ x = star y ⬝ᵥ y := by
    rw [star_dot_self, star_dot_self]
    unfold N at h
    rw [Real.sqrt_inj (by positivity) (by positivity)] at h
    rw [h]
  set z := star (x - y) ⬝ᵥ x with hz
  have hc : star z = star x ⬝ᵥ (x - y) := by
    rw [hz, dotProduct_comm (star x)]
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hvv : star (x - y) ⬝ᵥ (x - y) = z + star z := by
    rw [hc, hz]
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    linear_combination -hN
  have hvne : star (x - y) ⬝ᵥ (x - y) ≠ 0 := by
    rw [star_dot_self]
    exact_mod_cast (sq_pos_of_ne hv).ne'
  have hz0 : z ≠ 0 := by
    rintro h0
    rw [h0] at hvv
    rw [star_zero, add_zero] at hvv
    exact hvne hvv
  refine ⟨R (x - y) (-(star z / z)), R_mem _ hv _ ?_, ?_⟩
  · rw [norm_neg, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hz0)]
  · rw [R_mulVec, ← hz]
    have : (-(star z / z) - 1) / (star (x - y) ⬝ᵥ (x - y)) * z = -1 := by
      rw [hvv] at hvne ⊢
      field_simp
      ring
    rw [this]; simp

lemma transpose_mem {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ) :
    Vᵀ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff] at hV
  rw [mem_unitaryGroup_iff']
  have := congrArg Matrix.transpose hV
  rw [transpose_mul, transpose_one] at this
  rw [← this]; rfl

instance : CompactSpace (unitaryGroup (Fin n) ℂ) := by
  suffices h : IsCompact (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) from
    isCompact_iff_compactSpace.mp h
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.normedSpace
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) = {U | U * star U = 1} := by
      ext U; exact mem_unitaryGroup_iff
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun U hU => ?_⟩
    rw [mem_closedBall_zero_iff]
    exact entrywise_sup_norm_bound_of_unitary hU


lemma N_mulVec {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (x : Fin n → ℂ) : N (V *ᵥ x) = N x := by
  have h : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
    have : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hV
    rw [this, vecMul_one]
  rw [star_dot_self, star_dot_self] at h
  unfold N
  rw [Complex.ofReal_inj.mp h]

lemma N_vecMul {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (x : Fin n → ℂ) : N (x ᵥ* V) = N x := by
  rw [← mulVec_transpose]; exact N_mulVec (transpose_mem hV) x

lemma N_nonneg (x : Fin n → ℂ) : 0 ≤ N x := Real.sqrt_nonneg _

lemma N_smul (c : ℂ) (x : Fin n → ℂ) : N (c • x) = ‖c‖ * N x := by
  unfold N
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma sum_le_N (x : Fin n → ℂ) : ∑ i, ‖x i‖ ≤ √(n : ℝ) * N x := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => ‖x i‖)
  simpa [N] using this

lemma N_eq_norm (x : Fin n → ℂ) : N x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]; rfl

lemma continuous_N : Continuous (N : (Fin n → ℂ) → ℝ) := by
  unfold N; fun_prop

section radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma radial (ν : Measure E) [ν.IsAddHaarMeasure] (hn : 1 ≤ n)
    (hd : Module.finrank ℝ E = 2 * n) :
    0 < ∫ x, Real.exp (-‖x‖ ^ 2) ∂ν ∧
    (∫ x, ‖x‖ * Real.exp (-‖x‖ ^ 2) ∂ν) * Real.Gamma n =
      Real.Gamma (n + 1 / 2) * ∫ x, Real.exp (-‖x‖ ^ 2) ∂ν := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hV : 0 < ν.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos ν 0 one_pos).ne' measure_ball_lt_top.ne
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e0 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * n - 1) • Real.exp (-y ^ 2) = 1 / 2 * Real.Gamma n := by
    have := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * n - 1) two_pos (by linarith)
    rw [show ((2 : ℝ) * n - 1 + 1) / 2 = n by ring] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast y (2 * n - 1), Nat.cast_sub (by omega)]
    norm_num
  have e1 : ∫ y in Set.Ioi (0 : ℝ), y ^ (2 * n - 1) • (y * Real.exp (-y ^ 2)) =
      1 / 2 * Real.Gamma (n + 1 / 2) := by
    have := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2 * n) two_pos (by linarith)
    rw [show ((2 : ℝ) * n + 1) / 2 = n + 1 / 2 by ring] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega,
      ← Real.rpow_natCast y (2 * n)]
    norm_num
  have h0 := integral_fun_norm_addHaar ν (fun y : ℝ => Real.exp (-y ^ 2))
  have h1 := integral_fun_norm_addHaar ν (fun y : ℝ => y * Real.exp (-y ^ 2))
  rw [hd, e0] at h0
  rw [hd, e1] at h1
  have hG : 0 < Real.Gamma n := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · rw [h0, nsmul_eq_mul, smul_eq_mul]
    have : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    positivity
  · rw [h0, h1]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

end radial

/-- Gaussian weight -/
noncomputable def w (z : Fin n → ℂ) : ℝ := Real.exp (-(N z) ^ 2)

lemma continuous_w : Continuous (w : (Fin n → ℂ) → ℝ) := by
  unfold w; have := continuous_N (n := n); fun_prop

lemma w_pos (z : Fin n → ℂ) : 0 < w z := Real.exp_pos _

lemma pi_radial (hn : 1 ≤ n) :
    0 < ∫ z : Fin n → ℂ, w z ∧
    (∫ z : Fin n → ℂ, N z * w z) * Real.Gamma n =
      Real.Gamma (n + 1 / 2) * ∫ z : Fin n → ℂ, w z := by
  let L : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm
  have : (Measure.map L (volume : Measure (Fin n → ℂ))).IsAddHaarMeasure :=
    L.isAddHaarMeasure_map _
  have hd : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [← L.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  have := radial (Measure.map L (volume : Measure (Fin n → ℂ))) hn hd
  have hL : ∀ z, ‖L z‖ = N z := fun z => (N_eq_norm z).symm
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [hemb.integral_map, hemb.integral_map] at this
  simpa only [hL, w] using this

lemma w_eq_prod (z : Fin n → ℂ) : w z = ∏ k, Real.exp (-‖z k‖ ^ 2) := by
  unfold w N
  rw [Real.sq_sqrt (by positivity), ← Real.exp_sum, Finset.sum_neg_distrib]

lemma coord (i : Fin n) :
    ∫ z : Fin n → ℂ, ‖z i‖ * w z = Real.Gamma (3 / 2) * ∫ z : Fin n → ℂ, w z := by
  have hC := (radial (E := ℂ) volume le_rfl (by simp [Complex.finrank_real_complex])).2
  rw [Nat.cast_one, Real.Gamma_one, mul_one, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hC
  have h0 : ∫ z : Fin n → ℂ, w z = ∏ _k : Fin n, ∫ x : ℂ, Real.exp (-‖x‖ ^ 2) := by
    simp only [w_eq_prod]
    exact integral_fintype_prod_volume_eq_prod (fun _ (x : ℂ) => Real.exp (-‖x‖ ^ 2))
  have h1 : ∫ z : Fin n → ℂ, ‖z i‖ * w z =
      ∏ k : Fin n, ∫ x : ℂ, (if k = i then ‖x‖ else 1) * Real.exp (-‖x‖ ^ 2) := by
    rw [← integral_fintype_prod_volume_eq_prod
      (fun k (x : ℂ) => (if k = i then ‖x‖ else 1) * Real.exp (-‖x‖ ^ 2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [w_eq_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have h2 : ∀ k : Fin n, ∫ x : ℂ, (if k = i then ‖x‖ else 1) * Real.exp (-‖x‖ ^ 2) =
      (if k = i then Real.Gamma (3 / 2) else 1) * ∫ x : ℂ, Real.exp (-‖x‖ ^ 2) := by
    intro k
    split_ifs
    · exact hC
    · simp
  rw [h1, h0, Finset.prod_congr rfl fun k _ => h2 k, Finset.prod_mul_distrib]
  simp

lemma pi_invariant {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (hn : 1 ≤ n) (g : (Fin n → ℂ) → ℝ) (hg : Continuous g) :
    ∫ z : Fin n → ℂ, g (z ᵥ* V) = ∫ z : Fin n → ℂ, g z := by
  let f : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (Matrix.vecMulLinear V).restrictScalars ℝ
  let f' : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (Matrix.vecMulLinear (star V)).restrictScalars ℝ
  have hff : f ∘ₗ f' = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change (x ᵥ* star V) ᵥ* V = x
    rw [vecMul_vecMul, mem_unitaryGroup_iff'.mp hV, vecMul_one]
  have hdet : LinearMap.det f ≠ 0 := by
    intro h
    have := congrArg LinearMap.det hff
    rw [LinearMap.det_comp, h, zero_mul, LinearMap.det_id] at this
    exact zero_ne_one this
  have hf : ∀ z, f z = z ᵥ* V := fun z => rfl
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have key : ∀ g : (Fin n → ℂ) → ℝ, Continuous g →
      ∫ z : Fin n → ℂ, g (z ᵥ* V) = |(LinearMap.det f)⁻¹| * ∫ z : Fin n → ℂ, g z := by
    intro g hg
    have h1 : ∫ z, g z ∂(Measure.map f volume) = ∫ z : Fin n → ℂ, g (f z) :=
      integral_map hfc.measurable.aemeasurable hg.aestronglyMeasurable
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at h1
    exact h1.symm
  have hk := key w continuous_w
  have h0 := (pi_radial hn).1
  have hw : ∀ z : Fin n → ℂ, w (z ᵥ* V) = w z := fun z => by unfold w; rw [N_vecMul hV]
  simp only [hw] at hk
  have h1 : |(LinearMap.det f)⁻¹| = 1 := by
    have : (|(LinearMap.det f)⁻¹| - 1) * ∫ z : Fin n → ℂ, w z = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h h0.ne'
  rw [key g hg, h1, one_mul]

/-- the unitary group as a type -/
abbrev G (n : ℕ) : Type := ↥(unitaryGroup (Fin n) ℂ)

noncomputable instance : MeasurableSpace (G n) := borel _
instance : BorelSpace (G n) := ⟨rfl⟩

/-- normalized Haar measure on the unitary group -/
noncomputable def haarU (n : ℕ) : Measure (G n) := Measure.haarMeasure ⊤

instance : (haarU n).IsHaarMeasure := by unfold haarU; infer_instance
instance : IsProbabilityMeasure (haarU n) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (G n)))
  simpa [haarU] using this⟩

noncomputable def F (x : Fin n → ℂ) (V : G n) : ℝ := ∑ t, ‖(x ᵥ* V.1) t‖

lemma continuous_F_comp {X : Type*} [TopologicalSpace X] {g : X → Fin n → ℂ} {v : X → G n}
    (hg : Continuous g) (hv : Continuous v) : Continuous (fun p => F (g p) (v p)) := by
  have hv' : Continuous (fun V : G n => (V.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_induced_dom
  have hv2 : Continuous (fun p => ((v p).1 : Matrix (Fin n) (Fin n) ℂ)) := hv'.comp hv
  unfold F
  refine continuous_finsetSum _ fun t _ => Continuous.norm ?_
  simp only [vecMul, dotProduct]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp hg).mul
    ((continuous_apply t).comp ((continuous_apply i).comp hv2))

lemma continuous_F : Continuous (fun p : (Fin n → ℂ) × G n => F p.1 p.2) :=
  continuous_F_comp continuous_fst continuous_snd

lemma F_nonneg (x : Fin n → ℂ) (V : G n) : 0 ≤ F x V :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma F_le (x : Fin n → ℂ) (V : G n) : F x V ≤ √(n : ℝ) * N x := by
  have := sum_le_N (x ᵥ* V.1)
  rwa [N_vecMul V.2] at this

noncomputable def Φ (x : Fin n → ℂ) : ℝ := ∫ V, F x V ∂(haarU n)

lemma Φ_inv (x : Fin n → ℂ) (W : G n) : Φ (x ᵥ* W.1) = Φ x := by
  unfold Φ
  rw [← integral_mul_left_eq_self (μ := haarU n) (fun V => F x V) W]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [F, vecMul_vecMul]
  rfl

lemma Φ_smul (c : ℂ) (x : Fin n → ℂ) : Φ (c • x) = ‖c‖ * Φ x := by
  unfold Φ
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [F, smul_vecMul, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

lemma Φ_hom (hn : 1 ≤ n) : ∃ c : ℝ, ∀ x : Fin n → ℂ, Φ x = c * N x := by
  let e : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
  have he : N e = 1 := by
    unfold N
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [e]
    · intro b _ hb; simp [e, Pi.single_eq_of_ne hb]
    · simp
  refine ⟨Φ e, fun x => ?_⟩
  obtain ⟨V, hV, hVx⟩ := exists_unitary (((N x : ℝ) : ℂ) • e) x (by
    rw [N_smul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (N_nonneg x)])
  rw [← vecMul_transpose] at hVx
  have := Φ_inv (((N x : ℝ) : ℂ) • e) ⟨Vᵀ, transpose_mem hV⟩
  simp only at this
  rw [hVx, Φ_smul, Complex.norm_real, Real.norm_of_nonneg (N_nonneg x)] at this
  rw [this, mul_comm]

/-- the explicit constant -/
noncomputable def κ (n : ℕ) : ℝ := n * Real.Gamma n * Real.Gamma (3 / 2) / Real.Gamma (n + 1 / 2)

lemma integrable_Nw (hn : 1 ≤ n) : Integrable (fun z : Fin n → ℂ => N z * w z) := by
  refine Integrable.of_integral_ne_zero ?_
  intro h
  have := (pi_radial hn).2
  rw [h, zero_mul] at this
  have h1 : 0 < Real.Gamma (n + 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  exact (mul_pos h1 (pi_radial hn).1).ne this

lemma Φ_eq (hn : 1 ≤ n) (x : Fin n → ℂ) : Φ x = κ n * N x := by
  obtain ⟨c, hc⟩ := Φ_hom hn
  have hI := integrable_Nw hn
  have hint : Integrable (Function.uncurry fun (z : Fin n → ℂ) (V : G n) => F z V * w z)
      (volume.prod (haarU n)) := by
    refine Integrable.mono' ((hI.const_mul √(n : ℝ)).comp_fst (haarU n)) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      exact continuous_F.mul (continuous_w.comp continuous_fst)
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg (F_nonneg _ _) (w_pos _).le), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (F_le _ _) (w_pos _).le
  have hswap := integral_integral_swap hint
  have hL : ∀ z : Fin n → ℂ, ∫ V, F z V * w z ∂(haarU n) = c * (N z * w z) := by
    intro z
    rw [integral_mul_const, ← mul_assoc, ← hc z]; rfl
  have hR : ∀ V : G n, ∫ z : Fin n → ℂ, F z V * w z =
      n * (Real.Gamma (3 / 2) * ∫ z : Fin n → ℂ, w z) := by
    intro V
    have h1 : ∀ z : Fin n → ℂ, F z V * w z =
        (fun y : Fin n → ℂ => (∑ t, ‖y t‖) * w y) (z ᵥ* V.1) := by
      intro z
      simp only [F, w, N_vecMul V.2]
    simp only [h1]
    rw [pi_invariant V.2 hn (fun y : Fin n → ℂ => (∑ t, ‖y t‖) * w y)
      (by have := continuous_w (n := n); fun_prop)]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum]
    · simp only [coord]
      simp
    · intro i _
      refine Integrable.mono' hI ?_ ?_
      · have := continuous_w (n := n)
        exact Continuous.aestronglyMeasurable (by fun_prop)
      · refine Filter.Eventually.of_forall fun z => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (w_pos _).le)]
        refine mul_le_mul_of_nonneg_right ?_ (w_pos _).le
        unfold N
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i))
  simp only [hL, hR] at hswap
  rw [integral_const_mul] at hswap
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hswap
  have h2 := (pi_radial hn).2
  have h3 := (pi_radial hn).1
  have h4 : 0 < Real.Gamma (n + 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by positivity)
  rw [hc x]
  congr 1
  unfold κ
  rw [eq_div_iff h4.ne']
  have : (c * Real.Gamma (n + 1 / 2 : ℝ) - n * Real.Gamma n * Real.Gamma (3 / 2)) *
      ∫ z : Fin n → ℂ, w z = 0 := by
    linear_combination Real.Gamma n * hswap - c * h2
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h h3.ne'

lemma Gamma32 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

lemma gamma_mid {s : ℝ} (hs : 0 < s) :
    Real.Gamma (s + 1 / 2) ^ 2 ≤ s * Real.Gamma s ^ 2 := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := s) (t := s + 1)
    (a := 1 / 2) (b := 1 / 2) hs (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show 1 / 2 * s + 1 / 2 * (s + 1) = s + 1 / 2 by ring, Real.Gamma_add_one hs.ne',
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hg := Real.Gamma_pos_of_pos hs
  have hg' : 0 < Real.Gamma (s + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  calc Real.Gamma (s + 1 / 2) ^ 2 ≤ (√(Real.Gamma s) * √(s * Real.Gamma s)) ^ 2 := by gcongr
    _ = s * Real.Gamma s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg.le, Real.sq_sqrt (by positivity)]; ring

lemma κ_lower (hn : 1 ≤ n) : √Real.pi / 2 * √(n : ℝ) ≤ κ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 0 < Real.Gamma n := Real.Gamma_pos_of_pos (by linarith)
  have hh : 0 < Real.Gamma (n + 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have h := gamma_mid (s := n) (by linarith)
  have h2 : Real.Gamma (n + 1 / 2 : ℝ) ≤ √(n : ℝ) * Real.Gamma n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]; exact h
  unfold κ
  rw [Gamma32, le_div_iff₀ hh]
  have h3 : √(n : ℝ) * Real.Gamma (n + 1 / 2 : ℝ) ≤ n * Real.Gamma n := by
    calc _ ≤ √(n : ℝ) * (√(n : ℝ) * Real.Gamma n) := by gcongr
      _ = n * Real.Gamma n := by rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]
  have h4 : 0 ≤ √Real.pi / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

lemma κ_upper (hn : 1 ≤ n) : κ n * √((n : ℝ) - 1 / 2) ≤ √Real.pi / 2 * n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg : 0 < Real.Gamma n := Real.Gamma_pos_of_pos (by linarith)
  have hh : 0 < Real.Gamma (n + 1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by linarith)
  have h := gamma_mid (s := (n : ℝ) - 1 / 2) (by linarith)
  have h1 := Real.Gamma_add_one (s := (n : ℝ) - 1 / 2) (by linarith)
  rw [show (n : ℝ) - 1 / 2 + 1 = n + 1 / 2 by ring] at h1
  rw [show (n : ℝ) - 1 / 2 + 1 / 2 = n by ring] at h
  have h2 : √((n : ℝ) - 1 / 2) * Real.Gamma n ≤ Real.Gamma (n + 1 / 2 : ℝ) := by
    refine le_of_sq_le_sq ?_ hh.le
    rw [mul_pow, Real.sq_sqrt (by linarith), h1]
    nlinarith
  unfold κ
  rw [Gamma32, div_mul_eq_mul_div, div_le_iff₀ hh]
  have h4 : 0 ≤ √Real.pi / 2 * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 h4]

lemma colNorm_eq (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : colNorm A j = N (fun i => A i j) :=
  rfl

lemma entryNorm_eq (U A : Matrix (Fin n) (Fin n) ℂ) :
    entryNorm (U * A) = ∑ j, ∑ i, ‖(U *ᵥ (fun k => A k j)) i‖ := by
  unfold entryNorm
  rw [Finset.sum_comm]
  rfl

lemma entryNorm_le {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : entryNorm (U * A) ≤ √(n : ℝ) * ∑ j, colNorm A j := by
  rw [entryNorm_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [colNorm_eq, ← N_mulVec hU]
  exact sum_le_N _

lemma M_greatest (A : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest {x : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, x = entryNorm (U * A)} (M A) := by
  have hv : Continuous (fun V : G n => (V.1 : Matrix (Fin n) (Fin n) ℂ)) := continuous_induced_dom
  have hc : Continuous (fun V : G n => entryNorm (V.1 * A)) := by
    have h1 : Continuous (fun B : Matrix (Fin n) (Fin n) ℂ => entryNorm (B * A)) := by
      unfold entryNorm
      fun_prop
    exact h1.comp hv
  obtain ⟨U, -, hU⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := G n)) hc.continuousOn
  have hg : IsGreatest {x : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, x = entryNorm (U * A)}
      (entryNorm (U.1 * A)) := by
    refine ⟨⟨U.1, U.2, rfl⟩, ?_⟩
    rintro x ⟨V, hV, rfl⟩
    have h2 := isMaxOn_iff.mp hU ⟨V, hV⟩ (Set.mem_univ _)
    exact h2
  have : M A = entryNorm (U.1 * A) := hg.csSup_eq
  rw [this]; exact hg

lemma le_M {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : entryNorm (V * A) ≤ M A := (M_greatest A).2 ⟨V, hV, rfl⟩

lemma M_le {A : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (h : ∀ V ∈ unitaryGroup (Fin n) ℂ, entryNorm (V * A) ≤ c) : M A ≤ c := by
  obtain ⟨V, hV, h1⟩ := (M_greatest A).1
  rw [h1]; exact h V hV

lemma continuous_F' (x : Fin n → ℂ) : Continuous (fun V : G n => F x V) :=
  continuous_F_comp continuous_const continuous_id

lemma integrable_F (x : Fin n → ℂ) : Integrable (fun V : G n => F x V) (haarU n) :=
  (continuous_F' x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma lower (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ) : κ n * ∑ j, colNorm A j ≤ M A := by
  have h1 : ∫ V : G n, ∑ j, F (fun i => A i j) V ∂(haarU n) = κ n * ∑ j, colNorm A j := by
    rw [integral_finsetSum _ fun j _ => integrable_F _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Φ_eq hn _
  rw [← h1]
  have h2 : ∫ _V : G n, M A ∂(haarU n) = M A := by simp
  rw [← h2]
  refine integral_mono (integrable_finsetSum _ fun j _ => integrable_F _) (integrable_const _) ?_
  intro V
  have := le_M (transpose_mem V.2) A
  rw [entryNorm_eq] at this
  simpa only [F, mulVec_transpose] using this

/-- the discrete Fourier matrix -/
lemma dft (hn : 1 ≤ n) : ∃ U ∈ unitaryGroup (Fin n) ℂ, ∀ i j, ‖U i j‖ = (√(n : ℝ))⁻¹ := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hζ := Complex.isPrimitiveRoot_exp n hn0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one hn0
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  have hstar : star ζ = ζ⁻¹ := by
    rw [RCLike.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hζn]; simp
  refine ⟨Matrix.of fun i j => ((√(n : ℝ))⁻¹ : ℝ) * ζ ^ ((i : ℕ) * (j : ℕ)), ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i k
    rw [mul_apply]
    have h1 : ∀ j : Fin n, (Matrix.of (fun i j : Fin n =>
          (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * ζ ^ ((i : ℕ) * (j : ℕ)))) i j *
        (star (Matrix.of (fun i j : Fin n =>
          (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * ζ ^ ((i : ℕ) * (j : ℕ))))) j k =
        ((n : ℂ))⁻¹ * (ζ ^ (i : ℕ) * (ζ ^ (k : ℕ))⁻¹) ^ (j : ℕ) := by
      intro j
      rw [star_apply, of_apply, of_apply, star_mul, star_pow, hstar, RCLike.star_def,
        Complex.conj_ofReal]
      have h2 : (((√(n : ℝ))⁻¹ : ℝ) : ℂ) * (((√(n : ℝ))⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hnR.le]; simp
      rw [← h2, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun j => (ζ ^ (i : ℕ) * (ζ ^ (k : ℕ))⁻¹) ^ j) n]
    by_cases hik : i = k
    · subst hik
      rw [mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
      have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
      simp [this]
    · rw [one_apply_ne hik]
      have hne : ζ ^ (i : ℕ) * (ζ ^ (k : ℕ))⁻¹ ≠ 1 := by
        intro h
        rw [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h
        exact hik (Fin.ext (hζ.pow_inj i.2 k.2 h))
      have hpow : (ζ ^ (i : ℕ) * (ζ ^ (k : ℕ))⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (i : ℕ), mul_comm (k : ℕ), pow_mul,
          pow_mul, hζ.pow_eq_one]
        simp
      rw [geom_sum_eq hne, hpow]
      simp
  · intro i j
    rw [of_apply, norm_mul, norm_pow, hζn, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

lemma colNorm_one (j : Fin n) : colNorm (1 : Matrix (Fin n) (Fin n) ℂ) j = 1 := by
  unfold colNorm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [one_apply_ne hi]
  · simp

lemma upper_attained (hn : 1 ≤ n) :
    M (1 : Matrix (Fin n) (Fin n) ℂ) = √(n : ℝ) * ∑ j, colNorm (1 : Matrix (Fin n) (Fin n) ℂ) j := by
  refine le_antisymm (M_le fun V hV => entryNorm_le hV _) ?_
  obtain ⟨U, hU, h⟩ := dft hn
  refine le_trans (le_of_eq ?_) (le_M hU 1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [colNorm_one, entryNorm, mul_one, h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 := Real.mul_self_sqrt hnR.le
  have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnR
  field_simp
  nlinarith

lemma F_smul (c : ℂ) (x : Fin n → ℂ) (V : G n) : F (c • x) V = ‖c‖ * F x V := by
  simp only [F, smul_vecMul, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

lemma norm_le_N (x : Fin n → ℂ) (i : Fin n) : ‖x i‖ ≤ N x := by
  unfold N
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun i _ => by positivity) (Finset.mem_univ i))

/-- a finite weighted family of unitaries that averages almost like Haar measure -/
lemma net (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (V : ι → G n), (∀ k, 0 ≤ a k) ∧ ∑ k, a k = 1 ∧
      ∀ x : Fin n → ℂ, ∑ k, a k * F x (V k) ≤ (κ n + ε) * N x := by
  let K : Set (Fin n → ℂ) := Metric.closedBall 0 1
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcont : Continuous (fun p : G n × K => F p.2.1 p.1) :=
    continuous_F_comp (continuous_subtype_val.comp continuous_snd) continuous_fst
  let φ : C(G n, C(K, ℝ)) := ContinuousMap.curry ⟨fun p : G n × K => F p.2.1 p.1, hcont⟩
  have hφ : ∀ V x, φ V x = F x.1 V := fun V x => rfl
  have hint : Integrable (fun V => φ V) (haarU n) :=
    φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmem : ∫ V, φ V ∂(haarU n) ∈ closure (convexHull ℝ (Set.range φ)) :=
    (convex_convexHull ℝ _).closure.integral_mem isClosed_closure
      (Filter.Eventually.of_forall fun V =>
        subset_closure (subset_convexHull ℝ _ (Set.mem_range_self V))) hint
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨ι, hι, a, z, ha0, ha1, hz, hab⟩ := mem_convexHull_iff_exists_fintype.mp hb
  choose V hV using hz
  refine ⟨ι, hι, a, V, ha0, ha1, fun x => ?_⟩
  have hball : ∀ y : Fin n → ℂ, N y ≤ 1 → ∑ k, a k * F y (V k) ≤ κ n * N y + ε := by
    intro y hy
    have hyK : y ∈ K := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (norm_le_N y i).trans hy
    have h1 : (∫ V, φ V ∂(haarU n)) ⟨y, hyK⟩ = κ n * N y := by
      rw [ContinuousMap.integral_apply hint, ← Φ_eq hn y]
      rfl
    have h2 : b ⟨y, hyK⟩ = ∑ k, a k * F y (V k) := by
      rw [← hab, ContinuousMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMap.smul_apply, ← hV k, hφ, smul_eq_mul]
    have h3 := (ContinuousMap.dist_apply_le_dist (f := ∫ V, φ V ∂(haarU n)) (g := b)
      ⟨y, hyK⟩).trans hdist.le
    rw [h1, h2, Real.dist_eq] at h3
    linarith [neg_abs_le (κ n * N y - ∑ k, a k * F y (V k))]
  by_cases hx : N x = 0
  · have hx0 : x = 0 := by
      funext i
      have := norm_le_N x i
      rw [hx] at this
      exact norm_le_zero_iff.mp this
    have h4 : ∀ k, F (0 : Fin n → ℂ) (V k) = 0 := by intro k; simp [F]
    rw [hx, hx0]
    simp [h4]
  · have hxp : 0 < N x := lt_of_le_of_ne (N_nonneg x) (Ne.symm hx)
    have hnc : ‖(((N x)⁻¹ : ℝ) : ℂ)‖ = (N x)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hy1 : N ((((N x)⁻¹ : ℝ) : ℂ) • x) = 1 := by
      rw [N_smul, hnc, inv_mul_cancel₀ hx]
    have h5 := hball _ hy1.le
    rw [hy1] at h5
    simp only [F_smul, hnc] at h5
    have h6 : ∑ k, a k * ((N x)⁻¹ * F x (V k)) = (N x)⁻¹ * ∑ k, a k * F x (V k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h6, inv_mul_le_iff₀ hxp] at h5
    linarith

lemma N_col {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ) (t : Fin n) :
    ∑ i, ‖U i t‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) t) t
  rw [one_apply_eq, mul_apply] at h
  have h2 : star (fun i => U i t) ⬝ᵥ (fun i => U i t) = 1 := h
  rw [star_dot_self] at h2
  exact_mod_cast h2

/-- the extremal example for the lower bound -/
lemma example_lower {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ A : Matrix (Fin m) (Fin m) ℂ,
      ∑ j, colNorm A j = r ∧ M A ≤ (κ r + ε) * (√(m : ℝ) * √(r : ℝ)) := by
  obtain ⟨ι, hι, a, V, ha0, ha1, hF⟩ := net hr hε
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at ha1
  let m := Fintype.card (ι × Fin r)
  let e : Fin m ≃ ι × Fin r := (Fintype.equivFin (ι × Fin r)).symm
  obtain ⟨k₀⟩ := hne
  let f : Fin r → Fin m := fun s => e.symm (k₀, s)
  have hf : Function.Injective f := fun s t h => by
    have := e.symm.injective h
    exact (Prod.mk.inj this).2
  have hm : 1 ≤ m := by
    have : 0 < Fintype.card (ι × Fin r) := Fintype.card_pos_iff.mpr ⟨(k₀, ⟨0, hr⟩)⟩
    exact this
  -- sums against functions supported on the range of `f`
  let A : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q =>
    ∑ s, if f s = p then (a (e q).1 : ℂ) * (V (e q).1).1 s (e q).2 else 0
  have hAf : ∀ s q, A (f s) q = (a (e q).1 : ℂ) * (V (e q).1).1 s (e q).2 := by
    intro s q
    simp only [A, Matrix.of_apply]
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'; rw [if_neg fun h => hs' (hf h)]
    · simp
  have hA0 : ∀ p, p ∉ Set.range f → ∀ q, A p q = 0 := by
    intro p hp q
    simp only [A, Matrix.of_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg fun h => hp ⟨s, h⟩]
  have hcol : ∀ q, colNorm A q = a (e q).1 := by
    intro q
    unfold colNorm
    have h1 : ∑ p, ‖A p q‖ ^ 2 = ∑ s, ‖A (f s) q‖ ^ 2 := by
      refine (Fintype.sum_of_injective f hf _ _ ?_ fun _ => rfl).symm
      intro p hp; rw [hA0 p hp q]; simp
    rw [h1]
    simp only [hAf, norm_mul, mul_pow, ← Finset.mul_sum, N_col (V (e q).1).2, mul_one]
    rw [Complex.norm_real, Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg (ha0 _)]
  refine ⟨m, hm, A, ?_, M_le fun U hU => ?_⟩
  · simp only [hcol]
    rw [e.sum_comp (fun p : ι × Fin r => a p.1), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ha1, mul_one]
  · have hrow : ∀ i, ∑ q, ‖(U * A) i q‖ ≤ (κ r + ε) * N (fun s => U i (f s)) := by
      intro i
      have h1 : ∀ q, ‖(U * A) i q‖ =
          a (e q).1 * ‖((fun s => U i (f s)) ᵥ* (V (e q).1).1) (e q).2‖ := by
        intro q
        have h2 : (U * A) i q = ∑ s, U i (f s) * A (f s) q := by
          rw [mul_apply]
          refine (Fintype.sum_of_injective f hf _ _ ?_ fun _ => rfl).symm
          intro p hp; rw [hA0 p hp q, mul_zero]
        have h3 : (U * A) i q =
            (a (e q).1 : ℂ) * ((fun s => U i (f s)) ᵥ* (V (e q).1).1) (e q).2 := by
          rw [h2]
          simp only [hAf, vecMul, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 _)]
      simp only [h1]
      rw [e.sum_comp (fun p : ι × Fin r =>
        a p.1 * ‖((fun s => U i (f s)) ᵥ* (V p.1).1) p.2‖), Fintype.sum_prod_type]
      simp only [← Finset.mul_sum]
      exact hF _
    have hκ : 0 ≤ κ r + ε := by
      have := κ_lower hr
      have h0 : 0 ≤ √Real.pi / 2 * √(r : ℝ) := by positivity
      linarith
    unfold entryNorm
    refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    have h4 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin m => (1 : ℝ))
      (fun i => N (fun s => U i (f s)))
    have h5 : ∑ i, N (fun s => U i (f s)) ^ 2 = r := by
      have : ∀ i, N (fun s => U i (f s)) ^ 2 = ∑ s, ‖U i (f s)‖ ^ 2 := by
        intro i; unfold N; rw [Real.sq_sqrt (by positivity)]
      simp only [this]
      rw [Finset.sum_comm]
      simp only [N_col hU]
      simp
    rw [h5] at h4
    simpa using h4

lemma exists_small_unit (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ IsUnit (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hfin : (spectrum ℂ A).Finite := Matrix.finite_spectrum A
  have hinj : Function.Injective (fun t : ℝ => -(t : ℂ)) := fun s t h => by simpa using h
  have hfin2 : ((fun t : ℝ => -(t : ℂ)) ⁻¹' (spectrum ℂ A)).Finite := hfin.preimage hinj.injOn
  obtain ⟨t, ht, ht2⟩ := (Set.Ioo_infinite hε).exists_notMem_finite hfin2
  refine ⟨t, ht.1, ht.2, ?_⟩
  have h : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-(t : ℂ)) - A) :=
    spectrum.notMem_iff.mp ht2
  have h2 := h.neg
  rw [Algebra.algebraMap_eq_smul_one] at h2
  convert h2 using 1
  rw [neg_smul]; abel

lemma N_add_le (x y : Fin n → ℂ) : N (x + y) ≤ N x + N y := by
  simp only [N_eq_norm]; exact norm_add_le _ _

/-- a lower bound for invertible matrices extends to all matrices -/
lemma extend {c : ℝ} (hc : 0 ≤ c) (hn : 1 ≤ n)
    (h : ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A → c * √(n : ℝ) * ∑ j, colNorm A j ≤ M A)
    (A : Matrix (Fin n) (Fin n) ℂ) : c * √(n : ℝ) * ∑ j, colNorm A j ≤ M A := by
  set I : Matrix (Fin n) (Fin n) ℂ := 1 with hI
  have hM1 : 0 ≤ M I := by
    rw [upper_attained hn]
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _)
  set K := M I + c * √(n : ℝ) * n with hK
  have hK0 : 0 ≤ K := by positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨t, ht0, ht1, hu⟩ := exists_small_unit A (ε := δ / (K + 1)) (by positivity)
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have h1 := h _ hu
  have h2 : M (A + (t : ℂ) • I) ≤ M A + t * M I := by
    refine M_le fun V hV => ?_
    refine le_trans ?_ (add_le_add (le_M hV A) (mul_le_mul_of_nonneg_left (le_M hV I) ht0.le))
    unfold entryNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hnt]
  have h3 : ∀ j, colNorm A j ≤ colNorm (A + (t : ℂ) • I) j + t := by
    intro j
    have h4 : (fun i => A i j) =
        (fun i => (A + (t : ℂ) • I) i j) + (-(t : ℂ)) • (fun i => I i j) := by
      funext i
      simp [Matrix.add_apply, Matrix.smul_apply]
    have h5 := colNorm_one (n := n) j
    rw [colNorm_eq] at h5
    rw [colNorm_eq, colNorm_eq, h4]
    refine (N_add_le _ _).trans ?_
    rw [N_smul, norm_neg, hnt, h5, mul_one]
  have h6 : ∑ j, colNorm A j ≤ ∑ j, colNorm (A + (t : ℂ) • I) j + n * t := by
    refine (Finset.sum_le_sum fun j _ => h3 j).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]; simp
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ c * √(n : ℝ))
  have h8 : t * K ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at ht1
    nlinarith
  rw [hK] at h8
  nlinarith

lemma best_lower {c : ℝ} (h : ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
      c * √(n : ℝ) * ∑ j, colNorm A j ≤ M A) : c ≤ √Real.pi / 2 := by
  have hp : 0 ≤ √Real.pi / 2 := by positivity
  by_contra hlt
  push Not at hlt
  have hc : 0 < c := lt_of_le_of_lt hp hlt
  have key : ∀ r : ℕ, 1 ≤ r → c * √(r : ℝ) ≤ κ r := by
    intro r hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, A, hA, hMA⟩ := example_lower hr hε
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := (extend hc.le hm (h m hm) A).trans hMA
    rw [hA] at h1
    have h2 : 0 < √(m : ℝ) * √(r : ℝ) := by positivity
    have h3 : c * √(m : ℝ) * r = c * √(r : ℝ) * (√(m : ℝ) * √(r : ℝ)) := by
      have := Real.mul_self_sqrt hrR.le
      linear_combination (-(c * √(m : ℝ))) * this
    rw [h3] at h1
    exact le_of_mul_le_mul_right h1 h2
  have key2 : ∀ r : ℕ, 1 ≤ r → c ^ 2 * ((r : ℝ) - 1 / 2) ≤ (√Real.pi / 2) ^ 2 * r := by
    intro r hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 := (mul_le_mul_of_nonneg_right (key r hr) (Real.sqrt_nonneg ((r : ℝ) - 1 / 2))).trans
      (κ_upper hr)
    have h2 : (c * √(r : ℝ) * √((r : ℝ) - 1 / 2)) ^ 2 ≤ (√Real.pi / 2 * r) ^ 2 := by gcongr
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), mul_pow] at h2
    have h3 : (c ^ 2 * ((r : ℝ) - 1 / 2)) * r ≤ ((√Real.pi / 2) ^ 2 * r) * r := by linarith
    exact le_of_mul_le_mul_right h3 (by linarith)
  have hd : 0 < c ^ 2 - (√Real.pi / 2) ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ := exists_nat_gt (c ^ 2 / (c ^ 2 - (√Real.pi / 2) ^ 2))
  rw [div_lt_iff₀ hd] at hr
  have hr1 : 1 ≤ r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this] at hr
    simp at hr
    nlinarith [sq_nonneg c]
  have := key2 r hr1
  nlinarith [sq_nonneg c]

lemma sign_norm_le (z : ℂ) : ‖(if z = 0 then 0 else z / (‖z‖ : ℂ))‖ ≤ 1 := by
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

lemma mul_star_sign (z : ℂ) : z * star (if z = 0 then 0 else z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
  split_ifs with h
  · simp [h]
  · have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj,
      Complex.normSq_eq_norm_sq, div_eq_iff h1]
    push_cast; ring

lemma trace_sign (B : Matrix (Fin n) (Fin n) ℂ) :
    (B * (signMatrix B)ᴴ).trace = (entryNorm B : ℂ) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, signMatrix, of_apply, entryNorm,
    Complex.ofReal_sum, mul_star_sign]

/-- the key first-order inequality at a maximizer, with a bonus term from a zero entry -/
lemma opt_key {B : Matrix (Fin n) (Fin n) ℂ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hB : entryNorm (V * B) ≤ entryNorm B) (i₀ j₀ : Fin n) (h0 : B i₀ j₀ = 0) :
    (V * (B * (signMatrix B)ᴴ)).trace.re + ‖(V * B) i₀ j₀‖ ≤ entryNorm B := by
  refine le_trans ?_ hB
  have h1 : (V * (B * (signMatrix B)ᴴ)).trace.re =
      ∑ i, ∑ j, ((V * B) i j * star (signMatrix B i j)).re := by
    rw [← Matrix.mul_assoc]
    simp only [trace, diag_apply, mul_apply (M := V * B), conjTranspose_apply, Complex.re_sum]
  have h2 : ‖(V * B) i₀ j₀‖ =
      ∑ i, ∑ j, if i = i₀ ∧ j = j₀ then ‖(V * B) i j‖ else 0 := by
    rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  rw [h1, h2, ← Finset.sum_add_distrib]
  unfold entryNorm
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : i = i₀ ∧ j = j₀
  · obtain ⟨rfl, rfl⟩ := h
    simp [signMatrix, h0]
  · rw [if_neg h, add_zero]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (sign_norm_le _)

lemma opt_key' {B : Matrix (Fin n) (Fin n) ℂ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hB : entryNorm (V * B) ≤ entryNorm B) :
    (V * (B * (signMatrix B)ᴴ)).trace.re ≤ entryNorm B := by
  refine le_trans ?_ hB
  have h1 : (V * (B * (signMatrix B)ᴴ)).trace.re =
      ∑ i, ∑ j, ((V * B) i j * star (signMatrix B i j)).re := by
    rw [← Matrix.mul_assoc]
    simp only [trace, diag_apply, mul_apply (M := V * B), conjTranspose_apply, Complex.re_sum]
  rw [h1]
  unfold entryNorm
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) (sign_norm_le _)

lemma trace_R (v : Fin n → ℂ) (ω : ℂ) (P : Matrix (Fin n) (Fin n) ℂ) :
    (R v ω * P).trace = P.trace + (ω - 1) / (star v ⬝ᵥ v) * (star v ⬝ᵥ (P *ᵥ v)) := by
  unfold R
  rw [add_mul, one_mul, trace_add, smul_mul_assoc, trace_smul, vecMulVec_mul, trace_vecMulVec,
    smul_eq_mul, dotProduct_mulVec, dotProduct_comm v]

lemma R_apply (v : Fin n → ℂ) (ω : ℂ) (B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (R v ω * B) i j =
      B i j + ((ω - 1) / (star v ⬝ᵥ v) * (star v ⬝ᵥ (fun k => B k j))) * v i := by
  have := congrFun (R_mulVec v (fun k => B k j) ω) i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  exact this

/-- quadratic form of `B (sign B)ᴴ` at a maximizer -/
lemma quad_nonneg {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ V ∈ unitaryGroup (Fin n) ℂ, entryNorm (V * B) ≤ entryNorm B) (v : Fin n → ℂ) :
    0 ≤ star v ⬝ᵥ ((B * (signMatrix B)ᴴ) *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  set q := star v ⬝ᵥ ((B * (signMatrix B)ᴴ) *ᵥ v) with hq
  have hr := sq_pos_of_ne hv
  have key : ∀ ω : ℂ, ‖ω‖ = 1 → (ω * q).re ≤ q.re := by
    intro ω hω
    have h := opt_key' (R v ω) (hB _ (R_mem v hv ω hω))
    rw [trace_R, trace_sign, ← hq, star_dot_self, Complex.add_re, Complex.ofReal_re,
      div_mul_eq_mul_div, Complex.div_ofReal_re] at h
    have h2 : ((ω - 1) * q).re / (∑ i, ‖v i‖ ^ 2) ≤ 0 := by linarith
    rw [div_le_iff₀ hr, zero_mul, sub_mul, one_mul, Complex.sub_re] at h2
    linarith
  by_cases h0 : q = 0
  · rw [h0]
  have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have h := key (star q / ‖q‖) (by
    rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0)])
  have h1 : star q / ‖q‖ * q = (‖q‖ : ℂ) := by
    rw [div_mul_eq_mul_div, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, div_eq_iff hn]
    push_cast; ring
  rw [h1, Complex.ofReal_re] at h
  have h2 : q.re = ‖q‖ := le_antisymm (Complex.re_le_norm q) h
  exact Complex.re_eq_norm.mp h2

lemma psd {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ V ∈ unitaryGroup (Fin n) ℂ, entryNorm (V * B) ≤ entryNorm B) :
    (B * (signMatrix B)ᴴ).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro x
  have h := quad_nonneg hB (WithLp.ofLp x)
  have h1 : inner ℂ ((Matrix.toEuclideanLin (B * (signMatrix B)ᴴ)) x) x =
      star (star (WithLp.ofLp x) ⬝ᵥ ((B * (signMatrix B)ᴴ) *ᵥ (WithLp.ofLp x))) := by
    rw [← inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [h1]
  obtain ⟨h2, h3⟩ := Complex.nonneg_iff.mp h
  constructor
  · apply Complex.ext <;> simp [← h3]
  · simpa using h2

lemma no_zero {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ V ∈ unitaryGroup (Fin n) ℂ, entryNorm (V * B) ≤ entryNorm B)
    (i₀ j₀ : Fin n) (h0 : B i₀ j₀ = 0) : ∀ k, B k j₀ = 0 := by
  set b : Fin n → ℂ := fun k => B k j₀ with hb
  by_contra hne
  have hbne : b ≠ 0 := by
    intro h; apply hne; intro k; exact congrFun h k
  have hbi : b i₀ = 0 := h0
  set v : Fin n → ℂ := Pi.single i₀ 1 + b with hvdef
  have hvi : v i₀ = 1 := by simp [hvdef, hbi]
  have hv : v ≠ 0 := by
    intro h; rw [h] at hvi; simp at hvi
  have hvb : star v ⬝ᵥ b = ((∑ i, ‖b i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hvdef, star_add, add_dotProduct, star_dot_self]
    have : star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ b = 0 := by
      rw [← Pi.single_star, single_dotProduct, hbi, mul_zero]
    rw [this, zero_add]
  have hβ := sq_pos_of_ne hbne
  have hr := sq_pos_of_ne hv
  set β := ∑ i, ‖b i‖ ^ 2
  set r := ∑ i, ‖v i‖ ^ 2 with hrdef
  set q := star v ⬝ᵥ ((B * (signMatrix B)ᴴ) *ᵥ v) with hq
  have key : ∀ ω : ℂ, ‖ω‖ = 1 → ((ω - 1) * q).re + ‖ω - 1‖ * β ≤ 0 := by
    intro ω hω
    have h := opt_key (R v ω) (hB _ (R_mem v hv ω hω)) i₀ j₀ h0
    rw [trace_R, trace_sign, ← hq, star_dot_self, Complex.add_re, Complex.ofReal_re,
      div_mul_eq_mul_div, Complex.div_ofReal_re, R_apply, h0, zero_add, hvi, mul_one, hvb,
      star_dot_self, ← hrdef, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hβ.le] at h
    have h2 : (((ω - 1) * q).re + ‖ω - 1‖ * β) / r ≤ 0 := by
      rw [add_div, mul_div_right_comm ‖ω - 1‖]; linarith
    rwa [div_le_iff₀ hr, zero_mul] at h2
  have hq0 := quad_nonneg hB v
  rw [← hq] at hq0
  obtain ⟨hq1, hq2⟩ := Complex.nonneg_iff.mp hq0
  -- use `ω = (1 + t i) / (1 - t i)` for a small `t`
  have key2 : ∀ t : ℝ, 0 < t → β ≤ t * q.re := by
    intro t ht
    have hd : (1 - t * Complex.I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hD : 0 < ‖(1 - t * Complex.I : ℂ)‖ := norm_pos_iff.mpr hd
    have hnn : ‖(1 + t * Complex.I : ℂ)‖ = ‖(1 - t * Complex.I : ℂ)‖ := by
      rw [← Complex.norm_conj]; congr 1; simp [sub_eq_add_neg]
    have h := key ((1 + t * Complex.I) / (1 - t * Complex.I)) (by
      rw [norm_div, hnn, div_self hD.ne'])
    have hDsq : ‖(1 - t * Complex.I : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have e1 : (1 + t * Complex.I) / (1 - t * Complex.I) - 1 =
        2 * t * Complex.I / (1 - t * Complex.I) := by
      field_simp; ring
    have e2 : (2 * t * Complex.I / (1 - t * Complex.I) : ℂ) =
        (((-2 * t ^ 2) / (1 + t ^ 2) : ℝ) : ℂ) + (((2 * t) / (1 + t ^ 2) : ℝ) : ℂ) * Complex.I := by
      have : (1 + (t : ℂ) ^ 2) ≠ 0 := by
        have : (0 : ℝ) < 1 + t ^ 2 := by positivity
        exact_mod_cast this.ne'
      push_cast
      rw [div_eq_iff hd]
      field_simp
      linear_combination (t : ℂ) * Complex.I_sq
    have e3 : ‖(2 * t * Complex.I / (1 - t * Complex.I) : ℂ)‖ =
        2 * t / ‖(1 - t * Complex.I : ℂ)‖ := by
      rw [norm_div]; simp [abs_of_pos ht]
    rw [e1, e3, e2, Complex.mul_re] at h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, ← hq2, sub_zero] at h
    rw [← hDsq] at h
    set D := ‖(1 - t * Complex.I : ℂ)‖
    have hD1 : 1 ≤ D := by
      nlinarith [sq_nonneg t]
    have h4 : 2 * t * (D * β - t * q.re) / D ^ 2 ≤ 0 := by
      calc 2 * t * (D * β - t * q.re) / D ^ 2
          = -2 * t ^ 2 / D ^ 2 * q.re + 2 * t / D * β := by field_simp; ring
        _ ≤ 0 := h
    rw [div_le_iff₀ (by positivity), zero_mul] at h4
    have h5 : D * β - t * q.re ≤ 0 := by
      by_contra hc
      push Not at hc
      have : 0 < 2 * t * (D * β - t * q.re) := by positivity
      linarith
    nlinarith
  have h1 := key2 (β / (2 * (q.re + 1))) (by positivity)
  have h2 : β / (2 * (q.re + 1)) * q.re ≤ β / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

lemma colNorm_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : 0 ≤ colNorm A j :=
  Real.sqrt_nonneg _

lemma sum_singular (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ i, singularValue A i ^ 2 = ∑ j, colNorm A j ^ 2 := by
  have h1 : ∀ i, singularValue A i ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues i :=
    fun i => Real.sq_sqrt ((posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)
  have h2 := (isHermitian_conjTranspose_mul_self A).trace_eq_sum_eigenvalues
  have h3 : (Aᴴ * A).trace = ((∑ j, colNorm A j ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4 : (Aᴴ * A).diag j = star (fun i => A i j) ⬝ᵥ (fun i => A i j) := rfl
    rw [h4, star_dot_self]
    unfold colNorm
    rw [Real.sq_sqrt (by positivity)]
  rw [h3] at h2
  simp only [h1]
  have h5 : ((∑ j, colNorm A j ^ 2 : ℝ) : ℂ) =
      ((∑ i, (isHermitian_conjTranspose_mul_self A).eigenvalues i : ℝ) : ℂ) := by
    rw [h2]; simp
  exact (Complex.ofReal_inj.mp h5).symm

lemma frob_le_sum (A : Matrix (Fin n) (Fin n) ℂ) :
    √(∑ j, colNorm A j ^ 2) ≤ ∑ j, colNorm A j :=
  Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun j _ => colNorm_nonneg A j,
    Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => colNorm_nonneg A j⟩

lemma sum_le_frob (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ j, colNorm A j ≤ √(n : ℝ) * √(∑ j, colNorm A j ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun j => colNorm A j)
  simpa using this

lemma optimality (A U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (hmax : entryNorm (U * A) = M A) :
    (∀ j, (∃ k, A k j ≠ 0) → ∀ i, (U * A) i j ≠ 0) ∧
      (U * A * (signMatrix (U * A))ᴴ).PosSemidef ∧
      (U * A * (signMatrix (U * A))ᴴ).trace = (M A : ℂ) := by
  have hB : ∀ V ∈ unitaryGroup (Fin n) ℂ, entryNorm (V * (U * A)) ≤ entryNorm (U * A) := by
    intro V hV
    rw [hmax, ← Matrix.mul_assoc]
    exact le_M (mul_mem hV hU) A
  refine ⟨?_, psd hB, ?_⟩
  · rintro j ⟨k, hk⟩ i h0
    have h1 := no_zero hB i j h0
    apply hk
    have h2 : A = star U * (U * A) := by
      rw [← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
    rw [h2, mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [h1 l, mul_zero]
  · rw [trace_sign, hmax]

end P

open P

theorem OMA.solution : type_of% @OMA.S_mo_359023_bounds.main := by
  have hlow : ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      √Real.pi / 2 * √(n : ℝ) * ∑ j, colNorm A j ≤ M A := by
    intro n hn A
    exact (mul_le_mul_of_nonneg_right (κ_lower hn)
      (Finset.sum_nonneg fun j _ => colNorm_nonneg A j)).trans (lower hn A)
  have hup : ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℂ, M A ≤ √(n : ℝ) * ∑ j, colNorm A j :=
    fun n A => M_le fun V hV => entryNorm_le hV A
  refine ⟨fun n _ A => M_greatest A, fun n hn A => ⟨?_, lower hn A, hup n A⟩,
    ⟨fun n hn A _ => hlow n hn A, fun c hc => best_lower hc⟩,
    fun n hn => ⟨1, isUnit_one, upper_attained hn⟩, fun n hn A => ⟨?_, ?_⟩,
    fun n _ A U hU hmax => optimality A U hU hmax⟩
  · exact mul_le_mul_of_nonneg_right (κ_lower hn)
      (Finset.sum_nonneg fun j _ => colNorm_nonneg A j)
  · rw [sum_singular]
    exact (mul_le_mul_of_nonneg_left (frob_le_sum A) (by positivity)).trans (hlow n hn A)
  · rw [sum_singular]
    refine (hup n A).trans ((mul_le_mul_of_nonneg_left (sum_le_frob A)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_))
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
