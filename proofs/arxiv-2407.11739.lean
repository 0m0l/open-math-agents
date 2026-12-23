import OMAStatements.S_arxiv_2407_11739
import Mathlib

namespace OMA.S_arxiv_2407_11739.P
open OMA.S_arxiv_2407_11739

noncomputable def e0 (d : ℕ) : Vec d := EuclideanSpace.single 0 1

lemma e0_apply (d : ℕ) : (e0 d) 0 = 1 := by simp [e0]

lemma norm_e0 (d : ℕ) : ‖e0 d‖ = 1 := by simp [e0]

noncomputable def c0L (d : ℕ) : Vec d →ₗ[ℝ] ℝ where
  toFun y := y 0
  map_add' a b := by simp
  map_smul' c a := by simp

noncomputable def c0 (d : ℕ) : Vec d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (c0L d)

lemma c0_apply (d : ℕ) (y : Vec d) : c0 d y = y 0 := rfl

lemma hasGrad {d : ℕ} {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (y : Vec d) :
    HasGradientAt (fun y : Vec d => g (y 0)) (g' (y 0) • e0 d) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun y : Vec d => y 0) (c0 d) y := (c0 d).hasFDerivAt
  have := (hg (y 0)).comp_hasFDerivAt y hp
  have e : InnerProductSpace.toDual ℝ (Vec d) (g' (y 0) • e0 d) = g' (y 0) • c0 d := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, e0, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [c0_apply]
  rw [e]
  exact this

lemma lift {d : ℕ} (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hmono : Monotone g')
    (hlip : ∀ a b, |g' a - g' b| ≤ |a - b|) (hmin : ∀ t, g 0 ≤ g t) (h : ℝ) (n : ℕ) :
    Differentiable ℝ (fun y : Vec d => g (y 0)) ∧ ConvexOn ℝ Set.univ (fun y : Vec d => g (y 0)) ∧
      LipschitzWith 1 (gradient (fun y : Vec d => g (y 0))) ∧
      (∀ y : Vec d, g ((0 : Vec d) 0) ≤ g (y 0)) ∧ ‖e0 d - 0‖ ≤ 1 ∧
      g ((iterate (fun y : Vec d => g (y 0)) h (e0 d) n) 0) = g ((fun t => t - h * g' t)^[n] 1) := by
  have hG := hasGrad (d := d) hg
  have hgrad : gradient (fun y : Vec d => g (y 0)) = fun y => g' (y 0) • e0 d := by
    funext y; exact (hG y).gradient
  refine ⟨fun y => (hG y).differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · have hderiv : deriv g = g' := funext fun t => (hg t).deriv
    have hc : ConvexOn ℝ Set.univ g :=
      Monotone.convexOn_univ_of_deriv (fun t => (hg t).differentiableAt) (by rw [hderiv]; exact hmono)
    have := hc.comp_linearMap (c0L d)
    rw [Set.preimage_univ] at this
    exact this
  · rw [hgrad]
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs]
    calc |g' (a 0) - g' (b 0)| ≤ |a 0 - b 0| := hlip _ _
      _ = ‖(a - b) 0‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖a - b‖ := PiLp.norm_apply_le _ _
      _ = _ := by simp
  · intro y; simpa using hmin (y 0)
  · simp [norm_e0]
  · congr 1
    have key : ∀ k, (fun y : Vec d => y - h • gradient (fun y : Vec d => g (y 0)) y)^[k] (e0 d) =
        ((fun t => t - h * g' t)^[k] 1) • e0 d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hgrad]
        simp only [PiLp.smul_apply, e0_apply, smul_eq_mul, mul_one]
        rw [smul_smul, ← sub_smul]
    unfold iterate
    rw [key]
    simp [e0_apply]

lemma quad_hasDeriv (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
  exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)

lemma quad_iter (h : ℝ) (n : ℕ) : (fun t : ℝ => t - h * t)^[n] 1 = (1 - h) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; ring

noncomputable def hub (δ : ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, min s δ

lemma hub_cont (δ : ℝ) : Continuous fun s : ℝ => min s δ := continuous_id.min continuous_const

lemma hub_hasDeriv (δ t : ℝ) : HasDerivAt (hub δ) (min t δ) t :=
  ((hub_cont δ).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma hub_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ hub δ t := by
  unfold hub
  rcases le_total 0 t with ht | ht
  · apply intervalIntegral.integral_nonneg ht
    intro u hu; exact le_min hu.1 hδ.le
  · rw [intervalIntegral.integral_symm]
    have : ∫ s in t..0, min s δ ≤ ∫ s in t..0, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on ht
      · exact (hub_cont δ).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro u hu; exact (min_le_left _ _).trans hu.2
    simp at this
    linarith

lemma hub_val {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : hub δ t = δ * t - δ ^ 2 / 2 := by
  unfold hub
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hub_cont δ).intervalIntegrable 0 δ)
    ((hub_cont δ).intervalIntegrable δ t)]
  have h1 : ∫ s in (0:ℝ)..δ, min s δ = ∫ s in (0:ℝ)..δ, s := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hδ.le] at hu
    exact min_eq_left hu.2
  have h2 : ∫ s in δ..t, min s δ = ∫ s in δ..t, δ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    exact min_eq_right hu.1
  rw [h1, h2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma hub_lip (δ a b : ℝ) : |min a δ - min b δ| ≤ |a - b| := by
  have := abs_min_sub_min_le_max a δ b δ
  simpa using this

lemma hub_iter {δ h : ℝ} (n : ℕ) (hgood : ∀ k < n, δ ≤ 1 - k * h * δ) :
    ∀ k ≤ n, (fun t : ℝ => t - h * min t δ)^[k] 1 = 1 - k * h * δ := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), min_eq_right (hgood k (by omega))]
    push_cast; ring

end OMA.S_arxiv_2407_11739.P

open OMA.S_arxiv_2407_11739 OMA.S_arxiv_2407_11739.P in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_11739.main := by
  intro d n α h hα hR
  have hpos : (0:ℝ) < 2 * (2 * (n:ℝ) * α + 1) := by positivity
  rcases le_or_gt α h with hh | hh
  · -- quadratic
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lift (d := d) (fun t => t ^ 2 / 2) (fun t => t) quad_hasDeriv
      monotone_id (fun a b => le_rfl) (fun t => by nlinarith [sq_nonneg t]) h n
    refine ⟨fun y : Vec d => (y 0) ^ 2 / 2, e0 d, 0, h1, h2, h3, h4, h5, ?_⟩
    beta_reduce at h6 ⊢
    rw [h6, quad_iter, ← hR]
    simp only [PiLp.zero_apply]
    have hsq : (1 - α) ^ 2 ≤ (1 - h) ^ 2 := by nlinarith
    have := pow_le_pow_left₀ (sq_nonneg (1 - α)) hsq n
    rw [← pow_mul, ← pow_mul] at this
    have e : ((1 - h) ^ n) ^ 2 = (1 - h) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    rw [e]
    norm_num
    linarith
  · -- Huber-type
    set δ : ℝ := 1 / (2 * (n:ℝ) * α + 1) with hδdef
    have hD : (0:ℝ) < 2 * (n:ℝ) * α + 1 := by positivity
    have hδ : 0 < δ := by positivity
    have hδmul : δ * (2 * (n:ℝ) * α + 1) = 1 := by rw [hδdef]; field_simp
    have hkh : ∀ k : ℕ, k ≤ n → (k:ℝ) * h ≤ n * α := by
      intro k hk
      have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
      rcases le_total h 0 with h0 | h0
      · have : (k:ℝ) * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
        have : (0:ℝ) ≤ n * α := by positivity
        linarith
      · exact mul_le_mul hk' hh.le h0 (by positivity)
    have hgood : ∀ k : ℕ, k ≤ n → δ ≤ 1 - k * h * δ := by
      intro k hk
      have := mul_le_mul_of_nonneg_right (hkh k hk) hδ.le
      nlinarith
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lift (d := d) (hub δ) (fun t => min t δ) (hub_hasDeriv δ)
      (fun a b hab => min_le_min_right δ hab) (hub_lip δ)
      (fun t => by rw [show hub δ 0 = 0 by simp [hub]]; exact hub_nonneg hδ t) h n
    refine ⟨fun y : Vec d => hub δ (y 0), e0 d, 0, h1, h2, h3, h4, h5, ?_⟩
    beta_reduce at h6 ⊢
    rw [h6, hub_iter n (fun k hk => hgood k hk.le) n le_rfl, hub_val hδ (hgood n le_rfl)]
    simp only [PiLp.zero_apply]
    rw [show hub δ 0 = 0 by simp [hub]]
    have := mul_le_mul_of_nonneg_right (hkh n le_rfl) hδ.le
    have hR' : 1 / (2 * (2 * (n:ℝ) * α + 1)) = δ / 2 := by rw [hδdef]; field_simp
    rw [hR']
    nlinarith
