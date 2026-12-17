import OMAStatements.S_mo_220367

-- Problem: Constrained absolute orientation of 3D point sets
-- Upstream: formal-conjectures statements/mo-220367.lean:0 (declaration OMA.S_mo_220367.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)

open OMA.S_mo_220367
open scoped BigOperators InnerProductSpace

private theorem sum_centred {n : ℕ} (hn : 1 ≤ n) (x : Fin n → E3) :
    ∑ i, (x i - centroid x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, centroid, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    sub_self]

private theorem sum_norm_add_sq {n : ℕ} (x : Fin n → E3) (y : E3)
    (hx : ∑ i, x i = 0) :
    ∑ i, ‖x i + y‖ ^ 2 = (∑ i, ‖x i‖ ^ 2) + (n : ℝ) * ‖y‖ ^ 2 := by
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    hx, inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem cost_decomposition {n : ℕ} (hn : 1 ≤ n) (p q : Fin n → E3)
    (W : Submodule ℝ E3) (R : E3 →ₗ[ℝ] E3) (v : E3) (hv : v ∈ W) :
    cost p q R v = rotCost W p q R +
      (n : ℝ) * ‖v - W.starProjection (centroid q - R (centroid p))‖ ^ 2 := by
  let x (i : Fin n) := (q i - centroid q) - R (p i - centroid p)
  let m := centroid q - R (centroid p)
  have hx : ∑ i, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib (f := fun i => q i - centroid q)
      (g := fun i => R (p i - centroid p)), ← map_sum, sum_centred hn, map_zero, sub_self]
  have hm : W.starProjection (m - v) = W.starProjection m - v := by
    rw [map_sub, W.starProjection_eq_self_iff.mpr hv]
  have hperp : Wᗮ.starProjection (m - v) = Wᗮ.starProjection m := by
    simp only [Submodule.starProjection_orthogonal_val, hm]
    abel
  have hsplit : ‖m - v‖ ^ 2 =
      ‖v - W.starProjection m‖ ^ 2 + ‖Wᗮ.starProjection m‖ ^ 2 := by
    rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (m - v) W, hm, hperp, norm_sub_rev]
  calc
    cost p q R v = ∑ i, ‖x i + (m - v)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      simp only [x, m, map_sub]
      abel
    _ = (∑ i, ‖x i‖ ^ 2) + (n : ℝ) * ‖m - v‖ ^ 2 := sum_norm_add_sq x _ hx
    _ = _ := by rw [hsplit]; unfold rotCost; dsimp [x, m]; ring

-- A positive quadratic penalty forces the projected translation at any joint minimum.
private theorem minimize_with_projection {ι : Type*} (G : Set ι) (W : Submodule ℝ E3)
    (weight : ℝ) (hweight : 0 < weight) (base : ι → ℝ) (opt : ι → E3)
    (hopt : ∀ r, opt r ∈ W) (f : ι → E3 → ℝ)
    (hf : ∀ r v, v ∈ W → f r v = base r + weight * ‖v - opt r‖ ^ 2)
    (r : ι) (hr : r ∈ G) (v : E3) (hv : v ∈ W) :
    (∀ s ∈ G, ∀ w ∈ W, f r v ≤ f s w) ↔
      v = opt r ∧ ∀ s ∈ G, base r ≤ base s := by
  have at_opt (s : ι) : f s (opt s) = base s := by simp [hf s _ (hopt s)]
  constructor
  · intro h
    have hh := h r hr (opt r) (hopt r)
    rw [hf r _ hv, at_opt, add_le_iff_nonpos_right] at hh
    have hv' : v = opt r := by
      by_contra hne
      exact (not_lt_of_ge hh) (mul_pos hweight (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _))
    refine ⟨hv', fun s hs => ?_⟩
    simpa only [hv', at_opt] using h s hs (opt s) (hopt s)
  · rintro ⟨rfl, h⟩ s hs w hw
    rw [at_opt, hf s _ hw]
    exact (h s hs).trans (le_add_of_nonneg_right (mul_nonneg hweight.le (sq_nonneg _)))

private noncomputable def rotLinear (θ : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun := rotZ θ
  map_add' x y := by
    ext j
    fin_cases j <;> simp [rotZ] <;> ring
  map_smul' c x := by
    ext j
    fin_cases j <;> simp [rotZ] <;> ring

private theorem norm_coords (x : E3) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem inner_coords (x y : E3) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private theorem rot_adjoint (θ : ℝ) (x y : E3) :
    ⟪x, rotZ θ y⟫_ℝ = ⟪rotZ (-θ) x, y⟫_ℝ := by
  simp [inner_coords, rotZ, Real.cos_neg, Real.sin_neg]
  ring

private theorem commute_projection (W : Submodule ℝ E3)
    (hW : ∀ θ : ℝ, ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) (x : E3) :
    W.starProjection (rotZ θ x) = rotZ θ (W.starProjection x) := by
  apply W.eq_starProjection_of_mem_orthogonal (hW θ _ (W.starProjection_apply_mem x))
  change rotLinear θ x - rotLinear θ (W.starProjection x) ∈ Wᗮ
  rw [← map_sub, W.mem_orthogonal]
  intro w hw
  change ⟪w, rotZ θ (x - W.starProjection x)⟫_ℝ = 0
  rw [rot_adjoint]
  exact (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal x) _ (hW (-θ) w hw)

private theorem rotation_score (θ : ℝ) (x y : E3) :
    ‖y - rotZ θ x‖ ^ 2 =
    (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 + (y 2 - x 2) ^ 2) -
      2 * (Real.cos θ * (x 0 * y 0 + x 1 * y 1) +
        Real.sin θ * (x 0 * y 1 - x 1 * y 0)) := by
  simp [norm_coords, rotZ]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem max_harmonic (C S θ : ℝ) :
    (∀ t : ℝ, Real.cos t * C + Real.sin t * S ≤ Real.cos θ * C + Real.sin θ * S) ↔
    ((C, S) ≠ (0, 0) → ∃ k : ℤ,
      θ = Complex.arg ((C : ℂ) + (S : ℂ) * Complex.I) + (k : ℝ) * (2 * Real.pi)) := by
  let z : ℂ := (C : ℂ) + (S : ℂ) * Complex.I
  have hre : z.re = C := by simp [z]
  have him : z.im = S := by simp [z]
  by_cases hz : (C, S) = (0, 0)
  · have hc := congrArg Prod.fst hz
    have hs := congrArg Prod.snd hz
    change C = 0 at hc
    change S = 0 at hs
    simp [hc, hs]
  have hpos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hz
    exact Prod.ext (by simpa [hzero] using hre.symm) (by simpa [hzero] using him.symm)
  have hscore (t : ℝ) :
      Real.cos t * C + Real.sin t * S = ‖z‖ * Real.cos (t - z.arg) := by
    rw [Real.cos_sub, mul_add, ← hre, ← him, ← Complex.norm_mul_cos_arg z,
      ← Complex.norm_mul_sin_arg z]
    ring
  change _ ↔ ((C, S) ≠ (0, 0) → ∃ k : ℤ, θ = z.arg + (k : ℝ) * (2 * Real.pi))
  rw [imp_iff_right hz]
  simp_rw [hscore, mul_le_mul_iff_right₀ hpos]
  constructor
  · intro h
    have hcos := h z.arg
    rw [sub_self, Real.cos_zero] at hcos
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp
      (le_antisymm (Real.cos_le_one _) hcos)
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩ t
    have hcos : Real.cos (θ - z.arg) = 1 :=
      (Real.cos_eq_one_iff _).mpr ⟨k, by linarith⟩
    rw [hcos]
    exact Real.cos_le_one _

private noncomputable def scoreConstant {n : ℕ} (W : Submodule ℝ E3)
    (p q : Fin n → E3) : ℝ :=
  ∑ i, (shifted W p i 0 ^ 2 + shifted W p i 1 ^ 2 +
    shifted W q i 0 ^ 2 + shifted W q i 1 ^ 2 + (shifted W q i 2 - shifted W p i 2) ^ 2)

private theorem cost_at_projection {n : ℕ} (W : Submodule ℝ E3)
    (p q : Fin n → E3) (hW : ∀ θ : ℝ, ∀ w ∈ W, rotZ θ w ∈ W) (θ : ℝ) :
    cost p q (rotZ θ) (W.starProjection (centroid q - rotZ θ (centroid p))) =
    scoreConstant W p q - 2 * (Real.cos θ * sumC W p q + Real.sin θ * sumS W p q) := by
  calc
    _ = ∑ i, ‖shifted W q i - rotZ θ (shifted W p i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      rw [map_sub, commute_projection W hW]
      unfold shifted
      change q i - rotLinear θ (p i) -
        (W.starProjection (centroid q) - rotLinear θ (W.starProjection (centroid p))) =
          q i - W.starProjection (centroid q) -
            rotLinear θ (p i - W.starProjection (centroid p))
      rw [map_sub]
      abel
    _ = _ := by
      simp only [rotation_score, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        scoreConstant, sumC, sumS]

theorem OMA.solution : type_of% @OMA.S_mo_220367.main := by
  constructor
  · intro n hn p q G W R hR v hv
    exact minimize_with_projection G W (n : ℝ) (by positivity) (rotCost W p q)
      (fun r => W.starProjection (centroid q - r (centroid p)))
      (fun _ => W.starProjection_apply_mem _) (fun r => cost p q r)
      (fun r w hw => cost_decomposition hn p q W r w hw) R hR v hv
  · intro n hn p q W hW θ v hv
    let opt (t : ℝ) := W.starProjection (centroid q - rotZ t (centroid p))
    have hopt t : opt t ∈ W := W.starProjection_apply_mem _
    have hdecomp (t : ℝ) (w : E3) (hw : w ∈ W) :
        cost p q (rotZ t) w = cost p q (rotZ t) (opt t) + (n : ℝ) * ‖w - opt t‖ ^ 2 := by
      have hat := cost_decomposition hn p q W (rotLinear t) (opt t) (hopt t)
      change cost p q (rotZ t) (opt t) = rotCost W p q (rotLinear t) +
        (n : ℝ) * ‖opt t - opt t‖ ^ 2 at hat
      simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hat
      rw [hat]
      exact cost_decomposition hn p q W (rotLinear t) w hw
    have hproj := minimize_with_projection (Set.univ : Set ℝ) W (n : ℝ) (by positivity)
      (fun t => cost p q (rotZ t) (opt t)) opt hopt (fun t => cost p q (rotZ t))
      hdecomp θ (Set.mem_univ _) v hv
    simp only [Set.mem_univ, forall_true_left] at hproj
    refine hproj.trans (and_congr_right fun _ => ?_)
    simp only [opt, cost_at_projection W p q hW]
    have hle (t : ℝ) :
        scoreConstant W p q - 2 * (Real.cos θ * sumC W p q + Real.sin θ * sumS W p q) ≤
          scoreConstant W p q - 2 * (Real.cos t * sumC W p q + Real.sin t * sumS W p q) ↔
        Real.cos t * sumC W p q + Real.sin t * sumS W p q ≤
          Real.cos θ * sumC W p q + Real.sin θ * sumS W p q := by
      constructor <;> intro h <;> linarith
    simp_rw [hle]
    exact max_harmonic (sumC W p q) (sumS W p q) θ
