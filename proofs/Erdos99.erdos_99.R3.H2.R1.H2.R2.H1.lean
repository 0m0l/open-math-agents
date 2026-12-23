import OMAReductions.R_Erdos99_erdos_99_R3_H2_R1_H2_R2

-- Problem: Erdős Problem 99 (Step R3.H2.R1.H2.R2.H1)
-- Credit: @Stratkoss

/-!
# Diametral Vertex Near-Degree Bound (`Erdos99.erdos_99.R3.H2.R1.H2.R2.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2.H1`: in any `1`-separated finite planar point set `A`
with `diam(A) > 1`, every diametral vertex `p ∈ A` has at most `4` near-neighbors `r ∈ A \ {p}` at
distance `< 2 / sqrt(3)`.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

lemma nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hpos y (interior_subset hy))
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

lemma hasDerivAt_congr_deriv {f : ℝ → ℝ} {d d' x : ℝ} (h : HasDerivAt f d x) (heq : d = d') :
    HasDerivAt f d' x :=
  heq ▸ h

lemma cos_ge_poly6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => z - Real.sin z) (fun z => 1 - Real.cos z) (by simp)
      (fun y => (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ => sub_nonneg.mpr (Real.cos_le_one y)) ht
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2))
      (fun z => z - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)))
        (by norm_num; ring))
      (fun y hy => h1 y hy) ht
  have h3 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => Real.sin z - (z - z ^ 3 / 6))
      (fun z => Real.cos z - (1 - z ^ 2 / 2)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_sin y).sub
          ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h2 y hy) ht
  have h4 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z)
      (fun z => Real.sin z - (z - z ^ 3 / 6)) (by simp)
      (fun y => hasDerivAt_congr_deriv
        (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
          ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos y))
        (by norm_num; ring))
      (fun y hy => h3 y hy) ht
  have h5 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := fun t ht =>
    nonneg_of_deriv_nonneg (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z)
      (fun z => (1 - z ^ 2 / 2 + z ^ 4 / 24) - Real.cos z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 y).div_const (120 : ℝ))).sub (Real.hasDerivAt_sin y))
        (by norm_num; ring))
      (fun y hy => h4 y hy) ht
  have h6 : 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) :=
    nonneg_of_deriv_nonneg (fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720))
      (fun z => (z - z ^ 3 / 6 + z ^ 5 / 120) - Real.sin z) (by simp)
      (fun y => hasDerivAt_congr_deriv
        ((Real.hasDerivAt_cos y).sub
          (((((hasDerivAt_pow 2 y).div_const (2 : ℝ)).const_sub (1 : ℝ)).add
            ((hasDerivAt_pow 4 y).div_const (24 : ℝ))).sub
            ((hasDerivAt_pow 6 y).div_const (720 : ℝ))))
        (by norm_num; ring))
      (fun y hy => h5 y hy) hx
  linarith

lemma cos_895_gt : (5 : ℝ) / 8 < Real.cos (895 / 1000) := by
  have h := cos_ge_poly6 (by norm_num : (0 : ℝ) ≤ 895 / 1000)
  norm_num at h ⊢
  linarith


lemma biconcave_box_nonneg {c d A B a b : ℝ} (hd : 0 ≤ d)
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hc11 : 0 ≤ c * 1 * 1 - d * (1 ^ 2 + 1 ^ 2 - 1))
    (hcA1 : 0 ≤ c * A * 1 - d * (A ^ 2 + 1 ^ 2 - 1))
    (hc1B : 0 ≤ c * 1 * B - d * (1 ^ 2 + B ^ 2 - 1))
    (hcAB : 0 ≤ c * A * B - d * (A ^ 2 + B ^ 2 - 1)) :
    0 ≤ c * a * b - d * (a ^ 2 + b ^ 2 - 1) := by
  let f : ℝ → ℝ → ℝ := fun x y => c * x * y - d * (x ^ 2 + y ^ 2 - 1)
  have hlin_y : ∀ x : ℝ, 0 ≤ f x 1 → 0 ≤ f x B → 0 ≤ f x b := by
    intro x hx1 hxB
    by_cases hB1 : B = 1
    · have hb_eq : b = 1 := by linarith
      rwa [hb_eq]
    · have hB_gt : 0 < B - 1 := by
        have : 1 ≤ B := hb1.trans hbB
        exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hB1).symm
      let s : ℝ := (b - 1) / (B - 1)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb1) hB_gt.le
      have hs1 : 0 ≤ 1 - s := by
        dsimp only [s]; rw [sub_nonneg, div_le_one hB_gt]; linarith
      have hb_comb : (1 - s) * 1 + s * B = b := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_quad : (1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2 = (b - 1) * (B - b) := by
        dsimp only [s]; field_simp [hB_gt.ne']; ring
      have h_lin : (1 - s) * 1 + s * B - b = 0 := by linarith [hb_comb]
      have hdiff : f x b = (1 - s) * f x 1 + s * f x B + d * ((1 - s) * 1 ^ 2 + s * B ^ 2 - b ^ 2) -
          c * x * ((1 - s) * 1 + s * B - b) - d * (x ^ 2 - 1) * ((1 - s) + s - 1) := by
        dsimp only [f]; ring
      rw [hdiff, h_quad, h_lin]
      have h1s : (1 - s) + s - 1 = 0 := by ring
      rw [h1s, mul_zero, mul_zero, sub_zero, sub_zero]
      have hnonneg_quad : 0 ≤ d * ((b - 1) * (B - b)) :=
        mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr hbB))
      nlinarith [mul_nonneg hs1 hx1, mul_nonneg hs0 hxB]
  have hf1b : 0 ≤ f 1 b := hlin_y 1 hc11 hc1B
  have hfAb : 0 ≤ f A b := hlin_y A hcA1 hcAB
  by_cases hA1 : A = 1
  · have ha_eq : a = 1 := by linarith
    change 0 ≤ f a b; rwa [ha_eq]
  · have hA_gt : 0 < A - 1 := by
      have : 1 ≤ A := ha1.trans haA
      exact lt_of_le_of_ne (sub_nonneg.mpr this) (sub_ne_zero.mpr hA1).symm
    let t : ℝ := (a - 1) / (A - 1)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha1) hA_gt.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]; rw [sub_nonneg, div_le_one hA_gt]; linarith
    have h_quad : (1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2 = (a - 1) * (A - a) := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have h_lin : (1 - t) * 1 + t * A - a = 0 := by
      dsimp only [t]; field_simp [hA_gt.ne']; ring
    have hdiff : f a b = (1 - t) * f 1 b + t * f A b + d * ((1 - t) * 1 ^ 2 + t * A ^ 2 - a ^ 2) -
        c * b * ((1 - t) * 1 + t * A - a) - d * (b ^ 2 - 1) * ((1 - t) + t - 1) := by
      dsimp only [f]; ring
    change 0 ≤ f a b
    rw [hdiff, h_quad, h_lin]
    have h1t : (1 - t) + t - 1 = 0 := by ring
    rw [h1t, mul_zero, mul_zero, sub_zero, sub_zero]
    have hnonneg_quad : 0 ≤ d * ((a - 1) * (A - a)) :=
      mul_nonneg hd (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr haA))
    nlinarith [mul_nonneg ht1 hf1b, mul_nonneg ht0 hfAb]

lemma dir_inner_le_five_eighths {p q r : ℝ²}
    (hpq1 : 1 ≤ dist p q) (hpq_hi : dist p q ≤ 2 / Real.sqrt 3)
    (hpr1 : 1 ≤ dist p r) (hpr_hi : dist p r ≤ 2 / Real.sqrt 3)
    (hqr1 : 1 ≤ dist q r) :
    ⟪(dist p q)⁻¹ • (q - p), (dist p r)⁻¹ • (r - p)⟫_ℝ ≤ 5 / 8 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a : ℝ := dist p q
  let b : ℝ := dist p r
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one hpq1
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hpr1
  have hbox : 0 ≤ 5 * a * b - 4 * (a ^ 2 + b ^ 2 - 1) := by
    have hB2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by rw [div_pow, hs3_sq]; norm_num
    have h10 : 16 / 3 < 10 / Real.sqrt 3 := by
      have hm : (16 : ℝ) / 3 * Real.sqrt 3 < 10 := by
        have : ((16 : ℝ) / 3 * Real.sqrt 3) ^ 2 < 10 ^ 2 := by nlinarith [hs3_sq]
        nlinarith
      have hd := div_lt_div_of_pos_right hm hs3_pos
      rwa [mul_div_cancel_right₀ _ hs3_pos.ne'] at hd
    refine biconcave_box_nonneg (c := 5) (d := 4) (A := 2 / Real.sqrt 3) (B := 2 / Real.sqrt 3)
      (by norm_num) hpq1 hpq_hi hpr1 hpr_hi (by norm_num) ?_ ?_ ?_
    · rw [hB2]
      have heq : 5 * (2 / Real.sqrt 3) * 1 - 4 * (4 / 3 + 1 ^ 2 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · rw [hB2]
      have heq : 5 * 1 * (2 / Real.sqrt 3) - 4 * (1 ^ 2 + 4 / 3 - 1) =
          10 / Real.sqrt 3 - 16 / 3 := by ring
      linarith
    · have hp2 : 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 20 / 3 := by
        calc 5 * (2 / Real.sqrt 3) * (2 / Real.sqrt 3) = 5 * (2 / Real.sqrt 3) ^ 2 := by ring
          _ = 20 / 3 := by rw [hB2]; norm_num
      rw [hp2, hB2]; norm_num
  have hcos_law : 2 * ⟪q - p, r - p⟫_ℝ ≤ a ^ 2 + b ^ 2 - 1 := by
    have hqr_sq : 1 ≤ dist q r ^ 2 := by nlinarith [dist_nonneg (x := q) (y := r)]
    have hsub : q - r = (q - p) - (r - p) := by abel
    rw [dist_eq_norm, hsub, norm_sub_sq_real] at hqr_sq
    have ha2 : ‖q - p‖ ^ 2 = a ^ 2 := by rw [← dist_eq_norm, dist_comm]
    have hb2 : ‖r - p‖ ^ 2 = b ^ 2 := by rw [← dist_eq_norm, dist_comm]
    linarith
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have h8 : 8 * ⟪q - p, r - p⟫_ℝ ≤ 5 * a * b := by linarith
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hdiv : ⟪q - p, r - p⟫_ℝ / (a * b) ≤ 5 / 8 := by
    rw [div_le_iff₀ hab_pos]; linarith
  calc a⁻¹ * (b⁻¹ * ⟪q - p, r - p⟫_ℝ) = ⟪q - p, r - p⟫_ℝ / (a * b) := by ring
    _ ≤ 5 / 8 := hdiv


lemma arg_gap_gt_of_inner_le {u v : ℝ²} {c α : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪u, v⟫_ℝ ≤ c)
    (_hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi) (hcos : c < Real.cos α) :
    let θu := (⟨u 0, u 1⟩ : ℂ).arg
    let θv := (⟨v 0, v 1⟩ : ℂ).arg
    (θu < θv → α < θv - θu) ∧ (θu < θv → α < (θu + 2 * Real.pi) - θv) := by
  dsimp only
  set θu := (⟨u 0, u 1⟩ : ℂ).arg
  set θv := (⟨v 0, v 1⟩ : ℂ).arg
  have hcos_uv : ⟪u, v⟫_ℝ = Real.cos (θu - θv) :=
    OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff hu hv rfl rfl
  constructor
  · intro hlt
    by_contra! hle
    have hdiff_nonneg : 0 ≤ θv - θu := sub_nonneg.mpr hlt.le
    have hc_ge : Real.cos α ≤ Real.cos (θv - θu) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hdiff_nonneg hαpi hle
    have hsymm : Real.cos (θv - θu) = Real.cos (θu - θv) := by
      rw [← Real.cos_neg]; congr 1; ring
    linarith [hcos_uv]
  · intro hlt
    by_contra! hle
    have hbd_u : -Real.pi < θu ∧ θu ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hbd_v : -Real.pi < θv ∧ θv ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hwrap_nonneg : 0 ≤ (θu + 2 * Real.pi) - θv := by linarith
    have hc_ge : Real.cos α ≤ Real.cos ((θu + 2 * Real.pi) - θv) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hwrap_nonneg hαpi hle
    have hper : Real.cos ((θu + 2 * Real.pi) - θv) = Real.cos (θu - θv) := by
      rw [show (θu + 2 * Real.pi) - θv = (θu - θv) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    linarith [hcos_uv]


theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H2_R1_H2_R2.H1 := by
  classical
  intro A hsep hD_gt1 p hp hdiam
  obtain ⟨q0, hq0, hpq0⟩ := hdiam
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let e : ℝ² := D⁻¹ • (q0 - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm, dist_comm,
      hpq0, inv_mul_cancel₀ hD_pos.ne']
  have he_sq : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  let rot : ℝ² → ℝ² := fun z =>
    WithLp.toLp 2 ![e 0 * z 0 + e 1 * z 1, -e 1 * z 0 + e 0 * z 1]
  have hrot_norm : ∀ z : ℝ², ‖rot z‖ = ‖z‖ := by
    intro z
    have hsq : ‖rot z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * he_sq
    nlinarith [norm_nonneg (rot z), norm_nonneg z]
  have hrot_inner : ∀ z w : ℝ², ⟪rot z, rot w⟫_ℝ = ⟪z, w⟫_ℝ := by
    intro z w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [rot, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_trivial]
    linear_combination (z 0 * w 0 + z 1 * w 1) * he_sq
  let N : Finset ℝ² := (A.erase p).filter (fun r => dist p r < 2 / Real.sqrt 3)
  by_contra! hgt
  have h5 : 5 ≤ N.card := by dsimp only [N] at hgt ⊢; omega
  let dir : ℝ² → ℝ² := fun r => (dist p r)⁻¹ • (r - p)
  let wv : ℝ² → ℝ² := fun r => rot (dir r)
  let ang : ℝ² → ℝ := fun r => (⟨(wv r) 0, (wv r) 1⟩ : ℂ).arg
  have hwv_norm : ∀ r ∈ N, ‖wv r‖ = 1 := by
    intro r hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
    have hd1 : 1 ≤ dist p r := hsep p hp r hrA hr_ne.symm
    have hd_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one hd1
    dsimp only [wv, dir]
    rw [hrot_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm,
      dist_comm r p, inv_mul_cancel₀ hd_pos.ne']
  have hwv0_pos : ∀ r ∈ N, 0 < (wv r) 0 := by
    intro r hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hr).1
    have hd1 : 1 ≤ dist p r := hsep p hp r hrA hr_ne.symm
    have hd_pos : 0 < dist p r := lt_of_lt_of_le zero_lt_one hd1
    have hrq : dist r q0 ≤ D := dist_le_diam_of_mem A.finite_toSet.isBounded hrA hq0
    have hsq : dist r q0 ^ 2 ≤ dist p q0 ^ 2 := by
      rw [hpq0]
      exact sq_le_sq' (by linarith [dist_nonneg (x := r) (y := q0), hD_pos]) hrq
    have hsp : r - q0 = (p - q0) - (p - r) := by abel
    rw [dist_eq_norm, dist_eq_norm, hsp, norm_sub_sq_real] at hsq
    have hpr_sq : 1 ≤ ‖p - r‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith
    have hin : (1 : ℝ) / 2 ≤ ⟪p - q0, p - r⟫_ℝ := by linarith
    have hsign : ⟪q0 - p, r - p⟫_ℝ = ⟪p - q0, p - r⟫_ℝ := by
      rw [show q0 - p = -(p - q0) by abel, show r - p = -(p - r) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    have hinner_e : (wv r) 0 = ⟪dir r, e⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [wv, rot, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hinner_e, real_inner_comm]
    dsimp only [e, dir]
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hpos_in : 0 < ⟪q0 - p, r - p⟫_ℝ := by linarith
    exact mul_pos (inv_pos.mpr hD_pos) (mul_pos (inv_pos.mpr hd_pos) hpos_in)
  have hang_range : ∀ r ∈ N, -(Real.pi / 2) < ang r ∧ ang r < Real.pi / 2 := by
    intro r hr
    have hre : 0 < (⟨(wv r) 0, (wv r) 1⟩ : ℂ).re := hwv0_pos r hr
    have hcos : 0 < Real.cos (ang r) := by
      have hz : (⟨(wv r) 0, (wv r) 1⟩ : ℂ) ≠ 0 := fun h0 => by
        have := congrArg Complex.re h0; simp at this; linarith
      have hrc := Complex.cos_arg hz
      have hnorm_pos : 0 < ‖(⟨(wv r) 0, (wv r) 1⟩ : ℂ)‖ := norm_pos_iff.mpr hz
      change Real.cos (ang r) = (⟨(wv r) 0, (wv r) 1⟩ : ℂ).re / ‖(⟨(wv r) 0, (wv r) 1⟩ : ℂ)‖ at hrc
      rw [hrc]
      exact div_pos hre hnorm_pos
    have hbd : -Real.pi < ang r ∧ ang r ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have habs_lt : |ang r| < Real.pi / 2 := by
      by_contra! hge
      have hle_pi : |ang r| ≤ Real.pi := abs_le.mpr ⟨hbd.1.le, hbd.2⟩
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi hge
      rw [Real.cos_abs, Real.cos_pi_div_two] at hc
      linarith
    exact abs_lt.mp habs_lt
  have hinner_pair : ∀ r ∈ N, ∀ s ∈ N, r ≠ s → ⟪wv r, wv s⟫_ℝ ≤ 5 / 8 := by
    intro r hr s hs hrs
    obtain ⟨hr_er, hr_hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr_ne, hrA⟩ := Finset.mem_erase.mp hr_er
    obtain ⟨hs_er, hs_hi⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs_ne, hsA⟩ := Finset.mem_erase.mp hs_er
    dsimp only [wv]
    rw [hrot_inner]
    exact dir_inner_le_five_eighths
      (hsep p hp r hrA hr_ne.symm) hr_hi.le
      (hsep p hp s hsA hs_ne.symm) hs_hi.le
      (hsep r hrA s hsA hrs)
  have hang_inj : Set.InjOn ang N := by
    intro r hr s hs heq
    by_contra hne
    have hc := OMA.R_Erdos99_erdos_99_R3.unit_inner_of_arg_diff
      (hwv_norm r hr) (hwv_norm s hs) rfl rfl
    change ⟪wv r, wv s⟫_ℝ = Real.cos (ang r - ang s) at hc
    rw [heq, sub_self, Real.cos_zero] at hc
    linarith [hinner_pair r hr s hs hne]
  let θs : Finset ℝ := N.image ang
  have hθcard : 5 ≤ θs.card := by rwa [Finset.card_image_of_injOn hang_inj]
  let L : List ℝ := θs.sort (· ≤ ·)
  have hLlen : 5 ≤ L.length := by simpa [L, Finset.length_sort] using hθcard
  have hLle : L.Pairwise (· ≤ ·) := θs.pairwise_sort (· ≤ ·)
  have hLnodup : L.Nodup := θs.sort_nodup (· ≤ ·)
  let x : Fin 5 → ℝ := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hLlen)
  have hLmem : ∀ i : Fin 5, x i ∈ θs := fun i =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hLlt : ∀ (i j : Fin 5), i < j → x i < x j := by
    intro i j hij
    have hi : i.val < L.length := lt_of_lt_of_le i.isLt hLlen
    have hj : j.val < L.length := lt_of_lt_of_le j.isLt hLlen
    have hle' : x i ≤ x j := List.pairwise_iff_getElem.mp hLle i.val j.val hi hj hij
    have hne' : x i ≠ x j := fun heq => by
      have hinj := List.nodup_iff_injective_getElem.mp hLnodup
      have := hinj (a₁ := ⟨i.val, hi⟩) (a₂ := ⟨j.val, hj⟩) heq
      have hval : i.val = j.val := congrArg (fun t : Fin L.length => t.val) this
      omega
    exact lt_of_le_of_ne hle' hne'
  have hx_range : ∀ i : Fin 5, -(Real.pi / 2) < x i ∧ x i < Real.pi / 2 := by
    intro i
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem i)
    rw [← hxr]
    exact hang_range r hr
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hx_gap : ∀ (i j : Fin 5), i < j → (895 : ℝ) / 1000 < x j - x i := by
    intro i j hij
    obtain ⟨r, hr, hxr⟩ := Finset.mem_image.mp (hLmem i)
    obtain ⟨s, hs, hxs⟩ := Finset.mem_image.mp (hLmem j)
    have hlt := hLlt i j hij
    have hrs : r ≠ s := fun h => by rw [← hxr, ← hxs, h] at hlt; exact lt_irrefl _ hlt
    have hg := (arg_gap_gt_of_inner_le
      (hwv_norm r hr) (hwv_norm s hs) (hinner_pair r hr s hs hrs)
      (by norm_num) (by linarith) cos_895_gt).1
    change (ang r < ang s → 895 / 1000 < ang s - ang r) at hg
    rw [hxr, hxs] at hg
    exact hg hlt
  have g0 := hx_gap 0 1 (by decide)
  have g1 := hx_gap 1 2 (by decide)
  have g2 := hx_gap 2 3 (by decide)
  have g3 := hx_gap 3 4 (by decide)
  have r0 := (hx_range 0).1
  have r4 := (hx_range 4).2
  linarith
