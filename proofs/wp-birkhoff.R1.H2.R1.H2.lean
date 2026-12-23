import OMAReductions.R_wp_birkhoff_R1_H2_R1

-- Credit: @longvvy

open Set Metric Filter Topology

namespace BirkhoffGerm

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_eq_coords (u : E) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_eq_coords (u w : E) : @inner ℝ E _ u w = u 0 * w 0 + u 1 * w 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_lincomb (α β : ℝ) (u w : E) :
    ‖α • u + β • w‖ ^ 2 =
      α ^ 2 * ‖u‖ ^ 2 + 2 * α * β * @inner ℝ E _ u w + β ^ 2 * ‖w‖ ^ 2 := by
  simp only [norm_sq_eq_coords, inner_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma norm_sq_add_smul_add_smul (a₀ a₁ a₂ : E) (t : ℝ) :
    ‖a₀ + t • a₁ + t ^ 2 • a₂‖ ^ 2 =
      ‖a₀‖ ^ 2 +
      (2 * @inner ℝ E _ a₀ a₁) * t +
      (‖a₁‖ ^ 2 + 2 * @inner ℝ E _ a₀ a₂) * t ^ 2 +
      (2 * @inner ℝ E _ a₁ a₂) * t ^ 3 +
      ‖a₂‖ ^ 2 * t ^ 4 := by
  simp only [norm_sq_eq_coords, inner_eq_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma deg4_zero_of_five_roots {c₀ c₁ c₂ c₃ c₄ h : ℝ} (hh : h ≠ 0)
    (h0 : c₀ + c₁ * 0 + c₂ * 0 ^ 2 + c₃ * 0 ^ 3 + c₄ * 0 ^ 4 = 0)
    (hp1 : c₀ + c₁ * h + c₂ * h ^ 2 + c₃ * h ^ 3 + c₄ * h ^ 4 = 0)
    (hm1 : c₀ + c₁ * (-h) + c₂ * (-h) ^ 2 + c₃ * (-h) ^ 3 + c₄ * (-h) ^ 4 = 0)
    (hp2 : c₀ + c₁ * (2 * h) + c₂ * (2 * h) ^ 2 + c₃ * (2 * h) ^ 3 + c₄ * (2 * h) ^ 4 = 0)
    (hm2 : c₀ + c₁ * (-(2 * h)) + c₂ * (-(2 * h)) ^ 2 + c₃ * (-(2 * h)) ^ 3 + c₄ * (-(2 * h)) ^ 4 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have hc0 : c₀ = 0 := by linarith
  subst hc0
  have he1 : h ^ 2 * (c₂ + c₄ * h ^ 2) = 0 := by linarith
  have he2 : h ^ 2 * (c₂ + 4 * c₄ * h ^ 2) = 0 := by linarith
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have he1' : c₂ + c₄ * h ^ 2 = 0 := (mul_eq_zero.mp he1).resolve_left hh2
  have he2' : c₂ + 4 * c₄ * h ^ 2 = 0 := (mul_eq_zero.mp he2).resolve_left hh2
  have hc4h : c₄ * h ^ 2 = 0 := by linarith
  have hc4 : c₄ = 0 := (mul_eq_zero.mp hc4h).resolve_right hh2
  have hc2 : c₂ = 0 := by linarith
  have ho1 : h * (c₁ + c₃ * h ^ 2) = 0 := by linarith
  have ho2 : h * (c₁ + 4 * c₃ * h ^ 2) = 0 := by linarith
  have ho1' : c₁ + c₃ * h ^ 2 = 0 := (mul_eq_zero.mp ho1).resolve_left hh
  have ho2' : c₁ + 4 * c₃ * h ^ 2 = 0 := (mul_eq_zero.mp ho2).resolve_left hh
  have hc3h : c₃ * h ^ 2 = 0 := by linarith
  have hc3 : c₃ = 0 := (mul_eq_zero.mp hc3h).resolve_right hh2
  have hc1 : c₁ = 0 := by linarith
  exact ⟨rfl, hc1, hc2, hc3, hc4⟩

private lemma norm_C_eq_one_on_arc (C : E ≃ᵃ[ℝ] E) (x₀ : E) (δ : ℝ)
    (hgerm : ∀ z : E, dist z x₀ < δ → (‖z‖ ≤ 1 ↔ ‖C z‖ ≤ 1))
    {z : E} (hz : ‖z‖ = 1) (hdist : dist z x₀ < δ) : ‖C z‖ = 1 := by
  have hle : ‖C z‖ ≤ 1 := (hgerm z hdist).mp (le_of_eq hz)
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  have hcont : Continuous C := C.toContinuousAffineEquiv.continuous
  have hopen : IsOpen {w : E | ‖C w‖ < 1} := isOpen_lt (continuous_norm.comp hcont) continuous_const
  have hmem : z ∈ {w : E | ‖C w‖ < 1} := hlt
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.isOpen_iff.mp hopen z hmem
  set r := min r₁ (δ - dist z x₀) with hr_def
  have hrpos : 0 < r := lt_min hr₁pos (sub_pos.mpr hdist)
  set w : E := (1 + r / 2) • z
  have hdwz : dist w z < r := by
    rw [dist_eq_norm]
    have hsub : w - z = (r / 2) • z := by
      ext i
      simp [w]
      ring
    rw [hsub, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hrpos)]
    linarith
  have hdwz1 : dist w z < r₁ := lt_of_lt_of_le hdwz (min_le_left _ _)
  have hCwl : ‖C w‖ < 1 := hr₁ (Metric.mem_ball.mpr hdwz1)
  have hdw0 : dist w x₀ < δ := by
    have htri := dist_triangle w z x₀
    have hdz : dist w z < δ - dist z x₀ := lt_of_lt_of_le hdwz (min_le_right _ _)
    linarith
  have hwnorm_le : ‖w‖ ≤ 1 := (hgerm w hdw0).mpr (le_of_lt hCwl)
  have hwnorm : ‖w‖ = 1 + r / 2 := by
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

private lemma basis_decomp (x₀ e₂ y : E) (hx₀sq : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 1)
    (he₂0 : e₂ 0 = -(x₀ 1)) (he₂1 : e₂ 1 = x₀ 0) :
    y = (@inner ℝ E _ y x₀) • x₀ + (@inner ℝ E _ y e₂) • e₂ := by
  ext i
  fin_cases i
  · change y 0 = (@inner ℝ E _ y x₀) * x₀ 0 + (@inner ℝ E _ y e₂) * e₂ 0
    rw [inner_eq_coords, inner_eq_coords, he₂0, he₂1]
    linear_combination -y 0 * hx₀sq
  · change y 1 = (@inner ℝ E _ y x₀) * x₀ 1 + (@inner ℝ E _ y e₂) * e₂ 1
    rw [inner_eq_coords, inner_eq_coords, he₂0, he₂1]
    linear_combination -y 1 * hx₀sq

private lemma norm_C_eq_norm (C : E ≃ᵃ[ℝ] E) (x₀ : E) (hx₀ : ‖x₀‖ = 1)
    (hgerm : ∀ᶠ z in 𝓝 x₀, z ∈ closedBall (0 : E) 1 ↔ C z ∈ closedBall (0 : E) 1) :
    ∀ y : E, ‖C y‖ = ‖y‖ := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgerm
  have hgerm' : ∀ z : E, dist z x₀ < δ → (‖z‖ ≤ 1 ↔ ‖C z‖ ≤ 1) := by
    intro z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hδ hz
  let e₁ : E := x₀
  let e₂ : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(x₀ 1), x₀ 0]
  have hx₀sq : x₀ 0 ^ 2 + x₀ 1 ^ 2 = 1 := by
    have := norm_sq_eq_coords x₀
    rw [hx₀, one_pow] at this
    exact this.symm
  have he₂0 : e₂ 0 = -(x₀ 1) := rfl
  have he₂1 : e₂ 1 = x₀ 0 := rfl
  let L : E ≃ₗ[ℝ] E := C.linear
  let v : E := C 0
  have hC_eq : ∀ y : E, C y = L y + v := by
    intro y
    have h : C (y +ᵥ (0 : E)) = C.linear y +ᵥ C 0 := C.map_vadd (0 : E) y
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  let u : ℝ → E := fun t => ((1 - t ^ 2) / (1 + t ^ 2)) • e₁ + ((2 * t) / (1 + t ^ 2)) • e₂
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := by
    intro t
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsq : ‖u t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_coords]
      simp only [u, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₂0, he₂1]
      field_simp [hden.ne']
      linear_combination (1 + t ^ 2) ^ 2 * hx₀sq
    nlinarith [norm_nonneg (u t)]
  have hu_dist : ∀ t : ℝ, |t| < δ / 2 → dist (u t) x₀ < δ := by
    intro t ht
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsq : dist (u t) x₀ ^ 2 = 4 * t ^ 2 / (1 + t ^ 2) := by
      rw [dist_eq_norm, norm_sq_eq_coords]
      simp only [u, e₁, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₂0, he₂1]
      field_simp [hden.ne']
      linear_combination 4 * t ^ 2 * (1 + t ^ 2) * hx₀sq
    have hle1 : 4 * t ^ 2 / (1 + t ^ 2) ≤ 4 * t ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg t]
    have ht2 : t ^ 2 < (δ / 2) ^ 2 := by
      rw [← sq_abs t]
      exact sq_lt_sq' (by linarith [abs_nonneg t]) ht
    have hd2 : dist (u t) x₀ ^ 2 < δ ^ 2 := by linarith
    nlinarith [dist_nonneg (x := u t) (y := x₀)]
  let a₀ : E := L e₁ + v
  let a₁ : E := (2 : ℝ) • L e₂
  let a₂ : E := v - L e₁
  have hpoly : ∀ t : ℝ, |t| < δ / 2 →
      (‖a₀‖ ^ 2 - 1) +
      (2 * @inner ℝ E _ a₀ a₁) * t +
      (‖a₁‖ ^ 2 + 2 * @inner ℝ E _ a₀ a₂ - 2) * t ^ 2 +
      (2 * @inner ℝ E _ a₁ a₂) * t ^ 3 +
      (‖a₂‖ ^ 2 - 1) * t ^ 4 = 0 := by
    intro t ht
    have hden : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have hCu : ‖C (u t)‖ = 1 := norm_C_eq_one_on_arc C x₀ δ hgerm' (hu_norm t) (hu_dist t ht)
    have hscale : (1 + t ^ 2) • C (u t) = a₀ + t • a₁ + t ^ 2 • a₂ := by
      rw [hC_eq (u t)]
      simp only [u, map_add, map_smul, a₀, a₁, a₂]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden]
      ring
    have hnorm_scale : ‖a₀ + t • a₁ + t ^ 2 • a₂‖ ^ 2 = (1 + t ^ 2) ^ 2 := by
      rw [← hscale, norm_smul, hCu, mul_one, Real.norm_eq_abs, sq_abs]
    rw [norm_sq_add_smul_add_smul] at hnorm_scale
    linarith
  set h : ℝ := δ / 5 with hh_def
  have hhpos : 0 < h := by rw [hh_def]; linarith
  have hh : h ≠ 0 := hhpos.ne'
  have h0_lt : |(0 : ℝ)| < δ / 2 := by simp; linarith
  have hp1_lt : |h| < δ / 2 := by rw [abs_of_pos hhpos, hh_def]; linarith
  have hm1_lt : |-h| < δ / 2 := by rw [abs_neg, abs_of_pos hhpos, hh_def]; linarith
  have hp2_lt : |2 * h| < δ / 2 := by rw [abs_of_pos (by linarith), hh_def]; linarith
  have hm2_lt : |-(2 * h)| < δ / 2 := by rw [abs_neg, abs_of_pos (by linarith), hh_def]; linarith
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := deg4_zero_of_five_roots hh
    (hpoly 0 h0_lt) (hpoly h hp1_lt) (hpoly (-h) hm1_lt)
    (hpoly (2 * h) hp2_lt) (hpoly (-(2 * h)) hm2_lt)
  have hv_e1 : @inner ℝ E _ (L e₁) v = 0 := by
    simp only [a₀, a₂, norm_sq_eq_coords, inner_eq_coords, PiLp.add_apply, PiLp.sub_apply] at hc0 hc4 ⊢
    linarith
  have hv_e2 : @inner ℝ E _ (L e₂) v = 0 := by
    simp only [a₀, a₁, a₂, inner_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc1 hc3 ⊢
    linarith
  have hLe1_Le2 : @inner ℝ E _ (L e₁) (L e₂) = 0 := by
    simp only [a₀, a₁, a₂, inner_eq_coords, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc1 hc3 ⊢
    linarith
  have hv_zero : v = 0 := by
    let w : E := L.symm v
    have hw_decomp : w = (@inner ℝ E _ w e₁) • e₁ + (@inner ℝ E _ w e₂) • e₂ :=
      basis_decomp x₀ e₂ w hx₀sq he₂0 he₂1
    have hv_eq : v = (@inner ℝ E _ w e₁) • L e₁ + (@inner ℝ E _ w e₂) • L e₂ := by
      have h1 : L w = v := L.apply_symm_apply v
      rw [← h1]
      conv_lhs => rw [hw_decomp]
      simp [map_add, map_smul]
    have hinner : @inner ℝ E _ v v = 0 := by
      have h0 : @inner ℝ E _ ((@inner ℝ E _ w e₁) • L e₁ + (@inner ℝ E _ w e₂) • L e₂) v = 0 := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, hv_e1, hv_e2]
        simp
      rwa [← hv_eq] at h0
    have hv_norm_sq : ‖v‖ ^ 2 = 0 := by
      rw [norm_sq_eq_coords]
      rw [inner_eq_coords] at hinner
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv_norm_sq)
  have hLe1_norm : ‖L e₁‖ ^ 2 = 1 := by
    simp only [a₀, hv_zero, add_zero] at hc0
    linarith
  have hLe2_norm : ‖L e₂‖ ^ 2 = 1 := by
    have ha0a2 : @inner ℝ E _ a₀ a₂ = -‖L e₁‖ ^ 2 := by
      simp only [a₀, a₂, hv_zero, add_zero, zero_sub, norm_sq_eq_coords, inner_eq_coords, PiLp.neg_apply]
      ring
    have ha1_sq : ‖a₁‖ ^ 2 = 4 * ‖L e₂‖ ^ 2 := by
      simp only [a₁, norm_sq_eq_coords, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [ha1_sq, ha0a2, hLe1_norm] at hc2
    linarith
  intro y
  have hy_decomp : y = (@inner ℝ E _ y e₁) • e₁ + (@inner ℝ E _ y e₂) • e₂ :=
    basis_decomp x₀ e₂ y hx₀sq he₂0 he₂1
  have hy_norm_sq : ‖y‖ ^ 2 = (@inner ℝ E _ y e₁) ^ 2 + (@inner ℝ E _ y e₂) ^ 2 := by
    simp only [norm_sq_eq_coords, inner_eq_coords, e₁, he₂0, he₂1]
    linear_combination -(y 0 ^ 2 + y 1 ^ 2) * hx₀sq
  have hCy_eq : C y = (@inner ℝ E _ y e₁) • L e₁ + (@inner ℝ E _ y e₂) • L e₂ := by
    rw [hC_eq, hv_zero, add_zero]
    conv_lhs => rw [hy_decomp]
    simp [map_add, map_smul]
  have hCy_norm_sq : ‖C y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [hCy_eq, norm_sq_lincomb, hLe1_norm, hLe2_norm, hLe1_Le2, hy_norm_sq]
    ring
  nlinarith [norm_nonneg (C y), norm_nonneg y]

end BirkhoffGerm

theorem OMA.solution : OMA.R_wp_birkhoff_R1_H2_R1.H2 := by
  intro A B x hx hgerm
  let D : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
  let hA := A.toContinuousAffineEquiv.toHomeomorph
  let C : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := A.trans B.symm
  let x₀ : EuclideanSpace ℝ (Fin 2) := A.symm x
  have hx₀_fr : x₀ ∈ frontier D := by
    have h1 : x ∈ frontier (hA '' D) := hx
    rw [← hA.image_frontier D] at h1
    obtain ⟨z, hz, hzx⟩ := h1
    have hzx' : z = x₀ := by
      have : A z = x := hzx
      simp [x₀, ← this]
    rwa [← hzx']
  have hx₀_norm : ‖x₀‖ = 1 := by
    rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hx₀_fr
    simpa [Metric.mem_sphere, dist_zero_right] using hx₀_fr
  have hgerm' : ∀ᶠ z in 𝓝 x₀, z ∈ D ↔ C z ∈ D := by
    have hcont : ContinuousAt hA x₀ := hA.continuous.continuousAt
    have hAx₀ : hA x₀ = x := A.apply_symm_apply x
    have hpull : ∀ᶠ z in 𝓝 x₀, A z ∈ A '' D ↔ A z ∈ B '' D := by
      have := hcont.tendsto.eventually (hAx₀.symm ▸ hgerm)
      exact this
    filter_upwards [hpull] with z hz
    have hL : A z ∈ A '' D ↔ z ∈ D := A.injective.mem_set_image
    have hR : A z ∈ B '' D ↔ C z ∈ D := by
      constructor
      · rintro ⟨w, hw, hBw⟩
        have : C z = w := by
          change B.symm (A z) = w
          rw [← hBw, B.symm_apply_apply]
        rwa [this]
      · intro hCz
        exact ⟨C z, hCz, B.apply_symm_apply (A z)⟩
    exact hL.symm.trans (hz.trans hR)
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 2), ‖C y‖ = ‖y‖ :=
    BirkhoffGerm.norm_C_eq_norm C x₀ hx₀_norm hgerm'
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨C z, ?_, B.apply_symm_apply (A z)⟩
    simpa [D, Metric.mem_closedBall, dist_zero_right, hnorm z] using hz
  · rintro ⟨w, hw, rfl⟩
    refine ⟨C.symm w, ?_, ?_⟩
    · have h1 : ‖C (C.symm w)‖ = ‖C.symm w‖ := hnorm (C.symm w)
      rw [C.apply_symm_apply] at h1
      simpa [D, Metric.mem_closedBall, dist_zero_right, ← h1] using hw
    · change A (A.symm (B w)) = B w
      exact A.apply_symm_apply (B w)
