import OMAStatements.S_mo_207545
import Mathlib

open OMA.S_mo_207545

private lemma deriv2_nonpos_of_isLocalMax {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiff ℝ 2 f) (hm : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  have hd0 : deriv f x = 0 := hm.deriv_eq_zero
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  by_contra hpos
  push_neg at hpos
  have hgt : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv f (x + h) := by
    have htend : Filter.Tendsto (fun h : ℝ => (deriv f (x + h) - deriv f x) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv f) x)) := by
      simpa [div_eq_inv_mul] using (hf2 x).hasDerivAt.tendsto_slope_zero_right
    filter_upwards [htend.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with h hh hposh
    rw [hd0, sub_zero] at hh
    exact (div_pos_iff_of_pos_right hposh).mp hh
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp hgt
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hm
  obtain ⟨δ₂, hδ₂, h2⟩ := hm
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope f (show x < x + δ by linarith)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hpos_c : 0 < deriv f c := by
    have hmem : c - x ∈ Metric.ball (0 : ℝ) δ₁ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, sub_pos.mpr hc.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc.1)]
      have : δ < δ₁ := by simp only [δ]; linarith [hδ₁, min_le_left δ₁ δ₂]
      linarith [hc.2]
    have hval : 0 < deriv f (x + (c - x)) := h1 hmem
    rwa [show x + (c - x) = c by ring] at hval
  have hle_end : f (x + δ) ≤ f x := h2 (by
    rw [Real.dist_eq, show x + δ - x = δ by ring, abs_of_pos hδ]
    simp only [δ]; linarith [min_le_right δ₁ δ₂])
  have hslope_le : (f (x + δ) - f x) / (x + δ - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

private lemma deriv2_sq_add_const (c x : ℝ) :
    deriv (fun s => deriv (fun t : ℝ => t ^ 2 + c) s) x = 2 := by
  have h1 : deriv (fun t : ℝ => t ^ 2 + c) = fun s => 2 * s :=
    funext fun s => (by simpa using (hasDerivAt_pow 2 s).add_const c : HasDerivAt _ (2 * s) s).deriv
  rw [h1]
  have hd : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  exact hd.deriv

private lemma deriv2_sq_add_const_sq (c x : ℝ) :
    deriv (fun s => deriv (fun t : ℝ => (t ^ 2 + c) ^ 2) s) x = 12 * x ^ 2 + 4 * c := by
  have h1 : deriv (fun t : ℝ => (t ^ 2 + c) ^ 2) = fun s => 4 * s ^ 3 + 4 * c * s :=
    funext fun s => by
      have h := ((hasDerivAt_pow 2 s).add_const c).fun_pow 2
      have hv : ((2 : ℕ) : ℝ) * (s ^ 2 + c) ^ (2 - 1) * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) = 4 * s ^ 3 + 4 * c * s := by
        norm_num; ring
      exact (hv ▸ h).deriv
  rw [h1]
  have h2 := ((hasDerivAt_pow 3 x).const_mul 4).add ((hasDerivAt_id' x).const_mul (4 * c))
  have hv : 4 * ((3 : ℕ) * x ^ (3 - 1)) + 4 * c * 1 = 12 * x ^ 2 + 4 * c := by norm_num; ring
  exact (hv ▸ h2).deriv

theorem OMA.solution : type_of% @OMA.S_mo_207545.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Maximum principle for (1/4) Δ F
    intro F x₀ y₀ hfx hfy hmx hmy
    have hx := deriv2_nonpos_of_isLocalMax hfx hmx
    have hy := deriv2_nonpos_of_isLocalMax hfy hmy
    unfold lap2; linarith
  · -- (2) Strictly subharmonic functions have no local max and Z = ∅
    intro F hF
    refine ⟨?_, ?_⟩
    · rintro x₀ y₀ ⟨hmx, hmy⟩
      obtain ⟨hfx, hfy, hpos⟩ := hF x₀ y₀
      have hx := deriv2_nonpos_of_isLocalMax hfx hmx
      have hy := deriv2_nonpos_of_isLocalMax hfy hmy
      unfold lap2 at hpos; linarith
    · ext ⟨x, y⟩
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have hpos := (hF x y).2.2
      linarith
  · -- (3) Biholomorphic GL_n(ℂ) invariance of Hermitian complex Hessian
    intro n H A hH hdet
    have hHerm : (Matrix.conjTranspose A * H * A).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH.eq, Matrix.mul_assoc]
    have hdet_eq : (Matrix.conjTranspose A * H * A).det = star A.det * H.det * A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hdet_iff : (Matrix.conjTranspose A * H * A).det = 0 ↔ H.det = 0 := by
      rw [hdet_eq]
      have hne : A.det ≠ 0 := hdet.ne_zero
      have hst : star A.det ≠ 0 := star_ne_zero.mpr hne
      constructor
      · intro h
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)).resolve_left hst)
      · intro h; simp [h]
    have hzero_iff : Matrix.conjTranspose A * H * A = 0 ↔ H = 0 := by
      constructor
      · intro h
        have hAi : IsUnit (Matrix.conjTranspose A).det := by
          rw [Matrix.det_conjTranspose]; exact hdet.map (starRingEnd ℂ)
        have h1 : Matrix.conjTranspose A * H = 0 := by
          have hm := congr_arg (fun M => M * A⁻¹) h
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one,
            Matrix.zero_mul] at hm
          exact hm
        have hm := congr_arg (fun M => (Matrix.conjTranspose A)⁻¹ * M) h1
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAi, Matrix.one_mul,
          Matrix.mul_zero] at hm
        exact hm
      · intro h; simp [h]
    exact ⟨hHerm, hdet_eq, hdet_iff, hzero_iff⟩
  · -- (4) Explicit ℂ² models |z₁|² ± |z₂|² and |z₁|⁴ + |z₂|⁴
    intro x₁ y₁ x₂ y₂
    have h1 : lap2 (fun a b => a ^ 2 + b ^ 2) x₁ y₁ / 4 = 1 := by
      unfold lap2
      have hfn : (fun t : ℝ => x₁ ^ 2 + t ^ 2) = fun t => t ^ 2 + x₁ ^ 2 := funext fun t => add_comm _ _
      simp_rw [hfn]
      rw [deriv2_sq_add_const, deriv2_sq_add_const]; norm_num
    have h2 : lap2 (fun a b => -(a ^ 2 + b ^ 2)) x₂ y₂ / 4 = -1 := by
      unfold lap2
      have hfx : (fun s => deriv (fun t : ℝ => -(t ^ 2 + y₂ ^ 2)) s) = fun s => -(2 * s) :=
        funext fun s => (by simpa using ((hasDerivAt_pow 2 s).add_const (y₂ ^ 2)).fun_neg :
          HasDerivAt _ (-(2 * s)) s).deriv
      have hfy : (fun s => deriv (fun t : ℝ => -(x₂ ^ 2 + t ^ 2)) s) = fun s => -(2 * s) :=
        funext fun s => (by simpa using ((hasDerivAt_pow 2 s).const_add (x₂ ^ 2)).fun_neg :
          HasDerivAt _ (-(2 * s)) s).deriv
      have hd_neg : ∀ z : ℝ, deriv (fun s : ℝ => -(2 * s)) z = -2 := fun z => by
        have h : HasDerivAt (fun s : ℝ => -((2 : ℝ) * s)) (-2) z := by
          simpa using ((hasDerivAt_id' z).const_mul (2 : ℝ)).fun_neg
        exact h.deriv
      rw [hfx, hfy, hd_neg x₂, hd_neg y₂]
      norm_num
    have h3 : ∀ a b : ℝ, lap2 (fun p q => (p ^ 2 + q ^ 2) ^ 2) a b / 4 = 4 * (a ^ 2 + b ^ 2) :=
      fun a b => by
        unfold lap2
        have hfn : (fun t : ℝ => (a ^ 2 + t ^ 2) ^ 2) = fun t => (t ^ 2 + a ^ 2) ^ 2 :=
          funext fun t => by congr 1; ring
        simp_rw [hfn]
        rw [deriv2_sq_add_const_sq, deriv2_sq_add_const_sq]; ring
    have h4 : (lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x₁ y₁ / 4 = 0 ∧
        lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x₂ y₂ / 4 = 0) ↔
        (x₁ = 0 ∧ y₁ = 0 ∧ x₂ = 0 ∧ y₂ = 0) := by
      rw [h3 x₁ y₁, h3 x₂ y₂]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨by nlinarith [sq_nonneg x₁, sq_nonneg y₁],
               by nlinarith [sq_nonneg x₁, sq_nonneg y₁],
               by nlinarith [sq_nonneg x₂, sq_nonneg y₂],
               by nlinarith [sq_nonneg x₂, sq_nonneg y₂]⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num
    have h5 : (4 * (x₁ ^ 2 + y₁ ^ 2)) * (4 * (x₂ ^ 2 + y₂ ^ 2)) = 0 ↔
        (x₁ = 0 ∧ y₁ = 0) ∨ (x₂ = 0 ∧ y₂ = 0) := by
      rw [mul_eq_zero]
      constructor
      · rintro (ha | hb)
        · left; exact ⟨by nlinarith [sq_nonneg x₁, sq_nonneg y₁], by nlinarith [sq_nonneg x₁, sq_nonneg y₁]⟩
        · right; exact ⟨by nlinarith [sq_nonneg x₂, sq_nonneg y₂], by nlinarith [sq_nonneg x₂, sq_nonneg y₂]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
    exact ⟨h1, h2, h3 x₁ y₁, h4, h5⟩
