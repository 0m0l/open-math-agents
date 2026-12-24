import OMAReductions.R_riemannZeta_simple_prop_lt_R2_H2_R1

open ZetaZeros

namespace OMA.Proof_riemannZeta_simple_prop_lt_R2_H2_R1_H1

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf0 : 0 ≤ f 0)
    (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t).deriv]
        exact hf' t (le_of_lt (by simpa [interior_Ici] using ht)))
  intro t ht
  exact hf0.trans (hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht)

private lemma sin_le_id (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => u - Real.sin u)
    (f' := fun u => 1 - Real.cos u)
    (fun u => (hasDerivAt_id u).sub (Real.hasDerivAt_sin u))
    (by norm_num)
    (fun u _ => by linarith [Real.cos_le_one u])
    t ht
  linarith

private lemma one_sub_sq_div_two_le_cos (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (f' := fun u => u - Real.sin u)
    (fun u => by
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2) (-u) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv
          (by norm_num; try ring)
      exact (h1.sub h2).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sin_le_id u hu])
    t ht
  linarith

private lemma sub_cube_div_six_le_sin (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.sin u - (u - u ^ 3 / 6))
    (f' := fun u => Real.cos u - (1 - u ^ 2 / 2))
    (fun u => by
      have h1 := Real.hasDerivAt_sin u
      have h2 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - u ^ 2 / 2) u :=
        ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv
          (by norm_num; ring)
      exact h1.sub h2)
    (by norm_num)
    (fun u hu => by linarith [one_sub_sq_div_two_le_cos u hu])
    t ht
  linarith

private lemma cos_le_taylor4 (t : ℝ) (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (f' := fun u => Real.sin u - (u - u ^ 3 / 6))
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24) (-u + u ^ 3 / 6) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by norm_num; ring)
      exact (h1.sub (Real.hasDerivAt_cos u)).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sub_cube_div_six_le_sin u hu])
    t ht
  linarith

private lemma sin_le_taylor5 (t : ℝ) (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (f' := fun u => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => x - x ^ 3 / 6 + x ^ 5 / 120)
          (1 - u ^ 2 / 2 + u ^ 4 / 24) u :=
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
          ((hasDerivAt_pow 5 u).div_const 120)).congr_deriv (by norm_num; ring)
      exact h1.sub (Real.hasDerivAt_sin u))
    (by norm_num)
    (fun u hu => by linarith [cos_le_taylor4 u hu])
    t ht
  linarith

private lemma taylor6_le_cos (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun u => Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
    (f' := fun u => (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u)
    (fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)
          (-u + u ^ 3 / 6 - u ^ 5 / 120) u :=
        ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 4 u).div_const 24)).sub
          ((hasDerivAt_pow 6 u).div_const 720)).congr_deriv (by norm_num; ring)
      exact ((Real.hasDerivAt_cos u).sub h1).congr_deriv (by ring))
    (by norm_num)
    (fun u hu => by linarith [sin_le_taylor5 u hu])
    t ht
  linarith

private lemma montgomery_upper_bound :
    2 - montgomeryTaylorConst⁻¹ ≤ (3559 : ℝ) / 5292 := by
  set x : ℝ := 1 / √2 with hx_def
  have hs2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_pos : 0 < x := by positivity
  have hx_sq : x ^ 2 = 1 / 2 := by
    rw [hx_def, div_pow, one_pow, hs2_sq]
  have hx_lt_one : x < 1 := by
    rw [hx_def, div_lt_one hs2_pos]
    nlinarith
  have hsin_pos : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])
  have hcos_lb : (4379 : ℝ) / 5760 ≤ Real.cos x := by
    have h6 := taylor6_le_cos x hx_pos.le
    have h4 : x ^ 4 = 1 / 4 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (1 / 2) ^ 2 := by rw [hx_sq]
        _ = 1 / 4 := by norm_num
    have h6p : x ^ 6 = 1 / 8 := by
      calc x ^ 6 = (x ^ 2) ^ 3 := by ring
        _ = (1 / 2) ^ 3 := by rw [hx_sq]
        _ = 1 / 8 := by norm_num
    linarith
  have hcos_pos : 0 < Real.cos x := by linarith
  have hsin_ub : Real.sin x ≤ (441 : ℝ) / 480 * x := by
    have h5 := sin_le_taylor5 x hx_pos.le
    have h3 : x ^ 3 = x * (1 / 2) := by
      calc x ^ 3 = x * x ^ 2 := by ring
        _ = x * (1 / 2) := by rw [hx_sq]
    have h5p : x ^ 5 = x * (1 / 4) := by
      calc x ^ 5 = x * (x ^ 2) ^ 2 := by ring
        _ = x * (1 / 2) ^ 2 := by rw [hx_sq]
        _ = x * (1 / 4) := by norm_num
    linarith
  have hratio : (4379 : ℝ) / 5292 ≤ x * Real.cos x / Real.sin x := by
    rw [le_div_iff₀ hsin_pos]
    nlinarith
  have hmt : montgomeryTaylorConst⁻¹ = 1 / 2 + x * Real.cos x / Real.sin x := by
    unfold montgomeryTaylorConst
    rw [← hx_def, Real.tan_eq_sin_div_cos, inv_div]
    have hs2_ne : √2 ≠ 0 := hs2_pos.ne'
    have hsin_ne : Real.sin x ≠ 0 := hsin_pos.ne'
    have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
    have hmul : x * √2 = 1 := by
      rw [hx_def]
      field_simp
    field_simp
    rw [hs2_sq]
    have hmul' : Real.cos x * (√2 * 2) = 2 * (Real.cos x * 2 * x) := by
      have : √2 = 2 * x := by
        rw [hx_def]
        field_simp
        linarith [hs2_sq]
      rw [this]; ring
    linarith
  linarith

end OMA.Proof_riemannZeta_simple_prop_lt_R2_H2_R1_H1

theorem OMA.solution : OMA.R_riemannZeta_simple_prop_lt_R2_H2_R1.H1 := by
  refine ⟨OMA.Proof_riemannZeta_simple_prop_lt_R2_H2_R1_H1.montgomery_upper_bound, ?_⟩
  intro a b hb hab hT
  have hlt_rat : (3559 : ℝ) / 5292 < (a : ℝ) / b := by
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5292) hb_pos]
    have hcast : (3559 : ℝ) * b < 5292 * a := by exact_mod_cast hab
    linarith
  refine ⟨lt_of_le_of_lt OMA.Proof_riemannZeta_simple_prop_lt_R2_H2_R1_H1.montgomery_upper_bound hlt_rat, ?_⟩
  intro j _
  obtain ⟨T₀, hT₀⟩ := hT
  refine ⟨T₀, fun T hT => ?_⟩
  have hmul : j * (a * N riemannZeta T (2 * T)) ≤ j * (b * Ns riemannZeta T (2 * T)) :=
    Nat.mul_le_mul_left j (hT₀ T hT)
  have hmul' : j * a * N riemannZeta T (2 * T) ≤ j * b * Ns riemannZeta T (2 * T) := by
    simpa [Nat.mul_assoc] using hmul
  exact le_trans hmul' (Nat.le_add_right _ _)
