import OMAStatements.S_mo_233735

open OMA.S_mo_233735

private theorem scaleLeft
    {m : ℕ} (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (c : ℂ) (a b : Fin m → ℂ) :
    cplxBil m Q (fun i => c * a i) b = c * cplxBil m Q a b := by
  let x : Fin m → ℝ := fun i => (a i).re
  let y : Fin m → ℝ := fun i => (a i).im
  have hr : (fun i => (c * a i).re) = c.re • x - c.im • y := by
    funext i
    simp [Complex.mul_re, x, y]
  have hi : (fun i => (c * a i).im) = c.re • y + c.im • x := by
    funext i
    simp [Complex.mul_im, x, y]
  unfold cplxBil
  rw [hr, hi]
  apply Complex.ext <;>
    simp [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, x, y] <;> ring

private theorem swapBil
    {m : ℕ} (Q : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ)
    (sym : ∀ x y, Q x y = Q y x) (a b : Fin m → ℂ) :
    cplxBil m Q a b = cplxBil m Q b a := by
  unfold cplxBil
  rw [sym (fun i => (a i).re) (fun i => (b i).re),
    sym (fun i => (a i).im) (fun i => (b i).im),
    sym (fun i => (a i).re) (fun i => (b i).im),
    sym (fun i => (a i).im) (fun i => (b i).re)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_233735.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m Q c a sym
    have scaleRight (d : ℂ) (u v : Fin m → ℂ) :
        cplxBil m Q u (fun i => d * v i) = d * cplxBil m Q u v := by
      rw [swapBil Q sym u, scaleLeft, swapBil Q sym v u]
    have diag : cplxBil m Q (fun i => c * a i) (fun i => c * a i) =
        c ^ 2 * cplxBil m Q a a := by
      rw [scaleLeft, scaleRight, pow_two, mul_assoc]
    have hs : (fun i => star (c * a i)) = fun i => star c * (star a) i := by
      funext i
      change star (c * a i) = star c * star (a i)
      rw [star_mul, mul_comm]
    have mixed : cplxBil m Q (fun i => c * a i) (fun i => star (c * a i)) =
        (Complex.normSq c : ℂ) * cplxBil m Q a (star a) := by
      rw [hs, scaleLeft, scaleRight, ← mul_assoc]
      exact congrArg (fun z : ℂ => z * cplxBil m Q a (star a)) (Complex.mul_conj c)
    have hnorm : ‖cplxBil m Q (fun i => c * a i) (fun i => c * a i)‖ +
        ‖cplxBil m Q (fun i => c * a i) (fun i => star (c * a i))‖ =
        ‖c‖ ^ 2 * (‖cplxBil m Q a a‖ + ‖cplxBil m Q a (star a)‖) := by
      rw [diag, mixed, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg c),
        ← Complex.sq_norm, mul_add]
    refine ⟨diag, mixed, hnorm, ?_⟩
    intro hc
    rw [hnorm, mul_pos_iff_of_pos_left (pow_pos (norm_pos_iff.mpr hc) 2)]
  · intro m Q a sym
    let x : Fin m → ℝ := fun i => (a i).re
    let y : Fin m → ℝ := fun i => (a i).im
    have hr : (fun i => ((star a) i).re) = x := by
      funext i
      change (star (a i)).re = _
      simp [Complex.star_def, x]
    have hi : (fun i => ((star a) i).im) = -y := by
      funext i
      change (star (a i)).im = _
      simp [Complex.star_def, y]
    have mixed : cplxBil m Q a (star a) = (↑(Q x x) : ℂ) + ↑(Q y y) := by
      unfold cplxBil
      rw [hr, hi]
      change ((↑(Q x x) : ℂ) - ↑(Q y (-y))) +
        Complex.I * ((↑(Q x (-y)) : ℂ) + ↑(Q y x)) = _
      simp [sym y x, sub_neg_eq_add]
    refine ⟨mixed, ?_⟩
    intro pos
    constructor
    · intro hp ha
      subst a
      have hz : (fun _ : Fin m => (0 : ℝ)) = 0 := rfl
      simpa [cplxBil, hz] using hp
    · intro ha
      have nonneg (v : Fin m → ℝ) : 0 ≤ Q v v := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (pos v hv).le
      have hsum : 0 < Q x x + Q y y := by
        by_cases hx : x = 0
        · have hy : y ≠ 0 := by
            intro hy
            apply ha
            funext i
            apply Complex.ext
            · exact congrFun hx i
            · exact congrFun hy i
          exact add_pos_of_nonneg_of_pos (nonneg x) (pos y hy)
        · exact add_pos_of_pos_of_nonneg (pos x hx) (nonneg y)
      rw [mixed, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsum]
      exact add_pos_of_nonneg_of_pos (norm_nonneg _) hsum
  · have h₁ : cplxBil 2 hypBil ![1, 1] ![1, 1] = 0 := by
      norm_num [cplxBil, hypBil, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im]
    have h₂ : cplxBil 2 hypBil ![1, 1] (fun i => star ((![1, 1] : Fin 2 → ℂ) i)) = 0 := by
      norm_num [cplxBil, hypBil, Complex.star_def, Complex.ext_iff, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im]
    have h₃ : cplxBil 2 hypBil ![1, Complex.I] ![1, Complex.I] = 2 := by
      norm_num [cplxBil, hypBil, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im]
    have h₄ : cplxBil 2 hypBil ![1, Complex.I]
        (fun i => star ((![1, Complex.I] : Fin 2 → ℂ) i)) = 0 := by
      norm_num [cplxBil, hypBil, Complex.star_def, Complex.ext_iff, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im]
    refine ⟨h₁, h₂, h₃, h₄, ?_⟩
    rw [h₃, h₄, norm_zero, add_zero]
    exact norm_pos_iff.mpr (by norm_num)
