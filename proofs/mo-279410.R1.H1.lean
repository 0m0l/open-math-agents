import OMAReductions.R_mo_279410_R1

-- Credit: @chaselario
open OMA.S_mo_279410
open scoped BigOperators ContDiff

private noncomputable def wm (A : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, A (x 0) * (1 + x 2 ^ 2), 0, -(A (x 0) * x 2);
    0, 0, A (x 0), 0;
    0, -(A (x 0) * x 2), 0, A (x 0)]

private noncomputable def wmInv (A : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
    0, 1 / A (x 0), 0, x 2 / A (x 0);
    0, 0, 1 / A (x 0), 0;
    0, x 2 / A (x 0), 0, (1 + x 2 ^ 2) / A (x 0)]

private theorem wm_inv (A : ℝ → ℝ) (hA : ∀ t, 0 < A t) (x : Point 4) :
    (wm A x)⁻¹ = wmInv A x := by
  apply Matrix.inv_eq_right_inv
  have ha : A (x 0) ≠ 0 := (hA _).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wm, wmInv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    field_simp [ha] <;> ring

private noncomputable def wmD (A : ℝ → ℝ) (x : Point 4) (i : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let b := if i = 0 then deriv A (x 0) else 0
  let e : ℝ := if i = 2 then 1 else 0
  !![0, 0, 0, 0;
    0, b * (1 + x 2 ^ 2) + A (x 0) * (2 * x 2 * e), 0,
      -(b * x 2 + A (x 0) * e);
    0, 0, b, 0;
    0, -(b * x 2 + A (x 0) * e), 0, b]

private theorem partial_const4 (c : ℝ) (x : Point 4) (i : Fin 4) :
    partialAt (fun _ : Point 4 => c) x i = 0 := by simp [partialAt]

private theorem wm_partial (A : ℝ → ℝ) (hA : Differentiable ℝ A)
    (x : Point 4) (i j k : Fin 4) :
    partialAt (fun y => wm A y j k) x i = wmD A x i j k := by
  have ha := (hA (x 0)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
  change HasFDerivAt (fun y : Point 4 => A (y 0)) _ x at ha
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have hq := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).add (hy.fun_mul hy)
  have h11 := ha.fun_mul hq
  change HasFDerivAt (fun y : Point 4 => A (y 0) * (1 + y 2 * y 2)) _ x at h11
  have h13 := (ha.fun_mul hy).neg
  change HasFDerivAt (fun y : Point 4 => -(A (y 0) * y 2)) _ x at h13
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [wm, wmD, pow_two, partialAt, ha.fderiv, h11.fderiv, h13.fderiv,
      Pi.single_apply, smul_eq_mul] <;> ring

private noncomputable def C2 (A : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b := deriv A (x 0)
  let h := b / (2 * A (x 0))
  !![0, 0, -b / 2, 0;
    0, x 2 * (1/2), 0, -1/2;
    h, 0, 0, 0;
    0, (x 2 ^ 2 - 1)/2, 0, -(x 2 * (1/2))]

private noncomputable def C3 (A : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b := deriv A (x 0)
  let h := b / (2 * A (x 0))
  !![0, b * x 2 / 2, 0, -b/2;
    0, 0, -1/2, 0;
    0, 1/2, 0, 0;
    h, 0, -(x 2 * (1/2)), 0]

private theorem wm_C2 (A : ℝ → ℝ) (hA : Differentiable ℝ A) (hp : ∀ t, 0 < A t)
    (x : Point 4) (l j : Fin 4) :
    christoffel (wm A) x l 2 j = C2 A x l j := by
  have ha : A (x 0) ≠ 0 := (hp _).ne'
  fin_cases l <;> fin_cases j <;>
    simp [christoffel, wm_inv A hp, wm_partial A hA, wmD, wmInv, C2, Fin.sum_univ_four] <;>
    field_simp [ha] <;> ring

private theorem wm_C3 (A : ℝ → ℝ) (hA : Differentiable ℝ A) (hp : ∀ t, 0 < A t)
    (x : Point 4) (l j : Fin 4) :
    christoffel (wm A) x l 3 j = C3 A x l j := by
  have ha : A (x 0) ≠ 0 := (hp _).ne'
  fin_cases l <;> fin_cases j <;>
    simp [christoffel, wm_inv A hp, wm_partial A hA, wmD, wmInv, C3, Fin.sum_univ_four] <;>
    field_simp [ha] <;> ring

private theorem wm_symm (A : ℝ → ℝ) (x : Point 4) (l i j : Fin 4) :
    christoffel (wm A) x l i j = christoffel (wm A) x l j i := by
  have h : (fun y => wm A y i j) = (fun y => wm A y j i) := by
    funext y
    fin_cases i <;> fin_cases j <;> rfl
  simp only [christoffel, h]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem wm_ricDiff (A : ℝ → ℝ) (hA : Differentiable ℝ A) (hp : ∀ t, 0 < A t) :
    (∑ i : Fin 4, curvatureComponent (wm A) 0 i i 2 2) -
      (∑ i : Fin 4, curvatureComponent (wm A) 0 i i 3 3) = -1 := by
  have h2 := wm_C2 A hA hp
  have h3 := wm_C3 A hA hp
  have h2r (x : Point 4) (l j : Fin 4) :
      christoffel (wm A) x l j 2 = C2 A x l j :=
    (wm_symm A x l j 2).trans (h2 x l j)
  have h3r (x : Point 4) (l j : Fin 4) :
      christoffel (wm A) x l j 3 = C3 A x l j :=
    (wm_symm A x l j 3).trans (h3 x l j)
  have hy1 := (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) (0 : Point 4)).mul_const (2⁻¹ : ℝ)
  have hd1 : partialAt (fun x : Point 4 => x 2 * (2⁻¹ : ℝ)) 0 2 = 2⁻¹ := by
    rw [partialAt, hy1.fderiv]; simp
  have hd2 : partialAt (fun x : Point 4 => -(x 2 * (2⁻¹ : ℝ))) 0 2 = -(2⁻¹) := by
    change partialAt (-fun x : Point 4 => x 2 * (2⁻¹ : ℝ)) 0 2 = -(2⁻¹)
    rw [partialAt, hy1.neg.fderiv]; simp
  simp only [curvatureComponent, Fin.sum_univ_four]
  simp_rw [h2, h3, h2r, h3r]
  simp [C2, C3, partial_const4]
  rw [hd1, hd2]
  ring

theorem OMA.solution : OMA.R_mo_279410_R1.H1 := by
  intro g f T hT hper hf hp hg hE
  let A : ℝ → ℝ := fun t => f t ^ 2
  have hA : Differentiable ℝ A := by
    exact (hf.differentiable (by simp)).fun_pow 2
  have hAp : ∀ t, 0 < A t := fun t => pow_pos (hp t) _
  have hg' : g = wm A := funext hg
  subst g
  obtain ⟨_, _, c, hc⟩ := hE
  have h22 := hc 0 2 2
  have h33 := hc 0 3 3
  have hsame : wm A 0 2 2 = wm A 0 3 3 := rfl
  have hd := wm_ricDiff A hA hAp
  rw [h22, h33, hsame] at hd
  linarith
