import OMAStatements.S_mo_311221

namespace OMA.P_mo_311221

open OMA.S_mo_311221

private def eVec (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private lemma partialDeriv_eq_of_hasDerivAt {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    {i : Fin 2} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t : ℝ => f (x + t • eVec i)) d 0) :
    partialDeriv i f x = d := by
  have hline : HasDerivAt (fun t : ℝ => x + t • eVec i) (eVec i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec i)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • eVec i) := by
    simpa using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • eVec i)) (fderiv ℝ f x (eVec i)) 0 := by
    simpa [Function.comp_def] using hf'.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma partialDeriv_const (i : Fin 2) (c : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv i (fun _ : Fin 2 → ℝ => c) x = 0 := by
  simp [partialDeriv]

private def g₀ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1

private noncomputable def f₀ (x : Fin 2 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 + (3 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def H₀ (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  let r2 := p.1 0 ^ 2 + p.1 1 ^ 2
  let s := p.1 0 * p.2 0 + p.1 1 * p.2 1
  let w2 := p.2 0 ^ 2 + p.2 1 ^ 2
  (1 / 4 : ℝ) * r2 ^ 2 + (3 / 2 : ℝ) * r2 + (r2 + 3) * s + (1 / 2 : ℝ) * (r2 + 3) * w2 + s ^ 2

private lemma isSmoothRiemannianMetric_g0 :
    IsSmoothRiemannianMetric Set.univ g₀ := by
  refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun x _ => ⟨Matrix.transpose_one, ?_⟩⟩
  intro v hv
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, v i * g₀ x i j * v j = v 0 ^ 2 + v 1 ^ 2 := by
    simp [g₀, Fin.sum_univ_two]
    ring
  rw [hsum]
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (v 1)]
  · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (v 0)]

private lemma christoffel_g0 (x : Fin 2 → ℝ) (k i j : Fin 2) :
    christoffel g₀ x k i j = 0 := by
  simp [christoffel, g₀, partialDeriv_const]

private lemma omegaG_g0 (x v dx dv δx δv : Fin 2 → ℝ) :
    omegaG g₀ x v dx dv δx δv =
      (dx 0 * δv 0 - dv 0 * δx 0) + (dx 1 * δv 1 - dv 1 * δx 1) := by
  simp [omegaG, g₀, partialDeriv_const, Fin.sum_univ_two]

private lemma contDiff_f0 : ContDiff ℝ ⊤ f₀ := by
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 1) := contDiff_apply ℝ ℝ 1
  have hr2 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  exact (contDiff_const.mul (hr2.pow 2)).add (contDiff_const.mul hr2)

private lemma partialDeriv_f0 (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i f₀ x = (x 0 ^ 2 + x 1 ^ 2 + 3) * x i := by
  have hdiff : DifferentiableAt ℝ f₀ x :=
    (contDiff_f0.differentiable (by simp)).differentiableAt
  fin_cases i
  · change partialDeriv 0 f₀ x = (x 0 ^ 2 + x 1 ^ 2 + 3) * x 0
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => f₀ (x + t • eVec 0)) =
        fun t : ℝ => (1 / 4 : ℝ) * ((x 0 + t) ^ 2 + x 1 ^ 2) ^ 2 +
          (3 / 2 : ℝ) * ((x 0 + t) ^ 2 + x 1 ^ 2) := by
      ext t; simp [f₀, eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hr : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2 + x 1 ^ 2) (2 * x 0) 0 := by
      exact ((ht.pow 2).add_const (x 1 ^ 2)).congr_deriv (by ring)
    have h1 := ((hr.pow 2).const_mul (1 / 4 : ℝ)).fun_add (hr.const_mul (3 / 2 : ℝ))
    exact h1.congr_deriv (by simp; ring)
  · change partialDeriv 1 f₀ x = (x 0 ^ 2 + x 1 ^ 2 + 3) * x 1
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => f₀ (x + t • eVec 1)) =
        fun t : ℝ => (1 / 4 : ℝ) * (x 0 ^ 2 + (x 1 + t) ^ 2) ^ 2 +
          (3 / 2 : ℝ) * (x 0 ^ 2 + (x 1 + t) ^ 2) := by
      ext t; simp [f₀, eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hr : HasDerivAt (fun t : ℝ => x 0 ^ 2 + (x 1 + t) ^ 2) (2 * x 1) 0 := by
      exact ((ht.pow 2).const_add (x 0 ^ 2)).congr_deriv (by ring)
    have h1 := ((hr.pow 2).const_mul (1 / 4 : ℝ)).fun_add (hr.const_mul (3 / 2 : ℝ))
    exact h1.congr_deriv (by simp; ring)

private lemma partialDeriv_partialDeriv_f0 (i j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv i (partialDeriv j f₀) x =
      if i = j then (x 0 ^ 2 + x 1 ^ 2 + 3) + 2 * x i ^ 2 else 2 * x 0 * x 1 := by
  have hpf : partialDeriv j f₀ = fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y j := by
    ext y; exact partialDeriv_f0 j y
  rw [hpf]
  have hdiff : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y j) x := by
    have h0 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ ℝ 0
    have h1 : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ ℝ 1
    have hj : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ => y j) := contDiff_apply ℝ ℝ j
    have hc : ContDiff ℝ ⊤ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y j) :=
      (((h0.pow 2).add (h1.pow 2)).add contDiff_const).mul hj
    exact (hc.differentiable (by simp)).differentiableAt
  fin_cases i <;> fin_cases j
  · change partialDeriv 0 (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 0) x =
      (x 0 ^ 2 + x 1 ^ 2 + 3) + 2 * x 0 ^ 2
    change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 0) x at hdiff
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => ((x + t • eVec 0) 0 ^ 2 + (x + t • eVec 0) 1 ^ 2 + 3) *
        (x + t • eVec 0) 0) =
        fun t : ℝ => ((x 0 + t) ^ 2 + x 1 ^ 2 + 3) * (x 0 + t) := by
      ext t; simp [eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hr : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2 + x 1 ^ 2 + 3) (2 * x 0) 0 := by
      exact (((ht.pow 2).add_const (x 1 ^ 2)).add_const 3).congr_deriv (by ring)
    exact (hr.fun_mul ht).congr_deriv (by simp; ring)
  · change partialDeriv 0 (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 1) x = 2 * x 0 * x 1
    change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 1) x at hdiff
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => ((x + t • eVec 0) 0 ^ 2 + (x + t • eVec 0) 1 ^ 2 + 3) *
        (x + t • eVec 0) 1) =
        fun t : ℝ => ((x 0 + t) ^ 2 + x 1 ^ 2 + 3) * x 1 := by
      ext t; simp [eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hr : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2 + x 1 ^ 2 + 3) (2 * x 0) 0 := by
      exact (((ht.pow 2).add_const (x 1 ^ 2)).add_const 3).congr_deriv (by ring)
    exact (hr.mul_const (x 1)).congr_deriv (by ring)
  · change partialDeriv 1 (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 0) x = 2 * x 0 * x 1
    change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 0) x at hdiff
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => ((x + t • eVec 1) 0 ^ 2 + (x + t • eVec 1) 1 ^ 2 + 3) *
        (x + t • eVec 1) 0) =
        fun t : ℝ => (x 0 ^ 2 + (x 1 + t) ^ 2 + 3) * x 0 := by
      ext t; simp [eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hr : HasDerivAt (fun t : ℝ => x 0 ^ 2 + (x 1 + t) ^ 2 + 3) (2 * x 1) 0 := by
      exact (((ht.pow 2).const_add (x 0 ^ 2)).add_const 3).congr_deriv (by ring)
    exact (hr.mul_const (x 0)).congr_deriv (by ring)
  · change partialDeriv 1 (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 1) x =
      (x 0 ^ 2 + x 1 ^ 2 + 3) + 2 * x 1 ^ 2
    change DifferentiableAt ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 2 + y 1 ^ 2 + 3) * y 1) x at hdiff
    apply partialDeriv_eq_of_hasDerivAt hdiff
    have hfun : (fun t : ℝ => ((x + t • eVec 1) 0 ^ 2 + (x + t • eVec 1) 1 ^ 2 + 3) *
        (x + t • eVec 1) 1) =
        fun t : ℝ => (x 0 ^ 2 + (x 1 + t) ^ 2 + 3) * (x 1 + t) := by
      ext t; simp [eVec]
    rw [hfun]
    have ht : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    have hr : HasDerivAt (fun t : ℝ => x 0 ^ 2 + (x 1 + t) ^ 2 + 3) (2 * x 1) 0 := by
      exact (((ht.pow 2).const_add (x 0 ^ 2)).add_const 3).congr_deriv (by ring)
    exact (hr.fun_mul ht).congr_deriv (by simp; ring)

private lemma taylorHam2_eq_H0 : taylorHam2 g₀ f₀ = H₀ := by
  ext ⟨x, v⟩
  simp only [taylorHam2, riemHessian, H₀, f₀, Fin.sum_univ_two, christoffel_g0,
    partialDeriv_f0, partialDeriv_partialDeriv_f0]
  norm_num
  ring

private lemma fderiv_H0 (x v δx δv : Fin 2 → ℝ) :
    fderiv ℝ H₀ (x, v) (δx, δv) =
      let r2 := x 0 ^ 2 + x 1 ^ 2
      let s := x 0 * v 0 + x 1 * v 1
      let w2 := v 0 ^ 2 + v 1 ^ 2
      let dr2 := 2 * (x 0 * δx 0 + x 1 * δx 1)
      let ds := x 0 * δv 0 + v 0 * δx 0 + x 1 * δv 1 + v 1 * δx 1
      let dw2 := 2 * (v 0 * δv 0 + v 1 * δv 1)
      ((1 / 2 : ℝ) * r2 + 3 / 2 + s + (1 / 2 : ℝ) * w2) * dr2 +
        (r2 + 3 + 2 * s) * ds + (1 / 2 : ℝ) * (r2 + 3) * dw2 := by
  let lx0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let lx1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let lv0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let lv1 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hlx0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 0) lx0 (x, v) :=
    lx0.hasFDerivAt
  have hlx1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.1 1) lx1 (x, v) :=
    lx1.hasFDerivAt
  have hlv0 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 0) lv0 (x, v) :=
    lv0.hasFDerivAt
  have hlv1 : HasFDerivAt (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => p.2 1) lv1 (x, v) :=
    lv1.hasFDerivAt
  have hr2 := (hlx0.pow 2).add (hlx1.pow 2)
  have hs := (hlx0.mul hlv0).add (hlx1.mul hlv1)
  have hw2 := (hlv0.pow 2).add (hlv1.pow 2)
  have hr2_3 := hr2.add_const (3 : ℝ)
  have hH0 :=
    ((((hr2.pow 2).const_mul (1 / 4 : ℝ)).add (hr2.const_mul (3 / 2 : ℝ))).add
      (hr2_3.mul hs)).add (((hr2_3.const_mul (1 / 2 : ℝ)).mul hw2).add (hs.pow 2))
  have hH : HasFDerivAt H₀ _ (x, v) :=
    hH0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => by
      simp only [H₀, Pi.add_apply, Pi.mul_apply]; ring)
  rw [hH.fderiv]
  simp [lx0, lx1, lv0, lv1]
  ring

private noncomputable def x₀ (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (8 / 3 * t), Real.sin (8 / 3 * t)]

private noncomputable def v₀ (t : ℝ) : Fin 2 → ℝ :=
  ![-(2 / 3 : ℝ) * Real.cos (8 / 3 * t) - (2 / 3 : ℝ) * Real.sin (8 / 3 * t),
    -(2 / 3 : ℝ) * Real.sin (8 / 3 * t) + (2 / 3 : ℝ) * Real.cos (8 / 3 * t)]

private noncomputable def dx₀ (t : ℝ) : Fin 2 → ℝ :=
  ![-(8 / 3 : ℝ) * Real.sin (8 / 3 * t), (8 / 3 : ℝ) * Real.cos (8 / 3 * t)]

private noncomputable def dv₀ (t : ℝ) : Fin 2 → ℝ :=
  ![(16 / 9 : ℝ) * Real.sin (8 / 3 * t) - (16 / 9 : ℝ) * Real.cos (8 / 3 * t),
    -(16 / 9 : ℝ) * Real.cos (8 / 3 * t) - (16 / 9 : ℝ) * Real.sin (8 / 3 * t)]

private lemma hasDerivAt_x0_v0 (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => x₀ s i) (dx₀ t i) t ∧
    HasDerivAt (fun s => v₀ s i) (dv₀ t i) t := by
  have hlin : HasDerivAt (fun s : ℝ => 8 / 3 * s) (8 / 3) t := by
    simpa using (hasDerivAt_id t).const_mul (8 / 3 : ℝ)
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (8 / 3 * s))
      (-(8 / 3 : ℝ) * Real.sin (8 / 3 * t)) t := by
    exact (Real.hasDerivAt_cos (8 / 3 * t)).comp t hlin |>.congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (8 / 3 * s))
      ((8 / 3 : ℝ) * Real.cos (8 / 3 * t)) t := by
    exact (Real.hasDerivAt_sin (8 / 3 * t)).comp t hlin |>.congr_deriv (by ring)
  fin_cases i
  · constructor
    · simpa [x₀, dx₀] using hcos
    · have hv := (hcos.const_mul (-(2 / 3 : ℝ))).fun_sub (hsin.const_mul (2 / 3 : ℝ))
      simpa [v₀, dv₀] using hv.congr_deriv (by ring)
  · constructor
    · simpa [x₀, dx₀] using hsin
    · have hv := (hsin.const_mul (-(2 / 3 : ℝ))).fun_add (hcos.const_mul (2 / 3 : ℝ))
      simpa [v₀, dv₀] using hv.congr_deriv (by ring)

private lemma hamilton_eq_orbit (t : ℝ) (δx δv : Fin 2 → ℝ) :
    omegaG g₀ (x₀ t) (v₀ t) (dx₀ t) (dv₀ t) δx δv =
      fderiv ℝ (taylorHam2 g₀ f₀) (x₀ t, v₀ t) (δx, δv) := by
  rw [omegaG_g0, taylorHam2_eq_H0, fderiv_H0]
  have hsc := Real.sin_sq_add_cos_sq (8 / 3 * t)
  have hr2 : x₀ t 0 ^ 2 + x₀ t 1 ^ 2 = 1 := by
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [hsc]
  have hs : x₀ t 0 * v₀ t 0 + x₀ t 1 * v₀ t 1 = -(2 / 3 : ℝ) := by
    simp only [x₀, v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(2 / 3 : ℝ) * hsc
  have hw2 : v₀ t 0 ^ 2 + v₀ t 1 ^ 2 = 8 / 9 := by
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination (8 / 9 : ℝ) * hsc
  dsimp only
  rw [hr2, hs, hw2]
  simp only [x₀, v₀, dx₀, dv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma periodic_orbit (t : ℝ) :
    x₀ (t + 3 * Real.pi / 4) = x₀ t ∧ v₀ (t + 3 * Real.pi / 4) = v₀ t := by
  have harg : 8 / 3 * (t + 3 * Real.pi / 4) = 8 / 3 * t + 2 * Real.pi := by ring
  constructor <;> (ext i; fin_cases i <;>
    simp [x₀, v₀, harg, Real.cos_add_two_pi, Real.sin_add_two_pi])

private lemma nontrivial_orbit :
    (x₀ 0, v₀ 0) ≠ (x₀ (3 * Real.pi / 8), v₀ (3 * Real.pi / 8)) := by
  intro h
  have h0 : x₀ 0 0 = x₀ (3 * Real.pi / 8) 0 := congrArg (fun p => p.1 0) h
  have harg : (8 / 3 : ℝ) * (3 * Real.pi / 8) = Real.pi := by ring
  simp only [x₀, Matrix.cons_val_zero, mul_zero, Real.cos_zero, harg, Real.cos_pi] at h0
  norm_num at h0

theorem solution : type_of% @OMA.S_mo_311221.main := by
  refine ⟨2, Set.univ, g₀, f₀, x₀, v₀, dx₀, dv₀, 3 * Real.pi / 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · exact isSmoothRiemannianMetric_g0
  · exact contDiff_f0.contDiffOn
  · positivity
  · intro t; trivial
  · exact hasDerivAt_x0_v0
  · exact hamilton_eq_orbit
  · exact periodic_orbit
  · exact ⟨0, 3 * Real.pi / 8, nontrivial_orbit⟩

end OMA.P_mo_311221

theorem OMA.solution : type_of% @OMA.S_mo_311221.main :=
  OMA.P_mo_311221.solution
