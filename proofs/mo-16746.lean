import OMAStatements.S_mo_16746
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_16746

theorem OMA.mo16746_coord (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := by
  have := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := x)
  simpa using this

theorem OMA.mo16746_Dhas (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (j : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (D f j) ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have := hf.fderiv_right (m := 1) (by norm_num)
    exact (this.differentiable (by norm_num)) x
  have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1:ℝ)) x)
  rw [ContinuousLinearMap.comp_zero, zero_add] at this
  exact this


theorem OMA.mo16746_DL (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (i j k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    D (L i j f) k x =
      x i * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
        + D f j x * (if i = k then 1 else 0)
      - (x j * fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
        + D f i x * (if j = k then 1 else 0)) := by
  have h := ((OMA.mo16746_coord i x).mul (OMA.mo16746_Dhas f hf j x)).sub
    ((OMA.mo16746_coord j x).mul (OMA.mo16746_Dhas f hf i x))
  have e : D (L i j f) k x = fderiv ℝ ((fun y : EuclideanSpace ℝ (Fin 3) => y i) * D f j -
      (fun y : EuclideanSpace ℝ (Fin 3) => y j) * D f i) x (EuclideanSpace.single k 1) := rfl
  rw [e, h.fderiv]
  simp

theorem OMA.mo16746_DE (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (k : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    D (Eul f) k x = ∑ i, (x i *
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
        + D f i x * (if i = k then 1 else 0)) := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (OMA.mo16746_coord i x).mul (OMA.mo16746_Dhas f hf i x))
  have e : D (Eul f) k x = fderiv ℝ (fun y => ∑ i, ((fun y : EuclideanSpace ℝ (Fin 3) => y i) * D f i) y) x (EuclideanSpace.single k 1) := rfl
  rw [e, h.fderiv]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_16746.main := by
  intro f hf x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have s01 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have s02 := hs (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
  have s12 := hs (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x
  rw [hlap, EuclideanSpace.real_norm_sq_eq]
  simp only [L, Eul, OMA.mo16746_DL f hf, OMA.mo16746_DE f hf, iteratedFDeriv_two_apply,
    EuclideanSpace.basisFun_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, if_true,
    if_false, Matrix.cons_val_two, Matrix.head_cons]
  rw [s01, s02, s12]
  ring
