import OMAStatements.S_arxiv_2512_22946
import Mathlib

namespace OMA.P2512

open Laplacian

variable {n : ℕ}

noncomputable def Lmap (τ : ℝ) (ξ η : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ :=
  (τ : ℂ) • (Complex.ofRealCLM.comp (innerSL ℝ ξ) + Complex.I • Complex.ofRealCLM.comp (innerSL ℝ η))

lemma Lmap_apply (τ : ℝ) (ξ η v : EuclideanSpace ℝ (Fin n)) :
    Lmap τ ξ η v = (τ : ℂ) * (((inner ℝ ξ v : ℝ) : ℂ) + Complex.I * ((inner ℝ η v : ℝ) : ℂ)) := by
  simp [Lmap]
  ring

lemma hasFDeriv_f (τ : ℝ) (ξ η c y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y => Complex.exp (Lmap τ ξ η (y - c)))
      (Complex.exp (Lmap τ ξ η (y - c)) • Lmap τ ξ η) y := by
  have h1 : HasFDerivAt (fun y => Lmap τ ξ η (y - c)) (Lmap τ ξ η) y := by
    have := (Lmap τ ξ η).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const c)
    simpa [Function.comp_def] using this
  exact h1.cexp

lemma fderiv_f (τ : ℝ) (ξ η c : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => Complex.exp (Lmap τ ξ η (y - c))) =
      fun y => Complex.exp (Lmap τ ξ η (y - c)) • Lmap τ ξ η := by
  funext y
  exact (hasFDeriv_f τ ξ η c y).fderiv

lemma second (τ : ℝ) (ξ η c z v : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (fun y => Complex.exp (Lmap τ ξ η (y - c))) z ![v, v] =
      Complex.exp (Lmap τ ξ η (z - c)) * (Lmap τ ξ η v * Lmap τ ξ η v) := by
  rw [iteratedFDeriv_two_apply, fderiv_f]
  have h := ((hasFDeriv_f τ ξ η c z).smul_const (Lmap τ ξ η)).fderiv
  rw [h]
  simp [smul_eq_mul]
  ring

end OMA.P2512

open OMA.P2512 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_22946.main := by
  intro n τ ξ η c h1 h2 h3 x
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) =>
      Complex.exp ((τ : ℂ) * (((inner ℝ ξ (y - c) : ℝ) : ℂ) +
        Complex.I * ((inner ℝ η (y - c) : ℝ) : ℂ)))) =
      fun y => Complex.exp (Lmap τ ξ η (y - c)) := by
    funext y; rw [Lmap_apply]
  rw [hfun, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [second]
  rw [← Finset.mul_sum]
  have hξ : ∑ i, ξ i ^ 2 = 1 := by
    have := h1
    rw [EuclideanSpace.norm_eq] at this
    have h' := congrArg (· ^ 2) this
    simp only [one_pow] at h'
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h'
    simpa [Real.norm_eq_abs, sq_abs] using h'
  have hη : ∑ i, η i ^ 2 = 1 := by
    have := h2
    rw [EuclideanSpace.norm_eq] at this
    have h' := congrArg (· ^ 2) this
    simp only [one_pow] at h'
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h'
    simpa [Real.norm_eq_abs, sq_abs] using h'
  have hξη : ∑ i, ξ i * η i = 0 := by
    rw [← h3]
    simp [PiLp.inner_apply, mul_comm]
  have key : ∑ i, Lmap τ ξ η (EuclideanSpace.basisFun (Fin n) ℝ i) *
      Lmap τ ξ η (EuclideanSpace.basisFun (Fin n) ℝ i) = 0 := by
    have hterm : ∀ i, Lmap τ ξ η (EuclideanSpace.basisFun (Fin n) ℝ i) *
        Lmap τ ξ η (EuclideanSpace.basisFun (Fin n) ℝ i) =
        (τ : ℂ) ^ 2 * (((ξ i ^ 2 : ℝ) : ℂ) - ((η i ^ 2 : ℝ) : ℂ) +
          2 * Complex.I * ((ξ i * η i : ℝ) : ℂ)) := by
      intro i
      rw [Lmap_apply]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right, conj_trivial]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [← Complex.ofReal_sum, hξ, hη, hξη]
    simp
  rw [key, mul_zero]
