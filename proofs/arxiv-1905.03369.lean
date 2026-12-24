import OMAStatements.S_arxiv_1905_03369
import Mathlib

open OMA.S_arxiv_1905_03369
open scoped ContDiff

namespace OMAHelp

noncomputable def D (v : ℝ × ℝ) (H : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := fun p => fderiv ℝ H p v

lemma smooth (v : ℝ × ℝ) {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (D v H) := by
  unfold D
  exact (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma hx {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (x t : ℝ) :
    HasDerivAt (fun y => H (y, t)) (D (1, 0) H (x, t)) x := by
  have h1 : DifferentiableAt ℝ H (x, t) := (hH.differentiable (by simp)).differentiableAt
  have h2 : HasDerivAt (fun y : ℝ => (y, t)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  exact h1.hasFDerivAt.comp_hasDerivAt x h2

lemma ht {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (x t : ℝ) :
    HasDerivAt (fun s => H (x, s)) (D (0, 1) H (x, t)) t := by
  have h1 : DifferentiableAt ℝ H (x, t) := (hH.differentiable (by simp)).differentiableAt
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact h1.hasFDerivAt.comp_hasDerivAt t h2

lemma second (v w : ℝ × ℝ) {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    D w (D v H) p = fderiv ℝ (fderiv ℝ H) p w v := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) p := (h1.differentiable (by simp)).differentiableAt
  unfold D
  rw [fderiv_clm_apply h2 (differentiableAt_const v)]
  simp

lemma comm (v w : ℝ × ℝ) {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (p : ℝ × ℝ) :
    D w (D v H) p = D v (D w H) p := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hs : IsSymmSndFDerivAt ℝ H p :=
    hH.contDiffAt.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h2)
  rw [second v w hH, second w v hH]
  exact hs w v

lemma key (q : ℝ → ℝ → ℝ) (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => q p.1 p.2)) (hm : IsMKdV q)
    (s : ℝ) (hs : s ^ 2 = 1) : IsKdV (fun x t => q x t ^ 2 + s * dx q x t) := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun p => q p.1 p.2 := ⟨_, rfl⟩
  rw [← hFdef] at hF
  have hq : ∀ x t, q x t = F (x, t) := by
    intro x t; rw [hFdef]
  have hA := smooth (1, 0) hF
  have hB := smooth (1, 0) hA
  have hC := smooth (1, 0) hB
  have hE := smooth (0, 1) hF
  have edx : ∀ x t, dx q x t = D (1, 0) F (x, t) := by
    intro x t
    unfold dx
    simp only [hq]
    exact (hx hF x t).deriv
  have edt : ∀ x t, dt q x t = D (0, 1) F (x, t) := by
    intro x t
    unfold dt
    simp only [hq]
    exact (ht hF x t).deriv
  have edxxx : ∀ x t, dxxx q x t = D (1, 0) (D (1, 0) (D (1, 0) F)) (x, t) := by
    intro x t
    unfold dxxx
    simp only [hq]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have a : deriv (fun y => F (y, t)) = fun y => D (1, 0) F (y, t) :=
      funext fun y => (hx hF y t).deriv
    have b : deriv (fun y => D (1, 0) F (y, t)) = fun y => D (1, 0) (D (1, 0) F) (y, t) :=
      funext fun y => (hx hA y t).deriv
    rw [a, b]
    exact (hx hB x t).deriv
  intro x t
  have M : ∀ y, D (0, 1) F (y, t) - 6 * F (y, t) ^ 2 * D (1, 0) F (y, t)
      + D (1, 0) (D (1, 0) (D (1, 0) F)) (y, t) = 0 := by
    intro y
    have := hm y t
    rw [edt, edx, edxxx, hq] at this
    exact this
  have M' : D (1, 0) (D (0, 1) F) (x, t)
      - (6 * (2 * F (x, t) * D (1, 0) F (x, t)) * D (1, 0) F (x, t)
          + 6 * F (x, t) ^ 2 * D (1, 0) (D (1, 0) F) (x, t))
      + D (1, 0) (D (1, 0) (D (1, 0) (D (1, 0) F))) (x, t) = 0 := by
    have h := ((hx hE x t).sub ((((hx hF x t).pow 2).const_mul 6).mul (hx hA x t))).add (hx hC x t)
    have h0 : HasDerivAt (fun y => D (0, 1) F (y, t) - 6 * F (y, t) ^ 2 * D (1, 0) F (y, t)
        + D (1, 0) (D (1, 0) (D (1, 0) F)) (y, t)) 0 x := by
      simp only [M]
      exact hasDerivAt_const x (0 : ℝ)
    have := h.unique h0
    simpa using this
  have ut : dt (fun x t => q x t ^ 2 + s * dx q x t) x t
      = 2 * F (x, t) * D (0, 1) F (x, t) + s * D (0, 1) (D (1, 0) F) (x, t) := by
    unfold dt
    simp only [edx]
    simp only [hq]
    have h := ((ht hF x t).pow 2).add ((ht hA x t).const_mul s)
    refine h.deriv.trans ?_
    simp
  have d1 : ∀ y, HasDerivAt (fun y => F (y, t) ^ 2 + s * D (1, 0) F (y, t))
      (2 * F (y, t) * D (1, 0) F (y, t) + s * D (1, 0) (D (1, 0) F) (y, t)) y := by
    intro y
    have h := ((hx hF y t).pow 2).add ((hx hA y t).const_mul s)
    refine h.congr_deriv ?_
    simp
  have d2 : ∀ y, HasDerivAt
      (fun y => 2 * F (y, t) * D (1, 0) F (y, t) + s * D (1, 0) (D (1, 0) F) (y, t))
      (2 * D (1, 0) F (y, t) * D (1, 0) F (y, t) + 2 * F (y, t) * D (1, 0) (D (1, 0) F) (y, t)
        + s * D (1, 0) (D (1, 0) (D (1, 0) F)) (y, t)) y := by
    intro y
    exact (((hx hF y t).const_mul 2).mul (hx hA y t)).add ((hx hB y t).const_mul s)
  have d3 : HasDerivAt
      (fun y => 2 * D (1, 0) F (y, t) * D (1, 0) F (y, t) + 2 * F (y, t) * D (1, 0) (D (1, 0) F) (y, t)
        + s * D (1, 0) (D (1, 0) (D (1, 0) F)) (y, t))
      (2 * D (1, 0) (D (1, 0) F) (x, t) * D (1, 0) F (x, t)
        + 2 * D (1, 0) F (x, t) * D (1, 0) (D (1, 0) F) (x, t)
        + (2 * D (1, 0) F (x, t) * D (1, 0) (D (1, 0) F) (x, t)
          + 2 * F (x, t) * D (1, 0) (D (1, 0) (D (1, 0) F)) (x, t))
        + s * D (1, 0) (D (1, 0) (D (1, 0) (D (1, 0) F))) (x, t)) x := by
    exact ((((hx hA x t).const_mul 2).mul (hx hA x t)).add
      (((hx hF x t).const_mul 2).mul (hx hB x t))).add ((hx hC x t).const_mul s)
  have ux : dx (fun x t => q x t ^ 2 + s * dx q x t) x t
      = 2 * F (x, t) * D (1, 0) F (x, t) + s * D (1, 0) (D (1, 0) F) (x, t) := by
    unfold dx
    simp only [← dx.eq_def]
    simp only [edx]
    simp only [hq]
    exact (d1 x).deriv
  have uxxx : dxxx (fun x t => q x t ^ 2 + s * dx q x t) x t
      = 2 * D (1, 0) (D (1, 0) F) (x, t) * D (1, 0) F (x, t)
        + 2 * D (1, 0) F (x, t) * D (1, 0) (D (1, 0) F) (x, t)
        + (2 * D (1, 0) F (x, t) * D (1, 0) (D (1, 0) F) (x, t)
          + 2 * F (x, t) * D (1, 0) (D (1, 0) (D (1, 0) F)) (x, t))
        + s * D (1, 0) (D (1, 0) (D (1, 0) (D (1, 0) F))) (x, t) := by
    unfold dxxx
    have e : (fun y => q y t ^ 2 + s * dx q y t) = fun y => F (y, t) ^ 2 + s * D (1, 0) F (y, t) := by
      funext y
      rw [edx, hq]
    rw [e, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    rw [funext fun y => (d1 y).deriv, funext fun y => (d2 y).deriv]
    exact d3.deriv
  rw [ut, ux, uxxx]
  simp only [edx, hq]
  rw [comm (1, 0) (0, 1) hF (x, t)]
  have M0 := M x
  linear_combination (2 * F (x, t)) * M0 + s * M'
    - (6 * D (1, 0) F (x, t) * D (1, 0) (D (1, 0) F) (x, t)) * hs

end OMAHelp

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_03369.main := by
  intro q hF hm
  constructor
  · have h := OMAHelp.key q hF hm (-1) (by norm_num)
    simpa [← sub_eq_add_neg] using h
  · have h := OMAHelp.key q hF hm 1 (by norm_num)
    simpa using h
