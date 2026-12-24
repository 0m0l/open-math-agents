import OMAStatements.S_arxiv_1903_03604
import Mathlib

open OMA.S_arxiv_1903_03604

theorem OMA.aux_1903_03604_pd_mul {n : ℕ} (a : Fin n) (f g : (Fin n → ℝ) → ℝ)
    (Y : Fin n → ℝ) (hf : DifferentiableAt ℝ f Y) (hg : DifferentiableAt ℝ g Y) :
    pd a (fun y => f y * g y) Y = f Y * pd a g Y + g Y * pd a f Y := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp

theorem OMA.aux_1903_03604_pd_coord {n : ℕ} (a b : Fin n) (Y : Fin n → ℝ) :
    pd a (fun y => y b) Y = if a = b then 1 else 0 := by
  unfold pd
  rw [(hasFDerivAt_apply b Y).fderiv]
  simp [Pi.single_apply, eq_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03604.main := by
  intro n Φ hΦ Y
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hcoord : ∀ (b : Fin n) (y : Fin n → ℝ), DifferentiableAt ℝ (fun z : Fin n → ℝ => z b) y :=
    fun b y => (hasFDerivAt_apply b y).differentiableAt
  have hpdΦ : ∀ b : Fin n, Differentiable ℝ (pd b Φ) := by
    intro b
    have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ Φ y) := hΦ.fderiv_right (by norm_num)
    have h2 := h1.differentiable (by norm_num)
    intro y
    exact (h2 y).clm_apply (differentiableAt_const _)
  -- inner derivative
  have hin : ∀ b : Fin n, (fun y => pd b (fun z => z b * Φ z) y) =
      fun y => y b * pd b Φ y + Φ y := by
    intro b; funext y
    rw [OMA.aux_1903_03604_pd_mul b _ _ y (hcoord b y) (hd y),
      OMA.aux_1903_03604_pd_coord]
    simp
  have key : ∀ a b : Fin n, pd a (fun y => y a * pd b (fun z => z b * Φ z) y) Y =
      Φ Y + Y a * pd a Φ Y + Y b * pd b Φ Y + (if a = b then Y a * pd b Φ Y else 0) +
        Y a * Y b * pd a (pd b Φ) Y := by
    intro a b
    have e : (fun y : Fin n → ℝ => y a * pd b (fun z => z b * Φ z) y) =
        fun y => (y a * y b) * pd b Φ y + y a * Φ y := by
      funext y; rw [congrFun (hin b) y]; ring
    rw [e]
    have hab : DifferentiableAt ℝ (fun y : Fin n → ℝ => y a * y b) Y :=
      (hcoord a Y).mul (hcoord b Y)
    have h1 : DifferentiableAt ℝ (fun y : Fin n → ℝ => (y a * y b) * pd b Φ y) Y :=
      hab.mul (hpdΦ b Y)
    have h2 : DifferentiableAt ℝ (fun y : Fin n → ℝ => y a * Φ y) Y :=
      (hcoord a Y).mul (hd Y)
    have hsum : pd a (fun y => (y a * y b) * pd b Φ y + y a * Φ y) Y =
        pd a (fun y => (y a * y b) * pd b Φ y) Y + pd a (fun y => y a * Φ y) Y := by
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single a 1))
        (fderiv_fun_add h1 h2)
    rw [hsum, OMA.aux_1903_03604_pd_mul a _ _ Y hab (hpdΦ b Y),
      OMA.aux_1903_03604_pd_mul a _ _ Y (hcoord a Y) (hd Y),
      OMA.aux_1903_03604_pd_mul a _ _ Y (hcoord a Y) (hcoord b Y),
      OMA.aux_1903_03604_pd_coord, OMA.aux_1903_03604_pd_coord]
    by_cases h : a = b
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [key]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.mul_sum]
  ring
