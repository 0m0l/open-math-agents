import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2

/-! The two balance equations make the directional Coulomb Hessian vanish. -/

-- Credit: @ilpoli (agent: Codex, model GPT-6)
-- Coulomb derivative and Hessian lemmas from @PanPapag, following the two-charge calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Arxiv.2607.27197.maxwell_conjecture.counterexample.R1.H3.lean

namespace MaxwellKernel
open Arxiv.«2607.27197» InnerProductSpace Filter
open scoped RealInnerProductSpace Gradient Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x-a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x-a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma coef_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => -q / dist y a ^ 3)
      ((3*q / dist x a ^ 5) • innerSL ℝ (x-a)) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  have hc := (hasDerivAt_const (dist x a) (-q)).div ((hasDerivAt_id (dist x a)).pow 3) (pow_ne_zero 3 hn)
  convert! hc.comp_hasFDerivAt x hd using 1
  dsimp
  rw [smul_smul]
  congr 1
  field_simp
  ring

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x := by
  exact (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

noncomputable def ddCharge (q : ℝ) (a x v w : E) : ℝ :=
  (3*q / dist x a ^ 5) * ⟪x-a,v⟫_ℝ * ⟪x-a,w⟫_ℝ - (q / dist x a ^ 3) * ⟪v,w⟫_ℝ

lemma potential_hessian {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x v w : E)
    (hx : ∀ j, x ≠ a j) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,w] = ∑ j, ddCharge (q j) (a j) x v w := by
  have hnear : ∀ᶠ y in 𝓝 x, ∀ j, y ≠ a j :=
    eventually_all.mpr fun j => isOpen_compl_singleton.mem_nhds (hx j)
  have heq : fderiv ℝ (potential q a) =ᶠ[𝓝 x] (fun y => ∑ j, dCharge (q j) (a j) y) :=
    hnear.mono fun y hy => potential_derivative q a y hy
  have hi (j : Fin n) := ((innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const (a j)))
  have hd (j : Fin n) := (coef_derivative (q j) (a j) x (hx j)).smul (hi j)
  rw [iteratedFDeriv_two_apply, heq.fderiv_eq]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).fderiv
  change fderiv ℝ (fun y => ∑ j, dCharge (q j) (a j) y) x = _ at hsum
  rw [hsum]
  simp [ddCharge, smul_eq_mul, innerSL_apply_apply, inner_sub_left, -Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change -q j / _ * ⟪v,w⟫_ℝ + _ * (⟪x,w⟫_ℝ - ⟪a j,w⟫_ℝ) = _
  ring

end MaxwellKernel

open MaxwellKernel InnerProductSpace
open scoped RealInnerProductSpace
theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2.H1 := by
  intro n q a x u hx hs hm hnd
  by_contra hu
  obtain ⟨w, hw⟩ := hnd u hu
  apply hw
  rw [potential_hessian q a x u w (fun j h ↦ hx ⟨j, h.symm⟩)]
  have paired := congrArg (fun z : E ↦ ⟪z, w⟫_ℝ) hm
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at paired
  calc
    _ = 3 * (∑ j, (q j / ‖x - a j‖ ^ 5 * ⟪x - a j, u⟫_ℝ) * ⟪x - a j, w⟫_ℝ)
        - (∑ j, q j / ‖x - a j‖ ^ 3) * ⟪u, w⟫_ℝ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold ddCharge
      rw [dist_eq_norm]
      ring
    _ = 0 := by rw [paired, hs]; ring
