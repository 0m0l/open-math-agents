import OMAStatements.S_mo_211581
import Mathlib

open OMA.S_mo_211581

theorem OMA.solution : type_of% @OMA.S_mo_211581.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Earthquake shear subgroup, antipode inversion, and trace variation
    intro s t γ
    have hdet : (shearE t).det = 1 := by rw [Matrix.det_fin_two]; simp [shearE]
    have h0 : shearE 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [shearE]
    have hadd_all : ∀ a b : ℝ, shearE (a + b) = shearE a * shearE b := fun a b => by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shearE, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hadd : shearE (s + t) = shearE s * shearE t := hadd_all s t
    have hinv : shearE (-t) = (shearE t)⁻¹ := by
      have hmul : shearE (-t) * shearE t = 1 := by rw [← hadd_all (-t) t, neg_add_cancel, h0]
      have hu : IsUnit (shearE t).det := by rw [hdet]; exact isUnit_one
      calc shearE (-t) = shearE (-t) * (shearE t * (shearE t)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
        _ = (shearE (-t) * shearE t) * (shearE t)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (shearE t)⁻¹ := by rw [hmul, Matrix.one_mul]
    have hvel : deriv (fun τ : ℝ => shearE (-τ) 0 1) 0 = -deriv (fun τ : ℝ => shearE τ 0 1) 0 := by
      simp [shearE]
    have htr : (shearE t * γ).trace = γ.trace + t * γ 1 0 := by
      simp [shearE, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hd_tr : ∀ k : ℝ, deriv (fun τ : ℝ => (shearE (k * τ) * γ).trace) 0 = k * γ 1 0 := fun k => by
      have hfn : (fun τ : ℝ => (shearE (k * τ) * γ).trace) =
          fun τ : ℝ => γ.trace + τ * (k * γ 1 0) := funext fun τ => by
        simp [shearE, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hfn]
      simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (k * γ 1 0)).const_add γ.trace).deriv
    have hd1 : deriv (fun τ : ℝ => (shearE τ * γ).trace) 0 = γ 1 0 := by
      simpa using hd_tr 1
    have hdm : deriv (fun τ : ℝ => (shearE (-τ) * γ).trace) 0 =
        -deriv (fun τ : ℝ => (shearE τ * γ).trace) 0 := by
      have h := hd_tr (-1)
      simp only [neg_one_mul] at h
      rw [h, hd1]
    exact ⟨hdet, h0, hadd, hinv, hvel, htr, hd1, hdm⟩
  · -- (2) Wolpert cosine-formula skew-symmetry
    intro m θ
    refine ⟨?_, Real.cos_pi_div_two, Real.cos_pi_div_three, ?_⟩
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => Real.cos_pi_sub (θ p)
    · rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  · -- (3) Kerckhoff twist-trace evenness, strict minimum at 0, and strict convexity
    intro s t
    have hcs : 0 < Real.cosh s := Real.cosh_pos s
    have hct : 0 < Real.cosh t := Real.cosh_pos t
    have hpos : 0 < twistTrace s t := by unfold twistTrace; positivity
    have heven : twistTrace s (-t) = twistTrace s t := by unfold twistTrace; rw [Real.cosh_neg]
    have hcosh_ge1 : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u => by
      rw [Real.cosh_eq]
      have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
      have h1 : Real.exp (u / 2) ^ 2 = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(u / 2)) ^ 2 = Real.exp (-u) := by rw [sq, ← Real.exp_add]; ring_nf
      have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hcosh_gt1 : t ≠ 0 → 1 < Real.cosh t := fun ht => by
      rw [Real.cosh_eq]
      have hne : Real.exp (t / 2) ≠ Real.exp (-(t / 2)) := by
        intro heq; have := Real.exp_injective heq; exact ht (by linarith)
      have hsq : 0 < (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; ring_nf
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    have hmin : twistTrace s 0 ≤ twistTrace s t := by
      unfold twistTrace; rw [Real.cosh_zero]; nlinarith [hcosh_ge1 t]
    have hsmin : t ≠ 0 → twistTrace s 0 < twistTrace s t := fun ht => by
      unfold twistTrace; rw [Real.cosh_zero]; nlinarith [hcosh_gt1 ht]
    have hd1 : ∀ τ : ℝ, deriv (twistTrace s) τ = 2 * Real.cosh s * Real.sinh τ := fun τ => by
      unfold twistTrace; exact ((Real.hasDerivAt_cosh τ).const_mul (2 * Real.cosh s)).deriv
    have hd2 : deriv (fun τ : ℝ => deriv (twistTrace s) τ) t = twistTrace s t := by
      rw [funext hd1]
      unfold twistTrace
      exact ((Real.hasDerivAt_sinh t).const_mul (2 * Real.cosh s)).deriv
    exact ⟨heven, hmin, hsmin, hd2, hpos⟩
