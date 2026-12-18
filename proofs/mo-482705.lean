import OMAStatements.S_mo_482705
import Mathlib
open OMA.S_mo_482705 in
theorem OMA.solution : type_of% @OMA.S_mo_482705.main := by
  intro i types multiplicity hi htypes
  dsimp only
  have hord : ∀ (F g : ℂ → ℂ) (x : ℂ), MeromorphicAt F x → AnalyticAt ℂ g x → g x ≠ 0 →
      meromorphicOrderAt (fun s => F s * g s) x = meromorphicOrderAt F x := by
    intro F g x hF hg hgx
    have h0 : meromorphicOrderAt g x = 0 := by
      rw [hg.meromorphicOrderAt_eq, analyticOrderAt_eq_zero.2 (Or.inr hgx)]
      rfl
    show meromorphicOrderAt (F * g) x = _
    rw [meromorphicOrderAt_mul hF hg.meromorphicAt, h0, add_zero]
  have hGam : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gammaℂ z ∧ Complex.Gammaℂ z ≠ 0 := by
    intro z hz
    have hne : Complex.Gammaℂ z ≠ 0 := by
      rw [Complex.Gammaℂ_def]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hz)
      rw [Ne, Complex.cpow_eq_zero_iff]
      simp [Real.pi_ne_zero]
    refine ⟨?_, hne⟩
    have := (Complex.differentiable_Gammaℂ_inv.analyticAt z).inv (inv_ne_zero hne)
    have e : (fun s => (Complex.Gammaℂ s)⁻¹)⁻¹ = Complex.Gammaℂ := by
      funext s
      simp
    rwa [e] at this
  have hre : ∀ a ∈ types, 0 < ((i : ℂ) - ((min a.1 a.2 : ℕ) : ℂ)).re := by
    intro a ha
    have := htypes a ha
    have hm : min a.1 a.2 < i := by omega
    have hm' : ((min a.1 a.2 : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast hm
    simp only [Complex.sub_re, Complex.natCast_re]
    linarith
  have harch : AnalyticAt ℂ (infinityFactor types multiplicity) (i : ℂ) ∧
      infinityFactor types multiplicity (i : ℂ) ≠ 0 := by
    constructor
    · unfold infinityFactor
      apply Finset.analyticAt_fun_prod
      intro a ha
      apply AnalyticAt.pow
      have hf : AnalyticAt ℂ (fun s : ℂ => s - ((min a.1 a.2 : ℕ) : ℂ)) (i : ℂ) := by fun_prop
      have hg : AnalyticAt ℂ Complex.Gammaℂ
          ((fun s : ℂ => s - ((min a.1 a.2 : ℕ) : ℂ)) (i : ℂ)) := (hGam _ (hre a ha)).1
      exact hg.comp_of_eq hf rfl
    · unfold infinityFactor
      rw [Finset.prod_ne_zero_iff]
      intro a ha
      exact pow_ne_zero _ (hGam _ (hre a ha)).2
  refine ⟨harch.1, harch.2, fun F hF => hord F _ _ hF harch.1 harch.2, ?_⟩
  intro m norm denominator hnorm hden
  have hbad : AnalyticAt ℂ (finiteFactor norm denominator) (i : ℂ) ∧
      finiteFactor norm denominator (i : ℂ) ≠ 0 := by
    constructor
    · unfold finiteFactor
      apply Finset.analyticAt_fun_prod
      intro j _
      have hd : Differentiable ℂ (fun s : ℂ =>
          (denominator j).eval (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ)))) := by
        have h1 : Differentiable ℂ (fun w : ℂ => (denominator j).eval w) :=
          Polynomial.differentiable _
        exact h1.comp (by fun_prop)
      exact (hd.analyticAt (i : ℂ)).inv (hden j)
    · unfold finiteFactor
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact inv_ne_zero (hden j)
  refine ⟨hbad.1, hbad.2, fun F hF => ?_⟩
  have h1 := hord F _ _ hF hbad.1 hbad.2
  have hFb : MeromorphicAt (fun s => F s * finiteFactor norm denominator s) (i : ℂ) :=
    hF.mul hbad.1.meromorphicAt
  exact (hord _ _ _ hFb harch.1 harch.2).trans h1
