import OMAStatements.S_mo_204430
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
open OMA.S_mo_204430

/-!
Gaussian Monte Carlo quadrature for arbitrary measurable integrands.
Under the product measure the coordinates are i.i.d. with law `μ`
(`iIndepFun_iff_map_fun_eq_infinitePi_map₀`, `Measure.infinitePi_map_eval`), so the samples
`g (x i)` are i.i.d. copies of `g` under `μ`. The strong law (`strong_law_ae_real`) gives almost
sure convergence when `g` is `μ`-integrable. For square-integrable `g` the average has mean
`∫ g dμ` and variance `Var[g; μ] / n` (`IndepFun.variance_sum`), and Chebyshev's inequality
(`meas_ge_le_variance_div_sq`) gives the stated bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204430.main := by
  intro d y S hS g hg μ P avg
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun i x => g (x i)
  have hXm : ∀ i, Measurable (X i) := fun i => hg.comp (measurable_pi_apply i)
  have hmap : ∀ i, P.map (fun x : ℕ → EuclideanSpace ℝ (Fin d) => x i) = μ := fun i =>
    Measure.infinitePi_map_eval _ i
  have hid : ∀ i, IdentDistrib (X i) g P μ := fun i =>
    ⟨(hXm i).aemeasurable, hg.aemeasurable, by
      show P.map (g ∘ fun x : ℕ → EuclideanSpace ℝ (Fin d) => x i) = μ.map g
      rw [← Measure.map_map hg (measurable_pi_apply i), hmap]⟩
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => (hid i).trans (hid 0).symm
  have hcoord : iIndepFun (fun i (x : ℕ → EuclideanSpace ℝ (Fin d)) => x i) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (by fun_prop)]
    simp only [hmap]
    exact Measure.map_id
  have hindep : iIndepFun X P := hcoord.comp (fun _ => g) (fun _ => hg)
  have hpair : Pairwise (fun i j => X i ⟂ᵢ[P] X j) := fun i j hij => hindep.indepFun hij
  constructor
  · intro hgi
    have hint : Integrable (X 0) P := (hid 0).integrable_iff.mpr hgi
    have h := ProbabilityTheory.strong_law_ae_real X hint hpair hident
    rw [(hid 0).integral_eq] at h
    exact h
  · intro hL2 n hn ε hε
    have hL : ∀ i, MemLp (X i) 2 P := fun i => (hid i).memLp_iff.mpr hL2
    have hEX : ∀ i, ∫ x, X i x ∂P = ∫ z, g z ∂μ := fun i => (hid i).integral_eq
    have hVX : ∀ i, variance (X i) P = variance g μ := fun i => (hid i).variance_eq
    have hfun : avg n = fun x => (∑ i ∈ Finset.range n, X i x) * (n : ℝ)⁻¹ := by
      funext x
      simp only [avg, X, div_eq_mul_inv]
    have hsumL : MemLp (fun x => ∑ i ∈ Finset.range n, X i x) 2 P :=
      memLp_finset_sum _ (fun i _ => hL i)
    have havgL : MemLp (avg n) 2 P := by
      rw [hfun]
      exact hsumL.mul_const _
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hmean : ∫ x, avg n x ∂P = ∫ z, g z ∂μ := by
      rw [hfun, integral_mul_const,
        integral_finset_sum _ (fun i _ => (hL i).integrable one_le_two)]
      simp only [hEX, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have hvsum : variance (fun x => ∑ i ∈ Finset.range n, X i x) P = n * variance g μ := by
      have h1 : (fun x => ∑ i ∈ Finset.range n, X i x) = ∑ i ∈ Finset.range n, X i := by
        funext x
        simp only [Finset.sum_apply]
      rw [h1, IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hpair hij)]
      simp only [hVX, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hvar : variance (avg n) P = variance g μ / n := by
      rw [hfun, variance_mul_const, hvsum]
      field_simp
    have hcheb := meas_ge_le_variance_div_sq havgL hε
    rw [hmean, hvar, div_div] at hcheb
    exact hcheb
