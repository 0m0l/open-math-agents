import OMAStatements.S_arxiv_2203_13468
import Mathlib
-- Credit: @pankajarm

namespace OMA.X135w5F

lemma dV (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (W V : ℝ → ℝ)
    (hW : ∀ u, W u = (1 / 4) * (1 + ε) ^ 2 * (u ^ 2 - 1) ^ 2 * (ε * u ^ 2 - 1) ^ 2)
    (hV : ∀ u, V u = -deriv (deriv W) u + deriv W u ^ 2 / W u) (u : ℝ)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    u * deriv V u = (1 / 4) * (1 + ε) ^ 2 * 4 * u ^ 2 *
      (12 * ε ^ 2 * (u ^ 2) ^ 2 - 4 * (1 + ε) * ε * u ^ 2 + 2 * (1 + ε) ^ 2 - 12 * ε) := by
  set c : ℝ := (1 / 4) * (1 + ε) ^ 2 with hc
  let g : ℝ → ℝ := fun u => ε * u ^ 4 - (1 + ε) * u ^ 2 + 1
  let g1 : ℝ → ℝ := fun u => 4 * ε * u ^ 3 - 2 * (1 + ε) * u
  let g2 : ℝ → ℝ := fun u => 12 * ε * u ^ 2 - 2 * (1 + ε)
  let g3 : ℝ → ℝ := fun u => 24 * ε * u
  have hg : ∀ u, HasDerivAt g (g1 u) u := by
    intro u
    exact ((((hasDerivAt_pow 4 u).const_mul ε).sub
      ((hasDerivAt_pow 2 u).const_mul (1 + ε))).add_const 1).congr_deriv (by norm_num [g1] <;> ring)
  have hg1 : ∀ u, HasDerivAt g1 (g2 u) u := by
    intro u
    exact (((hasDerivAt_pow 3 u).const_mul (4 * ε)).sub
      ((hasDerivAt_id' u).const_mul (2 * (1 + ε)))).congr_deriv (by norm_num [g2] <;> ring)
  have hg2 : ∀ u, HasDerivAt g2 (g3 u) u := by
    intro u
    exact (((hasDerivAt_pow 2 u).const_mul (12 * ε)).sub_const (2 * (1 + ε))).congr_deriv
      (by norm_num [g3] <;> ring)
  have hWf : W = fun u => c * g u ^ 2 := by funext u; rw [hW]; simp only [g, hc]; ring
  have hWd : ∀ u, HasDerivAt W (c * (2 * g u * g1 u)) u := by
    intro u; rw [hWf]
    exact (((hg u).pow 2).const_mul c).congr_deriv (by norm_num <;> ring)
  have hdW : deriv W = fun u => c * (2 * g u * g1 u) := funext fun u => (hWd u).deriv
  have hW1d : ∀ u, HasDerivAt (fun u => c * (2 * g u * g1 u))
      (c * 2 * (g1 u ^ 2 + g u * g2 u)) u := by
    intro u
    exact ((((hg u).const_mul 2).mul (hg1 u)).const_mul c).congr_deriv (by ring)
  have hddW : deriv (deriv W) = fun u => c * 2 * (g1 u ^ 2 + g u * g2 u) := by
    rw [hdW]; exact funext fun u => (hW1d u).deriv
  let F : ℝ → ℝ := fun u => 2 * c * (g1 u ^ 2 - g u * g2 u)
  have hF : HasDerivAt F (2 * c * (2 * g1 u * g2 u - (g1 u * g2 u + g u * g3 u))) u := by
    exact ((((hg1 u).pow 2).sub ((hg u).mul (hg2 u))).const_mul (2 * c)).congr_deriv
      (by norm_num <;> ring)
  have hgpos : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, g x ≠ 0 := by
    intro x hx
    have h1 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have h2 : ε * x ^ 2 < 1 := by nlinarith [sq_nonneg x]
    have : g x = (x ^ 2 - 1) * (ε * x ^ 2 - 1) := by simp only [g]; ring
    rw [this]; exact mul_ne_zero (by linarith) (by linarith)
  have hcpos : c ≠ 0 := by rw [hc]; positivity
  have hEq : V =ᶠ[nhds u] F := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    rw [hV, hddW, hdW, hWf]
    have := hgpos x hx
    simp only [F]
    field_simp
    ring
  rw [hEq.deriv_eq, hF.deriv]
  simp only [g, g1, g2, g3]
  ring

end OMA.X135w5F

open OMA.X135w5F in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13468.main := by
  intro ε hε0 hε1 W V hW hV
  have r0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have r2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have rlt : Real.sqrt 3 < 9 / 5 := by nlinarith
  have cpos : 0 < (1 / 4) * (1 + ε) ^ 2 := by positivity
  constructor
  · intro H
    by_contra hlt
    push Not at hlt
    have h0 : 0 < ε ^ 2 - 4 * ε + 1 := by nlinarith
    set s : ℝ := 2 * (ε ^ 2 - 4 * ε + 1) / 16 with hs
    have s0 : 0 < s := by positivity
    have s1 : s < 1 := by rw [hs]; nlinarith
    have hu : Real.sqrt s ∈ Set.Ioo (-1 : ℝ) 1 := by
      constructor
      · linarith [Real.sqrt_nonneg s]
      · rw [Real.sqrt_lt' one_pos]; linarith
    have := H _ hu
    rw [dV ε hε0 hε1 W V hW hV _ hu, Real.sq_sqrt s0.le] at this
    have hh : 0 < 12 * ε ^ 2 * s ^ 2 - 4 * (1 + ε) * ε * s + 2 * (1 + ε) ^ 2 - 12 * ε := by
      nlinarith [sq_nonneg (ε * s), mul_nonneg hε0 s0.le]
    have : 0 < (1 / 4) * (1 + ε) ^ 2 * 4 * s *
        (12 * ε ^ 2 * s ^ 2 - 4 * (1 + ε) * ε * s + 2 * (1 + ε) ^ 2 - 12 * ε) := by positivity
    linarith
  · intro hge u hu
    rw [dV ε hε0 hε1 W V hW hV _ hu]
    have h0 : ε ^ 2 - 4 * ε + 1 ≤ 0 := by nlinarith
    have e5 : 1 / 5 ≤ ε := by linarith
    have s0 : 0 ≤ u ^ 2 := sq_nonneg u
    have s1 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hh : 12 * ε ^ 2 * (u ^ 2) ^ 2 - 4 * (1 + ε) * ε * u ^ 2 + 2 * (1 + ε) ^ 2 - 12 * ε ≤ 0 := by
      nlinarith [mul_nonneg s0 (sub_nonneg.mpr s1), mul_nonneg (mul_nonneg s0 (sub_nonneg.mpr s1)) (sq_nonneg ε),
        mul_nonneg (sub_nonneg.mpr s1) (neg_nonneg.mpr h0),
        mul_nonneg s0 (mul_nonneg (sub_nonneg.mpr e5) (sub_nonneg.mpr hε1.le))]
    have : 0 ≤ (1 / 4) * (1 + ε) ^ 2 * 4 * u ^ 2 := by positivity
    nlinarith
