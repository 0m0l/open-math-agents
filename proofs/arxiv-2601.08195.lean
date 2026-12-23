import OMAStatements.S_arxiv_2601_08195
import Mathlib

open Filter Topology
open OMA.S_arxiv_2601_08195

namespace OMAp

lemma hinv : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma hfirst : Tendsto firstWeight atTop (𝓝 1) := by
  have := ((hinv.pow 2).const_add 1).sqrt
  rw [show Real.sqrt (1 + (0:ℝ)^2) = 1 by simp] at this
  exact this

lemma hsecond : Tendsto secondWeight atTop (𝓝 1) := by
  have := (((hinv.pow 2).const_mul 5).const_add 1).sqrt
  rw [show Real.sqrt (1 + 5 * (0:ℝ)^2) = 1 by simp] at this
  exact this

lemma hgeo : Tendsto geometricWeight atTop (𝓝 1) := by
  have := ((hfirst.mul hsecond).rpow_const (p := (1/3:ℝ)) (Or.inl (by norm_num)))
  rw [show ((1:ℝ) * 1) ^ (1/3:ℝ) = 1 by simp] at this
  exact this

lemma hrate : Tendsto rate atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n => geometricWeight n / 2) atTop (𝓝 (1/2)) := hgeo.div_const 2
  exact h1.atTop_mul_pos (by norm_num : (0:ℝ) < 1/2) h2

lemma hexp (z : ℂ) (hz : z.re < 0) :
    Tendsto (fun n => Complex.exp (z * rate n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp]
  have : Tendsto (fun n => z.re * rate n) atTop atBot := hrate.const_mul_atTop_of_neg hz
  refine (Real.tendsto_exp_atBot.comp this).congr (fun n => ?_)
  simp

lemma hω1 : (ω - 1).re < 0 := by
  simp [ω]; norm_num
lemma hω2 : (ω ^ 2 - 1).re < 0 := by
  simp [ω, pow_two]
  have := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

lemma hN (i j : Fin 3) : Tendsto (fun n => normalizedConjugator n i j) atTop (𝓝 1) := by
  have hd : ∀ k : Fin 3, Tendsto (fun n => diagonal n k) atTop (𝓝 1) := by
    intro k
    fin_cases k
    · simp [diagonal]
    · have := hfirst.div hgeo (by norm_num)
      rw [div_one] at this
      refine this.congr (fun n => ?_)
      simp [diagonal]
    · have := (hfirst.mul hsecond).div (hgeo.pow 2) (by norm_num)
      simp only [one_mul, one_pow, div_one] at this
      refine this.congr (fun n => ?_)
      simp [diagonal]
  have hr := (hd i).div (hd j) (by norm_num)
  have hc := (Complex.continuous_ofReal.tendsto _).comp hr
  have e1 := (hexp _ hω1).mul_const (ω ^ ((3 + j.val - i.val) % 3))
  have e2 := (hexp _ hω2).mul_const (ω ^ (2 * ((3 + j.val - i.val) % 3)))
  have := hc.mul ((e1.const_add 1).add e2)
  simpa [normalizedConjugator] using this

end OMAp
open OMAp

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_08195.main) := by
  rintro ⟨c, A, hT, hA0, -, χ, h3, h1, hχ⟩
  have key : ∀ i j : Fin 3, Tendsto (fun n => c n j) atTop (𝓝 (A i j)) := by
    intro i j
    have := (hT i j).div (hN i j) (by norm_num)
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [(hN i j).eventually_ne (by norm_num : (1:ℂ) ≠ 0)] with n hn
    simp only [Pi.div_apply]
    field_simp
  have hu : ∀ i j : Fin 3, A i j = A 0 j := fun i j =>
    tendsto_nhds_unique (key i j) (key 0 j)
  apply hA0
  ext i j
  have h := hχ i j
  rw [hu (i+1) j, hu i j] at h
  have : (1 - χ) * A 0 j = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (by linear_combination -h') h1
  · rw [hu i j]; simpa using h'
