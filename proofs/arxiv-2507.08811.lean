import OMAStatements.S_arxiv_2507_08811
import Mathlib

open Set MeasureTheory OMA.S_arxiv_2507_08811
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_08811.main) := by
  intro h
  let μ : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac 0 + volume.restrict (Ioo 0 (1 / 2))
  have _ : IsProbabilityMeasure μ := ⟨by
    simp [μ, Real.volume_Ioo]; norm_num [ENNReal.inv_two_add_inv_two]⟩
  let est (u : ℝ) (x : Fin 1 → ℝ) : ℝ := x 0 + 1 / 4 - u
  have sc (u : ℝ) : quality μ (1 / 4) (est u) = μ (Ioo (u - 1 / 2) u) := by
    unfold quality
    have ev (θ : ℝ) : {x : Fin 1 → ℝ | |est u (fun i => x i + θ) - θ| < 1 / 4} = univ.pi fun _ => Ioo (u - 1 / 2) u := by
      ext x; simp only [mem_ofPred, est, abs_lt, mem_univ_pi, mem_Ioo, Fin.forall_fin_one]
      exact ⟨fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩⟩
    simp_rw [ev, Measure.pi_pi, Fin.prod_univ_one]; simp
  have ins (u : ℝ) (h0 : 0 < u) (h1 : u < 1 / 2) : μ (Ioo (u - 1 / 2) u) = ENNReal.ofReal (1 / 2 + u) := by
    dsimp only [μ]
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_Ioo.2 ⟨by linarith, h0⟩),
      Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioo, Real.volume_Ioo,
      sup_eq_right.2 (by linarith), inf_eq_left.2 h1.le, sub_zero, ENNReal.ofReal_add (by norm_num) h0.le]; simp
  obtain ⟨e, _, he, hbest⟩ := h μ 1 one_pos (1 / 4) (by norm_num)
  let u := 1 / 4 - e 0
  have heq : e = est u := funext fun x => by
    have hx := he 0 (x 0)
    rw [show (fun i : Fin 1 => (0 : Fin 1 → ℝ) i + x 0) = x from funext fun i => by fin_cases i; simp] at hx
    dsimp [est, u]; linarith
  obtain ⟨v, hv⟩ : ∃ v, μ (Ioo (u - 1 / 2) u) < μ (Ioo (v - 1 / 2) v) := by
    by_cases hu : 0 < u ∧ u < 1 / 2
    · refine ⟨(u + 1 / 2) / 2, ?_⟩
      rw [ins _ hu.1 hu.2, ins _ (by linarith) (by linarith)]
      exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩
    · refine ⟨1 / 4, ?_⟩
      rw [ins (1 / 4) (by norm_num) (by norm_num)]
      dsimp only [μ]
      rw [Measure.add_apply, Measure.smul_apply, (dirac_eq_zero_iff_not_mem measurableSet_Ioo).2 (fun h0 => hu ⟨h0.2, by linarith [h0.1]⟩),
        Measure.restrict_apply measurableSet_Ioo, smul_zero, zero_add]
      exact ((measure_mono inter_subset_right).trans_eq (by rw [Real.volume_Ioo])).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, by norm_num⟩)
  have hb := hbest (est v) (by dsimp [est]; fun_prop)
  rw [heq, sc, sc] at hb
  exact hv.not_ge hb
