import OMAStatements.S_mo_425679
import Mathlib

open OMA.S_mo_425679 Filter Topology

theorem OMA.b0_425679 : beta (p 0, q) 0 = 1 := by
  have c0 : (1 : ℝ) / 4 < 5 / 12 := by norm_num
  have c1 : ¬ ((1 : ℝ) / 3 < 1 / 3 + 0) := by norm_num
  have c2 : ¬ ((5 : ℝ) / 12 < 1 / 4 - 0) := by norm_num
  simp only [beta, p, q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [c0, c1, c2, if_true, if_false]
  norm_num

theorem OMA.be_425679 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    beta (p ε, q) 0 = (5 / 12) / (3 / 4 + ε) := by
  have c0 : (1 : ℝ) / 4 < 5 / 12 := by norm_num
  have c1 : (1 : ℝ) / 3 < 1 / 3 + ε := by linarith
  have c2 : ¬ ((5 : ℝ) / 12 < 1 / 4 - ε) := by intro h; linarith
  simp only [beta, p, q, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [c0, c1, c2, if_true, if_false]
  congr 1
  ring

theorem OMA.mem_425679 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1 / 4) : (p ε, q) ∈ deletedTriangle := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [p] <;> linarith
    · simp only [p, Fin.sum_univ_three]; simp; ring
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [q] <;> norm_num
    · simp only [q, Fin.sum_univ_three]; simp; norm_num
  · intro h
    have := congrFun h 0
    simp [p, q] at this
    norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_425679.main := by
  intro h
  have hg : Tendsto (fun ε : ℝ => (p ε, q)) (𝓝[>] 0) (𝓝[deletedTriangle] (p 0, q)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun ε : ℝ => (p ε, q)) := by
        refine Continuous.prodMk ?_ continuous_const
        unfold p
        refine continuous_pi (fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · have : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [this] with ε hε
      exact OMA.mem_425679 ε hε.1 hε.2
  have h1 : Tendsto (fun ε : ℝ => beta (p ε, q) 0) (𝓝[>] 0) (𝓝 (beta (p 0, q) 0)) :=
    ((continuous_apply 0).tendsto _).comp (h.tendsto.comp hg)
  rw [OMA.b0_425679] at h1
  have h2 : Tendsto (fun ε : ℝ => beta (p ε, q) 0) (𝓝[>] 0) (𝓝 ((5 / 12) / (3 / 4 + 0))) := by
    have hc : Tendsto (fun ε : ℝ => (5 / 12 : ℝ) / (3 / 4 + ε)) (𝓝[>] 0) (𝓝 ((5 / 12) / (3 / 4 + 0))) := by
      have hca : ContinuousAt (fun ε : ℝ => (5 / 12 : ℝ) / (3 / 4 + ε)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    have : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with ε hε
    exact (OMA.be_425679 ε hε.1 hε.2).symm
  have := tendsto_nhds_unique h1 h2
  norm_num at this
