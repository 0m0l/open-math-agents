import OMAStatements.S_mo_338233

open OMA.S_mo_338233
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_338233.main := by
  classical
  intro X _ μ _
  constructor
  · intro T hT hconv f
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : 0 < ε / 3 := by linarith
    obtain ⟨δ, hδ, hmean⟩ := Metric.continuousAt_iff.mp
      ((mean μ).continuous.continuousAt (x := f)) (ε / 3) he
    obtain ⟨g, hg⟩ := (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ)
      (p := 1) (by simp)).exists_dist_lt f (lt_min he hδ)
    have hg2 : MemLp ((g : Lp ℝ 1 μ) : X → ℝ) 2 μ :=
      ((Lp.simpleFunc.toSimpleFunc g).memLp_of_isFiniteMeasure 2 μ).ae_eq
        (Lp.simpleFunc.toSimpleFunc_eq_toFun g)
    have hgf : dist (g : Lp ℝ 1 μ) f < min (ε / 3) δ := by
      rw [dist_comm]
      exact hg
    have hm := hmean (lt_of_lt_of_le hgf (min_le_right _ _))
    filter_upwards [Metric.tendsto_nhds.mp (hconv g hg2) (ε / 3) he] with n hn
    have ht : dist (T n f) (T n g) ≤ dist f (g : Lp ℝ 1 μ) := calc
      _ ≤ ‖T n‖ * dist f (g : Lp ℝ 1 μ) := (T n).dist_le_opNorm _ _
      _ ≤ 1 * dist f (g : Lp ℝ 1 μ) :=
        mul_le_mul_of_nonneg_right (hT n) dist_nonneg
      _ = _ := one_mul _
    have hd : dist f (g : Lp ℝ 1 μ) < ε / 3 :=
      lt_of_lt_of_le hg (min_le_left _ _)
    have htri := dist_triangle4 (T n f) (T n g) (mean μ g) (mean μ f)
    linarith
  · intro _ _ size hsize point
    let s : Set X := ⋃ n, Set.range (point n)
    have hc : s.Countable := Set.countable_iUnion fun n => Set.countable_range (point n)
    have hs : MeasurableSet s := hc.measurableSet
    have hz : μ s = 0 := hc.measure_zero μ
    let f : X → ℝ := s.indicator (fun _ => 1)
    have hae : f =ᵐ[μ] (0 : X → ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      simp [f, Set.indicator_of_notMem hx]
    refine ⟨f, measurable_const.indicator hs, MemLp.zero.ae_eq hae.symm, ?_, ?_⟩
    · rw [integral_congr_ae hae]
      simp
    · intro n
      have hpoint (j : Fin (size n)) : f (point n j) = 1 := by
        have hj : point n j ∈ s := Set.mem_iUnion.mpr ⟨n, Set.mem_range_self j⟩
        simp [f, Set.indicator_of_mem hj]
      simp only [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      exact div_self (by exact_mod_cast Nat.ne_of_gt (hsize n))
