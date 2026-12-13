import OMAStatements.S_mo_476803
import Mathlib
open MeasureTheory OMA.S_mo_476803

theorem OMA.solution : type_of% @OMA.S_mo_476803.main := by
  intro n hn E _ _ _ hE C hC hk
  have key : 2 ^ n ≤ ⌈C⌉₊ := by
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    let μ : Measure E := Measure.addHaar
    obtain ⟨S, hS, hsub⟩ := hk 0 1 one_pos
    have hm : ∀ x : E, μ (Metric.closedBall x 1) = μ (Metric.closedBall 0 1) := by
      intro x
      rw [Measure.addHaar_closedBall μ x zero_le_one, Measure.addHaar_closedBall μ 0 zero_le_one]
    have h2 : μ (Metric.closedBall 0 (2*1)) = ENNReal.ofReal (2 ^ n) * μ (Metric.closedBall 0 1) := by
      rw [Measure.addHaar_closedBall μ 0 (by norm_num), hE]; norm_num
      rw [Measure.addHaar_closedBall μ (0:E) zero_le_one]; simp
    have hpos : 0 < μ (Metric.closedBall (0:E) 1) := Metric.measure_closedBall_pos μ 0 one_pos
    have hfin : μ (Metric.closedBall (0:E) 1) ≠ ⊤ := (measure_closedBall_lt_top).ne
    have h3 : μ (Metric.closedBall 0 (2*1)) ≤ S.card * μ (Metric.closedBall (0:E) 1) := by
      calc _ ≤ μ (⋃ s ∈ S, Metric.closedBall s 1) := measure_mono hsub
        _ ≤ ∑ s ∈ S, μ (Metric.closedBall s 1) := measure_biUnion_finset_le _ _
        _ = _ := by simp [hm]
    rw [h2] at h3
    have h4 := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 (by simpa [mul_comm] using h3)
    have h5 : ((2 ^ n : ℕ) : ENNReal) ≤ (S.card : ENNReal) := by
      convert h4 using 1
      rw [← ENNReal.ofReal_natCast]; simp
    have : 2 ^ n ≤ S.card := by exact_mod_cast h5
    omega
  intro x r hr
  classical
  refine ⟨Finset.univ.image (fun b : Fin n → Bool => fun i => if b i then x i + r else x i - r), ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    simpa using key
  · intro y hy
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨_, ⟨fun i => decide (x i ≤ y i), rfl⟩, ?_⟩
    rw [dist_pi_le_iff hr.le]
    intro i
    have hd : dist y x ≤ 2*r := by simpa using hy
    have := (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 2*r)).1 hd i
    rw [Real.dist_eq] at this ⊢
    rw [abs_le] at this ⊢
    by_cases h : x i ≤ y i <;> simp [h] <;> (try constructor) <;> linarith [this.1, this.2]
