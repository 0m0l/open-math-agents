import OMAStatements.S_mo_478801
import Mathlib

open OMA.S_mo_478801 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478801.main) := by
  intro H
  set a : ℤ →₀ ℝ := Finsupp.single 0 1 + Finsupp.single (-1) (-1) with ha
  set c : ℕ → ℤ →₀ ℝ := fun j => Finsupp.single 0 (Real.sqrt ((2:ℝ)^j)) +
    Finsupp.single (-1) (Real.sqrt ((2:ℝ)^j)) with hc
  have key := H a c ?_
  · have := congrArg (fun f : ℤ →₀ ℝ => f 0) key.1
    simp [ha] at this
  intro g
  have gc : Continuous (g : ℝ → ℝ) := g.continuous
  have gi : ∀ x y : ℝ, IntervalIntegrable (g : ℝ → ℝ) MeasureTheory.volume x y :=
    fun x y => gc.intervalIntegrable x y
  set F : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, g t with hF
  set A : ℕ → ℝ := fun n => (2:ℝ)^n * (F ((1/2:ℝ)^n) + F (-(1/2:ℝ)^n)) with hA
  have hS : ∀ n : ℕ, (a.sum fun k b => b * (∫ x in (k : ℝ)..(k : ℝ) + 1, g x)) +
        ∑ j ∈ Finset.range n, (c j).sum (fun k b => b * haar j k g) = A n := by
    intro n
    induction n with
    | zero =>
      simp only [ha, hA, hF, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_mul]
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      push_cast
      rw [intervalIntegral.integral_symm (-1) 0]
      norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      simp only [hc, hA, hF]
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      simp only [haar]
      have hs : Real.sqrt ((2:ℝ)^n) * Real.sqrt ((2:ℝ)^n) = 2^n :=
        Real.mul_self_sqrt (by positivity)
      set r : ℝ := (1/2:ℝ)^n with hr
      have hr2 : (1/2:ℝ)^(n+1) = r/2 := by rw [hr, pow_succ]; ring
      rw [hr2]
      push_cast
      have e1 := intervalIntegral.integral_add_adjacent_intervals (gi 0 (r/2)) (gi (r/2) r)
      have e2 := intervalIntegral.integral_add_adjacent_intervals (gi (-r) (-r/2)) (gi (-r/2) 0)
      have e3 := intervalIntegral.integral_add_adjacent_intervals (gi 0 (-r)) (gi (-r) (-r/2))
      have e4 := intervalIntegral.integral_add_adjacent_intervals (gi 0 (-r/2)) (gi (-r/2) 0)
      simp only [intervalIntegral.integral_same] at e4
      have q1 : (0:ℝ) * r = 0 := by ring
      have q2 : ((0:ℝ) + 1/2) * r = r/2 := by ring
      have q3 : ((0:ℝ) + 1) * r = r := by ring
      have q4 : (-1:ℝ) * r = -r := by ring
      have q5 : ((-1:ℝ) + 1/2) * r = -r/2 := by ring
      have q6 : ((-1:ℝ) + 1) * r = 0 := by ring
      rw [q1, q2, q3, q4, q5, q6]
      rw [pow_succ]
      have : -(r/2) = -r/2 := by ring
      rw [this]
      have hs2 : Real.sqrt ((2:ℝ)^n) ^ 2 = 2^n := Real.sq_sqrt (by positivity)
      linear_combination (2:ℝ)^n * (-e1 + e3 - e4) + ((∫ x in (0:ℝ)..r / 2, g x) - (∫ x in r / 2..r, g x) + (∫ x in -r..-r / 2, g x) - (∫ x in -r / 2..0, g x)) * hs2
  simp only [hS]
  have hd : HasDerivAt F (g 0) 0 := (gc.integral_hasStrictDerivAt 0 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  have hF0 : F 0 = 0 := by simp [hF]
  have hh : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => by simp⟩
  have hh' : Tendsto (fun n : ℕ => -(1/2:ℝ)^n) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => by simp⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).neg
  have t1 := hd.comp hh
  have t2 := hd.comp hh'
  have := t1.sub t2
  rw [sub_self] at this
  refine this.congr fun n => ?_
  simp only [Function.comp, zero_add, hF0, sub_zero, smul_eq_mul, hA]
  have : ((1/2:ℝ)^n)⁻¹ = 2^n := by rw [← inv_pow]; norm_num
  rw [inv_neg, this]
  ring
