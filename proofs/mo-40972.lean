import OMAStatements.S_mo_40972
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

namespace OMA.X40972

theorem ortho {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y Z : Ω → ℝ} (hY : StronglyMeasurable[m] Y)
    (hY2 : MemLp Y 2 μ) (hZ2 : MemLp Z 2 μ) :
    ∫ ω, Y ω * (Z ω - μ[Z|m] ω) ∂μ = 0 := by
  have hc2 : MemLp (μ[Z|m]) 2 μ := hZ2.condExp (by norm_num)
  have i1 : Integrable (Y * Z) μ := hY2.integrable_mul hZ2
  have i2 : Integrable (Y * μ[Z|m]) μ := hY2.integrable_mul hc2
  have h2 : μ[Y * Z|m] =ᵐ[μ] Y * μ[Z|m] :=
    condExp_mul_of_stronglyMeasurable_left hY i1 (hZ2.integrable (by norm_num))
  have e1 : ∫ ω, Y ω * (Z ω - μ[Z|m] ω) ∂μ = ∫ ω, (Y * Z) ω ∂μ - ∫ ω, (Y * μ[Z|m]) ω ∂μ := by
    rw [← integral_sub i1 i2]
    congr 1
    funext ω
    simp only [Pi.mul_apply]
    ring
  rw [e1, ← integral_condExp hm, integral_congr_ae h2, sub_self]

theorem diag {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ} (hX2 : MemLp X 2 μ) :
    ∫ ω, (X ω - μ[X|m] ω) * (X ω - μ[X|m] ω) ∂μ ≤ ∫ ω, X ω * X ω ∂μ := by
  have hc2 : MemLp (μ[X|m]) 2 μ := hX2.condExp (by norm_num)
  have hM2 : MemLp (X - μ[X|m]) 2 μ := hX2.sub hc2
  have h0 := ortho (mΩ := mΩ) hm (stronglyMeasurable_condExp (m := m) (μ := μ) (f := X)) hc2 hX2
  have i1 : Integrable (X * X) μ := hX2.integrable_mul hX2
  have i2 : Integrable (μ[X|m] * μ[X|m]) μ := hc2.integrable_mul hc2
  have i3 : Integrable (μ[X|m] * (X - μ[X|m])) μ := hc2.integrable_mul hM2
  have e : ∀ ω, (X ω - μ[X|m] ω) * (X ω - μ[X|m] ω) =
      (X * X) ω - (μ[X|m] * μ[X|m]) ω - 2 * (μ[X|m] * (X - μ[X|m])) ω := by
    intro ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring
  simp_rw [e]
  rw [integral_sub (f := fun ω => (X * X) ω - (μ[X|m] * μ[X|m]) ω)
    (g := fun ω => 2 * (μ[X|m] * (X - μ[X|m])) ω) (i1.sub i2) (i3.const_mul 2),
    integral_sub i1 i2, integral_const_mul]
  have h0' : ∫ ω, (μ[X|m] * (X - μ[X|m])) ω ∂μ = 0 := by
    simpa only [Pi.mul_apply, Pi.sub_apply] using h0
  have hpos : 0 ≤ ∫ ω, (μ[X|m] * μ[X|m]) ω ∂μ :=
    integral_nonneg (fun ω => by simp only [Pi.mul_apply]; exact mul_self_nonneg _)
  rw [h0']
  simp only [Pi.mul_apply] at hpos ⊢
  linarith

theorem sum_sq_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g : ℕ → MeasurableSpace Ω) (hg_mono : Monotone g)
    (hg_le : ∀ j, g j ≤ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ j < n, StronglyMeasurable[g (j + 1)] (X j)) (hX2 : ∀ j < n, MemLp (X j) 2 μ) :
    ∫ ω, (∑ j ∈ Finset.range n, (X j ω - μ[X j|g j] ω)) ^ 2 ∂μ ≤
      ∑ j ∈ Finset.range n, ∫ ω, X j ω * X j ω ∂μ := by
  set M : ℕ → Ω → ℝ := fun j => X j - μ[X j|g j] with hMdef
  have hM2 : ∀ j < n, MemLp (M j) 2 μ := fun j hj =>
    (hX2 j hj).sub ((hX2 j hj).condExp (by norm_num))
  have hMm : ∀ j < n, ∀ k, j < k → StronglyMeasurable[g k] (M j) := by
    intro j hj k hjk
    have h1 : StronglyMeasurable[g k] (X j) := (hX j hj).mono (hg_mono (by omega))
    have h2 : StronglyMeasurable[g k] (μ[X j|g j]) :=
      (stronglyMeasurable_condExp).mono (hg_mono hjk.le)
    exact h1.sub h2
  have hsq : ∀ ω, (∑ j ∈ Finset.range n, (X j ω - μ[X j|g j] ω)) ^ 2 =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, M j ω * M k ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    rfl
  simp_rw [hsq]
  have hint : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      Integrable (fun ω => M j ω * M k ω) μ := by
    intro j hj k hk
    exact (hM2 j (Finset.mem_range.1 hj)).integrable_mul (hM2 k (Finset.mem_range.1 hk))
  rw [integral_finsetSum _ (fun j hj => integrable_finsetSum _ (hint j hj))]
  apply Finset.sum_le_sum
  intro j hj
  rw [integral_finsetSum _ (hint j hj)]
  have hjn := Finset.mem_range.1 hj
  rw [Finset.sum_eq_single j]
  · exact diag (hg_le j) (hX2 j hjn)
  · intro k hk hkj
    have hkn := Finset.mem_range.1 hk
    rcases lt_or_gt_of_ne hkj with hlt | hlt
    · -- k < j
      have := ortho (hg_le j) (hMm k hkn j hlt) (hM2 k hkn) (hX2 j hjn)
      rw [← this]
      congr 1; funext ω; simp only [hMdef, Pi.sub_apply]; ring
    · -- j < k
      have := ortho (hg_le k) (hMm j hjn k hlt) (hM2 j hjn) (hX2 k hkn)
      rw [← this]
      rfl
  · intro h; exact absurd hj h

theorem small (m : Measure ℝ) [IsFiniteMeasure m] (hm : ∀ x, m {x} = 0) (T : ℝ)
    (ε : ENNReal) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : ℝ, 0 ≤ a → a ≤ T → a ≤ b → b - a < δ → m (Set.Ioc a b) < ε := by
  have hcov : Set.Icc 0 T ⊆ ⋃ (U : {U : Set ℝ // IsOpen U ∧ m U < ε}), U.1 := by
    intro x _
    obtain ⟨U, hxU, hUo, hU⟩ :=
      Set.exists_isOpen_lt_of_lt ({x} : Set ℝ) ε (by rw [hm x]; exact hε)
    exact Set.mem_iUnion.2 ⟨⟨U, hUo, hU⟩, hxU rfl⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_Icc (fun U => U.2.1) hcov
  refine ⟨δ, hδ, fun a b ha haT hab hba => ?_⟩
  obtain ⟨U, hU⟩ := h a ⟨ha, haT⟩
  calc m (Set.Ioc a b) ≤ m U.1 := by
        apply measure_mono
        intro z hz
        apply hU
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
    _ < ε := U.2.2

theorem Ioc_real (ν : Measure ℝ) [IsFiniteMeasure ν] (a b : ℝ) (hab : a ≤ b) :
    (ν (Set.Ioc a b)).toReal = (ν (Set.Iic b)).toReal - (ν (Set.Iic a)).toReal := by
  have h := measure_union (μ := ν) (Set.Iic_disjoint_Ioc (le_refl a)) (measurableSet_Ioc (a := a) (b := b))
  rw [Set.Iic_union_Ioc_eq_Iic hab] at h
  rw [h, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  ring

theorem pt_le (T : ℝ) (hT : 0 ≤ T) (n j : ℕ) :
    (j : ℝ) * T / (n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply mul_le_mul_of_nonneg_right _ hT
  exact_mod_cast Nat.le_succ j

theorem tele (ν : Measure ℝ) [IsFiniteMeasure ν] (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n,
      (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
      (ν (Set.Ioc 0 T)).toReal := by
  have e : ∀ j ∈ Finset.range n,
      (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal =
      (fun k : ℕ => (ν (Set.Iic ((k : ℝ) * T / (n : ℝ)))).toReal) (j + 1) -
      (fun k : ℕ => (ν (Set.Iic ((k : ℝ) * T / (n : ℝ)))).toReal) j := by
    intro j _
    exact Ioc_real ν _ _ (pt_le T hT n j)
  rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun k : ℕ => (ν (Set.Iic ((k : ℝ) * T / (n : ℝ)))).toReal), Ioc_real ν 0 T hT]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Nat.cast_zero, zero_mul, zero_div]
  rw [mul_div_cancel_left₀ T hn']

theorem additivity (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℝ → ℝ) (hk : Measurable k) (C : ℝ)
    (hC : ∀ s, |k s| ≤ C) (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n,
      ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), k s ∂ν =
      ∫ s in Set.Ioc 0 T, k s ∂ν := by
  have hint : Integrable k ν :=
    Integrable.of_bound hk.aestronglyMeasurable C (ae_of_all _ (fun s => by
      rw [Real.norm_eq_abs]; exact hC s))
  have h := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * T / n)
    (n := n) (μ := ν) (f := k) (fun j _ => hint.intervalIntegrable)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Nat.cast_zero, zero_mul, zero_div] at h
  rw [mul_div_cancel_left₀ T hn', intervalIntegral.integral_of_le hT] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_of_le (pt_le T hT n j)]

theorem incr_bound (ν : Measure ℝ) [IsFiniteMeasure ν] (k : ℝ → ℝ) (C : ℝ)
    (hC : ∀ s, |k s| ≤ C) (a b : ℝ) :
    |∫ s in Set.Ioc a b, k s ∂ν| ≤ C * (ν (Set.Ioc a b)).toReal := by
  have := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := Set.Ioc a b) (f := k)
    (measure_lt_top _ _) (fun s _ => by rw [Real.norm_eq_abs]; exact hC s)
  rwa [Real.norm_eq_abs, measureReal_def] at this

theorem sumsq (n : ℕ) (X m : ℕ → ℝ) (C M S : ℝ) (_hC : 0 ≤ C) (hM : 0 ≤ M)
    (hX : ∀ j < n, |X j| ≤ C * m j) (hm0 : ∀ j < n, 0 ≤ m j) (hmM : ∀ j < n, m j ≤ M)
    (hS : ∑ j ∈ Finset.range n, m j ≤ S) :
    ∑ j ∈ Finset.range n, X j ^ 2 ≤ C ^ 2 * M * S := by
  calc ∑ j ∈ Finset.range n, X j ^ 2 ≤ ∑ j ∈ Finset.range n, C ^ 2 * M * m j := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have h1 : X j ^ 2 ≤ (C * m j) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX j hj') 2
        have h2 : (C * m j) ^ 2 ≤ C ^ 2 * M * m j := by
          have := mul_le_mul_of_nonneg_left (hmM j hj') (hm0 j hj')
          have hc2 : 0 ≤ C ^ 2 := sq_nonneg C
          nlinarith [mul_le_mul_of_nonneg_left this hc2]
        linarith
    _ = C ^ 2 * M * ∑ j ∈ Finset.range n, m j := by rw [Finset.mul_sum]
    _ ≤ C ^ 2 * M * S := by
        apply mul_le_mul_of_nonneg_left hS
        positivity

/-- Integral of `k` against `ν` over the `j`-th cell of the uniform partition. -/
noncomputable def incr (ν : Measure ℝ) (k : ℝ → ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  ∫ s in Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)), k s ∂ν

/-- Mass of the `j`-th cell. -/
noncomputable def mreal (ν : Measure ℝ) (T : ℝ) (n j : ℕ) : ℝ :=
  (ν (Set.Ioc ((j : ℝ) * T / (n : ℝ)) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ)))).toReal

theorem pw (νp νn : Measure ℝ) (hpf : IsFiniteMeasure νp) (hnf : IsFiniteMeasure νn)
    (hpna : ∀ x, νp {x} = 0) (hnna : ∀ x, νn {x} = 0) (k : ℝ → ℝ) (C : ℝ)
    (hC : ∀ s, |k s| ≤ C) (T : ℝ) (hT : 0 < T) :
    (∀ n j, j < n → |incr νp k T n j - incr νn k T n j| ≤
        C * ((νp (Set.Ioc 0 T)).toReal + (νn (Set.Ioc 0 T)).toReal)) ∧
    (∀ n, ∑ j ∈ Finset.range n, (incr νp k T n j - incr νn k T n j) ^ 2 ≤
        C ^ 2 * ((νp (Set.Ioc 0 T)).toReal + (νn (Set.Ioc 0 T)).toReal) ^ 2) ∧
    Filter.Tendsto (fun n => ∑ j ∈ Finset.range n, (incr νp k T n j - incr νn k T n j) ^ 2)
      Filter.atTop (nhds 0) := by
  set TV := (νp (Set.Ioc 0 T)).toReal + (νn (Set.Ioc 0 T)).toReal with hTV
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hTV0 : 0 ≤ TV := by positivity
  set m : ℕ → ℕ → ℝ := fun n j => mreal νp T n j + mreal νn T n j with hmdef
  have hXm : ∀ n j, |incr νp k T n j - incr νn k T n j| ≤ C * m n j := by
    intro n j
    have h1 := incr_bound νp k C hC (((j : ℝ) * T / (n : ℝ))) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))
    have h2 := incr_bound νn k C hC (((j : ℝ) * T / (n : ℝ))) (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))
    calc |incr νp k T n j - incr νn k T n j| ≤ |incr νp k T n j| + |incr νn k T n j| :=
          abs_sub _ _
      _ ≤ C * m n j := by simp only [hmdef, mreal, incr] at h1 h2 ⊢; linarith
  have hm0 : ∀ n j, 0 ≤ m n j := fun n j => by
    simp only [hmdef, mreal]; positivity
  have hsum : ∀ n, ∑ j ∈ Finset.range n, m n j ≤ TV := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simpa using hTV0
    · simp only [hmdef, mreal]
      rw [Finset.sum_add_distrib, tele νp T hT.le n hn, tele νn T hT.le n hn]
  have hmTV : ∀ n j, j < n → m n j ≤ TV := by
    intro n j hj
    refine le_trans ?_ (hsum n)
    exact Finset.single_le_sum (fun i _ => hm0 n i) (Finset.mem_range.2 hj)
  refine ⟨?_, ?_, ?_⟩
  · intro n j hj
    exact (hXm n j).trans (mul_le_mul_of_nonneg_left (hmTV n j hj) hC0)
  · intro n
    have := sumsq n (fun j => incr νp k T n j - incr νn k T n j) (m n) C TV TV hC0 hTV0
      (fun j _ => hXm n j) (fun j _ => hm0 n j) (hmTV n) (hsum n)
    calc _ ≤ C ^ 2 * TV * TV := this
      _ = C ^ 2 * TV ^ 2 := by ring
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set B := C ^ 2 * TV + 1 with hBdef
    have hB : 0 < B := by positivity
    set ε' := ε / B with hε'def
    have hε' : 0 < ε' := div_pos hε hB
    have hε'B : ε' * B = ε := div_mul_cancel₀ ε hB.ne'
    have hsing : ∀ x, (νp + νn) {x} = 0 := by
      intro x; rw [Measure.add_apply, hpna, hnna, add_zero]
    obtain ⟨δ, hδ, hsmall⟩ := small (νp + νn) hsing T (ENNReal.ofReal ε')
      (ENNReal.ofReal_pos.2 hε')
    obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hTn : T / n < δ := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
      nlinarith
    have hmε : ∀ j < n, m n j ≤ ε' := by
      intro j hj
      have ha0 : 0 ≤ (j : ℝ) * T / (n : ℝ) := by positivity
      have haT : (j : ℝ) * T / (n : ℝ) ≤ T := by
        rw [div_le_iff₀ hnpos]
        have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
        nlinarith
      have hlen : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) - (j : ℝ) * T / (n : ℝ) < δ := by
        have : ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) - (j : ℝ) * T / (n : ℝ) = T / n := by
          push_cast; ring
        rw [this]; exact hTn
      have h1 := hsmall _ _ ha0 haT (pt_le T hT.le n j) hlen
      have h2 := ENNReal.toReal_lt_of_lt_ofReal h1
      rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
      simp only [hmdef, mreal]
      exact h2.le
    have := sumsq n (fun j => incr νp k T n j - incr νn k T n j) (m n) C ε' TV hC0 hε'.le
      (fun j _ => hXm n j) (fun j _ => hm0 n j) hmε (hsum n)
    have hnn : 0 ≤ ∑ j ∈ Finset.range n, (incr νp k T n j - incr νn k T n j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hlt : C ^ 2 * ε' * TV < ε := by
      have : C ^ 2 * ε' * TV = ε' * B - ε' := by rw [hBdef]; ring
      rw [this, hε'B]; linarith
    exact lt_of_le_of_lt this hlt

end OMA.X40972

theorem OMA.solution : type_of% @OMA.S_mo_40972.main := by
  intro Ω mΩ μ _ ℱ hmono hle T hT νp νn hpf hnf hpna hnna K hKm C hKb hadapt hvar
  have hpw := fun ω => OMA.X40972.pw (νp ω) (νn ω) (hpf ω) (hnf ω)
    (fun x => by have := hpna ω; exact measure_singleton x)
    (fun x => by have := hnna ω; exact measure_singleton x) (fun s => K s ω) C
    (fun s => hKb s ω) T hT
  set TV : Ω → ℝ := fun ω => (νp ω (Set.Ioc 0 T)).toReal + (νn ω (Set.Ioc 0 T)).toReal
    with hTV
  set Xf : ℕ → ℕ → Ω → ℝ := fun n j ω =>
    OMA.X40972.incr (νp ω) (fun s => K s ω) T n j - OMA.X40972.incr (νn ω) (fun s => K s ω) T n j
    with hXf
  have hbT : ∀ n j, j < n → ((j + 1 : ℕ) : ℝ) * T / (n : ℝ) ≤ T := by
    intro n j hj
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hnpos]
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    nlinarith
  have hXmeas : ∀ n j, j < n →
      Measurable[ℱ (((j + 1 : ℕ) : ℝ) * T / (n : ℝ))] (Xf n j) := by
    intro n j hj
    exact hadapt _ _ (by positivity) (OMA.X40972.pt_le T hT.le n j) (hbT n j hj)
  have hXm' : ∀ n j, j < n → Measurable (Xf n j) := fun n j hj =>
    (hXmeas n j hj).mono (hle _) le_rfl
  have hX2 : ∀ n j, j < n → MemLp (Xf n j) 2 μ := by
    intro n j hj
    have aesm := (hXm' n j hj).aestronglyMeasurable (μ := μ)
    rw [memLp_two_iff_integrable_sq aesm]
    refine (hvar.const_mul (C ^ 2)).mono' (aesm.pow 2) (ae_of_all _ fun ω => ?_)
    have h1 := (hpw ω).1 n j hj
    rw [Real.norm_eq_abs, abs_pow]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc |Xf n j ω| ^ 2 ≤ (C * TV ω) ^ 2 := h2
      _ = C ^ 2 * TV ω ^ 2 := by ring
  set F : ℕ → Ω → ℝ := fun n ω => ∑ j ∈ Finset.range n, Xf n j ω ^ 2 with hF
  have hDCT : Filter.Tendsto (fun n => ∫ ω, F n ω ∂μ) Filter.atTop (nhds 0) := by
    have Fmeas : ∀ n, AEStronglyMeasurable (F n) μ := by
      intro n
      apply Measurable.aestronglyMeasurable
      apply Finset.measurable_sum
      intro j hj
      exact (hXm' n j (Finset.mem_range.1 hj)).pow_const 2
    have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ C ^ 2 * TV ω ^ 2 := by
      intro n
      refine ae_of_all _ fun ω => ?_
      have hnn : 0 ≤ F n ω := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (hpw ω).2.1 n
    have hlim : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds 0) :=
      ae_of_all _ fun ω => (hpw ω).2.2
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => (0:ℝ))
      (fun ω => C ^ 2 * TV ω ^ 2) Fmeas (hvar.const_mul _) hbound hlim
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDCT ?_ ?_
  · exact Filter.Eventually.of_forall (fun n => integral_nonneg (fun ω => sq_nonneg _))
  · refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    set g : ℕ → MeasurableSpace Ω := fun j => ℱ ((j : ℝ) * T / (n : ℝ)) with hg
    have hg_mono : Monotone g := by
      intro a b hab
      apply hmono
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hab) hT.le
    have hb := OMA.X40972.sum_sq_bound g hg_mono (fun j => hle _) n (Xf n)
      (fun j hj => (hXmeas n j hj).stronglyMeasurable) (fun j hj => hX2 n j hj)
    have e : ∀ ω, (∫ s in Set.Ioc 0 T, K s ω ∂(νp ω)) - (∫ s in Set.Ioc 0 T, K s ω ∂(νn ω)) =
        ∑ j ∈ Finset.range n, Xf n j ω := by
      intro ω
      have := hpf ω
      have := hnf ω
      rw [Finset.sum_sub_distrib]
      rw [← OMA.X40972.additivity (νp ω) (fun s => K s ω) (hKm ω) C (fun s => hKb s ω) T hT.le n hn,
        ← OMA.X40972.additivity (νn ω) (fun s => K s ω) (hKm ω) C (fun s => hKb s ω) T hT.le n hn]
      rfl
    calc _ = ∫ ω, (∑ j ∈ Finset.range n, (Xf n j ω - μ[Xf n j|g j] ω)) ^ 2 ∂μ := by
          congr 1
          funext ω
          rw [e ω, ← Finset.sum_sub_distrib]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, ∫ ω, Xf n j ω * Xf n j ω ∂μ := hb
      _ = ∫ ω, F n ω ∂μ := by
          rw [← integral_finsetSum]
          · congr 1
            funext ω
            simp only [hF, sq]
          · intro j hj
            exact (hX2 n j (Finset.mem_range.1 hj)).integrable_mul (hX2 n j (Finset.mem_range.1 hj))
