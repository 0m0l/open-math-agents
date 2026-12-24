import OMAStatements.S_mo_335530
import Mathlib


open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.W3032
open OMA.S_mo_335530

-- Part A: paths

noncomputable def stepPath (N : ℕ) (h : Time → ℝ) (g : ℕ → ℝ) : Path :=
  fun t => h t * g ⌊(N : ℝ) * (t : ℝ)⌋₊

lemma floor_le_N (N : ℕ) (t : Time) : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ N := by
  apply Nat.floor_le_of_le
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

lemma isCadlag_of_continuous {x : Path} (hx : Continuous x) : IsCadlag x := by
  refine ⟨?_, fun t => (hx.tendsto t).mono_left nhdsWithin_le_nhds,
    fun t => ⟨x t, (hx.tendsto t).mono_left nhdsWithin_le_nhds⟩⟩
  obtain ⟨M, hM⟩ := (isCompact_range hx).isBounded.exists_norm_le
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  have := hM _ ⟨t, rfl⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma isCadlag_mul {x y : Path} (hx : IsCadlag x) (hy : IsCadlag y) :
    IsCadlag (fun t => x t * y t) := by
  obtain ⟨⟨M, hM0, hM⟩, hxr, hxl⟩ := hx
  obtain ⟨⟨K, hK0, hK⟩, hyr, hyl⟩ := hy
  refine ⟨⟨M * K, mul_nonneg hM0 hK0, fun t => ?_⟩, fun t => (hxr t).mul (hyr t), fun t => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (hM t) (hK t) (abs_nonneg _) hM0
  · obtain ⟨a, ha⟩ := hxl t
    obtain ⟨b, hb⟩ := hyl t
    exact ⟨a * b, ha.mul hb⟩

lemma isCadlag_floor (N : ℕ) (g : ℕ → ℝ) : IsCadlag (fun t : Time => g ⌊(N:ℝ) * (t:ℝ)⌋₊) := by
  refine ⟨⟨∑ k ∈ Finset.range (N+1), |g k|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),
    fun t => ?_⟩, fun t => ?_, fun t => ?_⟩
  · exact Finset.single_le_sum (f := fun k => |g k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (floor_le_N N t)))
  · apply tendsto_const_nhds.congr'
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact Eventually.of_forall fun s _ => by simp
    have hNr : (0:ℝ) < N := Nat.cast_pos.2 hN
    have hlt : (N:ℝ) * t < ⌊(N:ℝ) * (t:ℝ)⌋₊ + 1 := Nat.lt_floor_add_one _
    have hδ : 0 < ((⌊(N:ℝ) * (t:ℝ)⌋₊ : ℝ) + 1 - N * t) / N := div_pos (by linarith) hNr
    rw [Metric.eventually_nhds_iff]
    refine ⟨_, hδ, fun s hs hst => ?_⟩
    have hs' : (s:ℝ) - t < ((⌊(N:ℝ) * (t:ℝ)⌋₊ : ℝ) + 1 - N * t) / N := by
      rw [Subtype.dist_eq, Real.dist_eq] at hs; exact lt_of_abs_lt hs
    have hts : (t:ℝ) < s := hst
    show g ⌊(N:ℝ) * (t:ℝ)⌋₊ = g ⌊(N:ℝ) * (s:ℝ)⌋₊
    congr 1
    symm
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) s.2.1)]
    have h1 := (lt_div_iff₀ hNr).1 hs'
    have h2 : (⌊(N:ℝ) * (t:ℝ)⌋₊ : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
    constructor <;> nlinarith
  · refine ⟨g (⌈(N:ℝ) * (t:ℝ)⌉₊ - 1), tendsto_const_nhds.congr' ?_⟩
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    by_cases hpos : (N:ℝ) * t ≤ 0
    · refine Eventually.of_forall fun s hst => ?_
      have hts : (s:ℝ) < t := hst
      have h0 : (N:ℝ) * t = 0 := le_antisymm hpos (mul_nonneg (Nat.cast_nonneg _) t.2.1)
      have h1 : (N:ℝ) * s = 0 := le_antisymm (by nlinarith [s.2.1, (Nat.cast_nonneg N : (0:ℝ) ≤ N)])
        (mul_nonneg (Nat.cast_nonneg _) s.2.1)
      show g (⌈(N:ℝ) * (t:ℝ)⌉₊ - 1) = g ⌊(N:ℝ) * (s:ℝ)⌋₊
      rw [h0, h1]; simp
    · push Not at hpos
      have hN : (0:ℝ) < N := by
        by_contra hc; push Not at hc; nlinarith [t.2.1]
      have hk1 : 1 ≤ ⌈(N:ℝ) * (t:ℝ)⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hpos).ne'
      have hkc : ((⌈(N:ℝ) * (t:ℝ)⌉₊ - 1 : ℕ) : ℝ) = (⌈(N:ℝ) * (t:ℝ)⌉₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; simp
      have hlt : (⌈(N:ℝ) * (t:ℝ)⌉₊ : ℝ) < N * t + 1 := Nat.ceil_lt_add_one hpos.le
      have hle : (N:ℝ) * t ≤ ⌈(N:ℝ) * (t:ℝ)⌉₊ := Nat.le_ceil _
      have hδ : 0 < ((N:ℝ) * t - ((⌈(N:ℝ) * (t:ℝ)⌉₊ : ℝ) - 1)) / N := div_pos (by linarith) hN
      rw [Metric.eventually_nhds_iff]
      refine ⟨_, hδ, fun s hs hst => ?_⟩
      have hts : (s:ℝ) < t := hst
      have hs' : (t:ℝ) - s < ((N:ℝ) * t - ((⌈(N:ℝ) * (t:ℝ)⌉₊ : ℝ) - 1)) / N := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hs; exact lt_of_abs_lt hs
      show g (⌈(N:ℝ) * (t:ℝ)⌉₊ - 1) = g ⌊(N:ℝ) * (s:ℝ)⌋₊
      congr 1; symm
      rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) s.2.1), hkc]
      have h1 := (lt_div_iff₀ hN).1 hs'
      constructor <;> nlinarith

lemma isCadlag_stepPath (N : ℕ) {h : Time → ℝ} (hh : Continuous h) (g : ℕ → ℝ) :
    IsCadlag (stepPath N h g) :=
  isCadlag_mul (isCadlag_of_continuous hh) (isCadlag_floor N g)

lemma test_lip {F : Path → ℝ} (hF : IsPathTest F) {x y : Path} (hx : IsCadlag x) (hy : IsCadlag y)
    {δ : ℝ} (hδ : ∀ t, |x t - y t| ≤ δ) : |F x - F y| ≤ δ := by
  have h0 : 0 ≤ δ := (abs_nonneg _).trans (hδ ⟨0, by norm_num, by norm_num⟩)
  have h1 : j1Distance x y ≤ ENNReal.ofReal δ := by
    refine (iInf_le _ (OrderIso.refl Time)).trans (max_le ?_ ?_)
    · refine iSup_le fun t => ?_
      simp
    · refine iSup_le fun t => ?_
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hδ t)
  exact (ENNReal.ofReal_le_ofReal_iff h0).1 ((hF.2 x y hx hy).trans h1)

noncomputable def extF (N : ℕ) (v : Fin (N+1) → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < N + 1 then v ⟨k, hk⟩ else 0

lemma continuous_test_step {F : Path → ℝ} (hF : IsPathTest F) (N : ℕ) {h : Time → ℝ}
    (hh : Continuous h) {Mh : ℝ} (hMh : ∀ t, |h t| ≤ Mh) :
    Continuous (fun v : Fin (N+1) → ℝ => F (stepPath N h (extF N v))) := by
  have hM0 : 0 ≤ Mh := (abs_nonneg _).trans (hMh ⟨0, by norm_num, by norm_num⟩)
  refine (LipschitzWith.of_dist_le_mul (K := ⟨Mh, hM0⟩) fun v w => ?_).continuous
  rw [Real.dist_eq]
  apply test_lip hF (isCadlag_stepPath N hh _) (isCadlag_stepPath N hh _)
  intro t
  have hk := Nat.lt_succ_of_le (floor_le_N N t)
  simp only [stepPath, extF, dif_pos hk]
  rw [← mul_sub, abs_mul]
  refine mul_le_mul (hMh t) ?_ (abs_nonneg _) hM0
  rw [← Real.dist_eq]
  exact dist_le_pi_dist v w _

lemma stepPath_extF (N : ℕ) (h : Time → ℝ) (g : ℕ → ℝ) :
    stepPath N h (extF N (fun k : Fin (N+1) => g k)) = stepPath N h g := by
  funext t
  simp only [stepPath, extF, dif_pos (Nat.lt_succ_of_le (floor_le_N N t))]

lemma measurable_test_step {Ω : Type*} [MeasurableSpace Ω] {F : Path → ℝ} (hF : IsPathTest F)
    (N : ℕ) {h : Time → ℝ} (hh : Continuous h) {Mh : ℝ} (hMh : ∀ t, |h t| ≤ Mh)
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, Measurable (Y k)) :
    Measurable (fun ω => F (stepPath N h (fun k => Y k ω))) := by
  have := (continuous_test_step hF N hh hMh).measurable.comp
    (measurable_pi_lambda (fun ω (k : Fin (N+1)) => Y k ω) (fun k => hY k))
  convert this using 1
  funext ω
  show F (stepPath N h (fun k => Y k ω)) = F (stepPath N h (extF N (fun k : Fin (N+1) => Y k ω)))
  rw [stepPath_extF N h (fun k => Y k ω)]

lemma aemeasurable_test_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Path → ℝ}
    (hF : IsPathTest F)
    (N : ℕ) {h : Time → ℝ} (hh : Continuous h) {Mh : ℝ} (hMh : ∀ t, |h t| ≤ Mh)
    {Y : ℕ → Ω → ℝ} (hY : ∀ k, AEMeasurable (Y k) μ) :
    AEMeasurable (fun ω => F (stepPath N h (fun k => Y k ω))) μ := by
  have := (continuous_test_step hF N hh hMh).measurable.comp_aemeasurable
    (aemeasurable_pi_lambda (fun ω (k : Fin (N+1)) => Y k ω) (fun k => hY k))
  convert this using 1
  funext ω
  show F (stepPath N h (fun k => Y k ω)) = F (stepPath N h (extF N (fun k : Fin (N+1) => Y k ω)))
  rw [stepPath_extF N h (fun k => Y k ω)]

lemma brown_close (c : ℝ) (b : ℝ≥0 → ℝ) (hb : Continuous b) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : Time,
      |c * b ⟨t, t.2.1⟩ - stepPath m (fun _ => c) (fun j => b ((j:ℝ≥0) / (m:ℝ≥0))) t| ≤ ε := by
  set f : Time → ℝ := fun t => b ⟨t, t.2.1⟩ with hfdef
  have hf : Continuous f := hb.comp (by fun_prop)
  have huc := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / (|c| + 1)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨m₀, fun m hm t => ?_⟩
  have hm' : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
  have h1δ : 0 < 1 / δ := by positivity
  have hmpos : (0:ℝ) < m := by linarith
  have hj1 : (⌊(m:ℝ) * t⌋₊ : ℝ) ≤ m * t := Nat.floor_le (mul_nonneg hmpos.le t.2.1)
  have hj2 : (m:ℝ) * t < ⌊(m:ℝ) * t⌋₊ + 1 := Nat.lt_floor_add_one _
  have ht1 : (t:ℝ) ≤ 1 := t.2.2
  let s : Time := ⟨(⌊(m:ℝ) * t⌋₊ : ℝ) / m, div_nonneg (Nat.cast_nonneg _) hmpos.le,
    (div_le_one hmpos).2 (hj1.trans (by nlinarith))⟩
  have hbs : b ((⌊(m:ℝ) * t⌋₊ : ℝ≥0) / (m:ℝ≥0)) = f s := by
    simp only [hfdef, s]
    congr 1
  have hdist : dist t s < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have e1 : (t:ℝ) - (⌊(m:ℝ) * t⌋₊ : ℝ) / m < 1 / m := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hmpos]; linarith
    have e2 : 0 ≤ (t:ℝ) - (⌊(m:ℝ) * t⌋₊ : ℝ) / m := by
      rw [sub_nonneg, div_le_iff₀ hmpos]; linarith
    have e3 : 1 / (m:ℝ) < δ := by
      rw [div_lt_iff₀ hmpos]
      have := (div_lt_iff₀ hδ).1 (hm₀.trans_le hm')
      linarith
    show |(t:ℝ) - (⌊(m:ℝ) * t⌋₊ : ℝ) / m| < δ
    rw [abs_of_nonneg e2]; linarith
  have hcl := hδf hdist
  rw [Real.dist_eq] at hcl
  simp only [stepPath]
  rw [hbs, ← mul_sub, abs_mul]
  calc |c| * |f t - f s| ≤ |c| * (ε / (|c| + 1)) := by gcongr
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg c]

-- Part B: maximal inequality and moments

lemma tangent_ineq (p : ℕ) (hp : p = 2 ∨ p = 4) (a y : ℝ) :
    a ^ p + p * (a ^ (p - 1) * y) ≤ (a + y) ^ p := by
  rcases hp with rfl | rfl
  · norm_num; nlinarith [sq_nonneg y]
  · norm_num
    nlinarith [sq_nonneg y, sq_nonneg (2*a+y), mul_nonneg (sq_nonneg y) (sq_nonneg (2*a+y)),
      mul_nonneg (sq_nonneg y) (sq_nonneg a)]

lemma pow_abs_eq (p : ℕ) (hp : p = 2 ∨ p = 4) (a : ℝ) : |a| ^ p = a ^ p := by
  rcases hp with rfl | rfl
  · exact sq_abs a
  · rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

lemma even_pow_nonneg (p : ℕ) (hp : p = 2 ∨ p = 4) (a : ℝ) : 0 ≤ a ^ p := by
  rw [← pow_abs_eq p hp]; positivity

lemma meas_sum_of {Ω : Type*} [m : MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ) (s : Finset ℕ)
    (h : ∀ i ∈ s, Measurable (ξ i)) : Measurable (fun ω => ∑ i ∈ s, ξ i ω) :=
  Finset.measurable_sum s h

lemma measSet_hit {Ω : Type*} [m1 : MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ) (k : ℕ)
    (hξ : ∀ i < k, Measurable (ξ i)) (lam : ℝ) :
    MeasurableSet ({ω | lam ≤ |∑ i ∈ Finset.range k, ξ i ω| ∧
      ∀ j < k, |∑ i ∈ Finset.range j, ξ i ω| < lam} : Set Ω) := by
  have hS : ∀ j ≤ k, Measurable (fun ω => ∑ i ∈ Finset.range j, ξ i ω) := fun j hj =>
    Finset.measurable_sum _ (fun i hi => hξ i (lt_of_lt_of_le (Finset.mem_range.1 hi) hj))
  have : {ω | lam ≤ |∑ i ∈ Finset.range k, ξ i ω| ∧ ∀ j < k, |∑ i ∈ Finset.range j, ξ i ω| < lam}
      = {ω | lam ≤ |∑ i ∈ Finset.range k, ξ i ω|} ∩
        ⋂ j ∈ Finset.range k, {ω | |∑ i ∈ Finset.range j, ξ i ω| < lam} := by
    ext ω; simp
  rw [this]
  refine (measurableSet_le measurable_const (hS k le_rfl).abs).inter ?_
  exact Finset.measurableSet_biInter _ (fun j hj =>
    measurableSet_lt (hS j (Finset.mem_range.1 hj).le).abs measurable_const)

lemma meas_hit {Ω : Type*} [m1 : MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ) (k : ℕ)
    (hξ : ∀ i < k, Measurable (ξ i)) (lam : ℝ) (q : ℕ) :
    Measurable (fun ω => ({ω | lam ≤ |∑ i ∈ Finset.range k, ξ i ω| ∧
      ∀ j < k, |∑ i ∈ Finset.range j, ξ i ω| < lam} : Set Ω).indicator
        (fun ω => (∑ i ∈ Finset.range k, ξ i ω) ^ q) ω) :=
  Measurable.indicator ((Finset.measurable_sum _ (fun i hi => hξ i (Finset.mem_range.1 hi))).pow_const q)
    (measSet_hit ξ k hξ lam)

lemma indep_hit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} (ξ : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P) (k N : ℕ) (lam : ℝ) (q : ℕ) :
    IndepFun (fun ω => ({ω | lam ≤ |∑ i ∈ Finset.range k, ξ i ω| ∧
      ∀ j < k, |∑ i ∈ Finset.range j, ξ i ω| < lam} : Set Ω).indicator
        (fun ω => (∑ i ∈ Finset.range k, ξ i ω) ^ q) ω)
      (fun ω => ∑ i ∈ Finset.Ico k N, ξ i ω) P := by
  let m1 : MeasurableSpace Ω := ⨆ i ∈ {i : ℕ | i < k}, MeasurableSpace.comap (ξ i) inferInstance
  let m2 : MeasurableSpace Ω := ⨆ i ∈ {i : ℕ | k ≤ i}, MeasurableSpace.comap (ξ i) inferInstance
  have hI : Indep m1 m2 P := indep_iSup_of_disjoint (fun i => (hmeas i).comap_le) hind.iIndep
    (by rw [Set.disjoint_left]; intro i hi hi'; simp only [Set.mem_ofPred_eq] at hi hi'; omega)
  have h1 : ∀ i < k, Measurable[m1] (ξ i) := fun i hi =>
    (comap_measurable (ξ i)).mono (le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | i < k}) =>
      MeasurableSpace.comap (ξ i) inferInstance) i hi) le_rfl
  have h2 : ∀ i, k ≤ i → Measurable[m2] (ξ i) := fun i hi =>
    (comap_measurable (ξ i)).mono (le_iSup₂ (f := fun i (_ : i ∈ {i : ℕ | k ≤ i}) =>
      MeasurableSpace.comap (ξ i) inferInstance) i hi) le_rfl
  have hf := meas_hit (m1 := m1) ξ k h1 lam q
  have hg := meas_sum_of (m := m2) ξ (Finset.Ico k N) (fun i hi => h2 i (Finset.mem_Ico.1 hi).1)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hf.comap_le) hg.comap_le

theorem maxIneq {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hcent : ∀ i, ∫ ω, ξ i ω ∂P = 0) (p : ℕ) (hp : p = 2 ∨ p = 4)
    (hint : ∀ i, MemLp (ξ i) p P) (N : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    lam ^ p * P.real {ω | ∃ k ≤ N, lam ≤ |∑ i ∈ Finset.range k, ξ i ω|} ≤
      ∫ ω, (∑ i ∈ Finset.range N, ξ i ω) ^ p ∂P := by
  set S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range k, ξ i ω with hSdef
  have hSmeas : ∀ k, Measurable (S k) := fun k => Finset.measurable_sum _ (fun i _ => hmeas i)
  have hSLp : ∀ k, MemLp (S k) p P := fun k => memLp_finsetSum _ (fun i _ => hint i)
  have hp0 : p ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by rcases hp with rfl | rfl <;> norm_num
  have hSpow : ∀ k, Integrable (fun ω => S k ω ^ p) P := fun k => by
    have := (hSLp k).integrable_norm_pow hp0
    simpa only [Real.norm_eq_abs, pow_abs_eq p hp] using this
  have hSpow1 : ∀ k, Integrable (fun ω => S k ω ^ (p-1)) P := fun k => by
    have h1 : MemLp (S k) ((p - 1 : ℕ) : ℝ≥0∞) P :=
      (hSLp k).mono_exponent (by exact_mod_cast Nat.sub_le p 1)
    have := h1.integrable_norm_pow (by rcases hp with rfl | rfl <;> norm_num)
    refine (integrable_norm_iff ((hSmeas k).pow_const _).aestronglyMeasurable).1 ?_
    simpa only [Real.norm_eq_abs, abs_pow] using this
  have hξint : ∀ i, Integrable (ξ i) P := fun i => (hint i).integrable hp1
  set A : ℕ → Set Ω := fun k => {ω | lam ≤ |S k ω| ∧ ∀ j < k, |S j ω| < lam} with hAdef
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k => measSet_hit ξ k (fun i _ => hmeas i) lam
  set E : Set Ω := {ω | ∃ k ≤ N, lam ≤ |S k ω|} with hEdef
  have hEmeas : MeasurableSet E := by
    have : E = ⋃ k ∈ Finset.range (N+1), {ω | lam ≤ |S k ω|} := by
      ext ω; simp [hEdef]
    rw [this]
    exact Finset.measurableSet_biUnion _ (fun k _ => measurableSet_le measurable_const (hSmeas k).abs)
  have hP4 : ∀ (f : Ω → ℝ) ω, ∑ k ∈ Finset.range (N+1), (A k).indicator f ω = E.indicator f ω := by
    intro f ω
    by_cases h : ∃ k ≤ N, lam ≤ |S k ω|
    · have h' : ∃ k, k ≤ N ∧ lam ≤ |S k ω| := h
      classical
      have hk0 : Nat.find h' ≤ N ∧ lam ≤ |S (Nat.find h') ω| := Nat.find_spec h'
      have hmin : ∀ j < Nat.find h', |S j ω| < lam := fun j hj => by
        have := Nat.find_min h' hj
        push Not at this
        exact this (hj.le.trans hk0.1)
      have hA0 : ω ∈ A (Nat.find h') := ⟨hk0.2, hmin⟩
      rw [Set.indicator_of_mem (show ω ∈ E from h)]
      rw [Finset.sum_eq_single (Nat.find h')]
      · exact Set.indicator_of_mem hA0 f
      · intro k hk hne
        apply Set.indicator_of_notMem
        rintro ⟨hk1, hk2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hk1 (not_le.2 (hmin k hlt))
        · exact absurd hk0.2 (not_le.2 (hk2 _ hgt))
      · intro hk; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk0.1)) hk
    · rw [Set.indicator_of_notMem (show ω ∉ E from h)]
      apply Finset.sum_eq_zero
      intro k hk
      apply Set.indicator_of_notMem
      rintro ⟨hk1, _⟩
      exact h ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hk1⟩
  have hperk : ∀ k ≤ N, lam ^ p * P.real (A k) ≤
      ∫ ω, (A k).indicator (fun ω => S N ω ^ p) ω ∂P := by
    intro k hk
    set T : Ω → ℝ := fun ω => ∑ i ∈ Finset.Ico k N, ξ i ω with hT
    have hTeq : ∀ ω, S N ω = S k ω + T ω := fun ω => by
      simp only [hSdef, hT]; rw [Finset.sum_Ico_eq_sub _ hk]; ring
    have hTint : Integrable T P := integrable_finsetSum _ (fun i _ => hξint i)
    have hfint : Integrable ((A k).indicator (fun ω => S k ω ^ (p-1))) P :=
      (hSpow1 k).indicator (hAmeas k)
    have hindkT := indep_hit ξ hmeas hind k N lam (p-1)
    have crossInt : Integrable (fun ω => (A k).indicator (fun ω => S k ω ^ (p-1)) ω * T ω) P :=
      hindkT.integrable_mul hfint hTint
    have hcross : ∫ ω, (A k).indicator (fun ω => S k ω ^ (p-1)) ω * T ω ∂P = 0 := by
      rw [hindkT.integral_fun_mul_eq_mul_integral
        (meas_hit ξ k (fun i _ => hmeas i) lam (p-1)).aestronglyMeasurable
        (Finset.measurable_sum _ (fun i _ => hmeas i)).aestronglyMeasurable]
      rw [integral_finsetSum _ (fun i _ => hξint i)]
      simp [hcent]
    calc lam ^ p * P.real (A k) = ∫ ω, lam ^ p * (A k).indicator (fun _ => (1:ℝ)) ω ∂P := by
          rw [integral_const_mul, integral_indicator_const _ (hAmeas k)]; simp
      _ ≤ ∫ ω, (A k).indicator (fun ω => S k ω ^ p) ω ∂P := by
          refine integral_mono (((integrable_const (1:ℝ)).indicator (hAmeas k)).const_mul _)
            ((hSpow k).indicator (hAmeas k)) (fun ω => ?_)
          by_cases hω : ω ∈ A k
          · simp only [Set.indicator_of_mem hω, mul_one]
            exact (pow_le_pow_left₀ hlam.le hω.1 p).trans (pow_abs_eq p hp _).le
          · simp [Set.indicator_of_notMem hω]
      _ = ∫ ω, ((A k).indicator (fun ω => S k ω ^ p) ω +
            p * ((A k).indicator (fun ω => S k ω ^ (p-1)) ω * T ω)) ∂P := by
          rw [integral_add ((hSpow k).indicator (hAmeas k)) (crossInt.const_mul _),
            integral_const_mul, hcross, mul_zero, add_zero]
      _ ≤ ∫ ω, (A k).indicator (fun ω => S N ω ^ p) ω ∂P := by
          refine integral_mono (((hSpow k).indicator (hAmeas k)).add (crossInt.const_mul _))
            ((hSpow N).indicator (hAmeas k)) (fun ω => ?_)
          by_cases hω : ω ∈ A k
          · simp only [Set.indicator_of_mem hω]
            rw [hTeq ω]
            exact tangent_ineq p hp (S k ω) (T ω)
          · simp [Set.indicator_of_notMem hω]
  have hsumA : P.real E = ∑ k ∈ Finset.range (N+1), P.real (A k) := by
    have e1 : P.real E = ∫ ω, E.indicator (fun _ => (1:ℝ)) ω ∂P := by
      rw [integral_indicator_const _ hEmeas]; simp
    rw [e1]
    simp_rw [← hP4]
    rw [integral_finsetSum _ (fun k _ => (integrable_const (1:ℝ)).indicator (hAmeas k))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_indicator_const _ (hAmeas k)]; simp
  calc lam ^ p * P.real E = ∑ k ∈ Finset.range (N+1), lam ^ p * P.real (A k) := by
        rw [hsumA, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N+1), ∫ ω, (A k).indicator (fun ω => S N ω ^ p) ω ∂P :=
        Finset.sum_le_sum (fun k hk => hperk k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    _ = ∫ ω, E.indicator (fun ω => S N ω ^ p) ω ∂P := by
        rw [← integral_finsetSum _ (fun k _ => (hSpow N).indicator (hAmeas k))]
        simp_rw [hP4]
    _ ≤ ∫ ω, S N ω ^ p ∂P := by
        refine integral_mono ((hSpow N).indicator hEmeas) (hSpow N) (fun ω => ?_)
        by_cases hω : ω ∈ E
        · simp [Set.indicator_of_mem hω]
        · simp only [Set.indicator_of_notMem hω]; exact even_pow_nonneg p hp _

lemma intg_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs]; exact h ω))

theorem second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hcent : ∀ i, ∫ ω, ξ i ω ∂P = 0) (hint : ∀ i, MemLp (ξ i) 2 P) (v : ℝ)
    (hv : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂P ≤ v) (N : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range N, ξ i ω) ^ 2 ∂P ≤ N * v := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hind' : IndepFun (fun ω => ∑ i ∈ Finset.range N, ξ i ω) (ξ N) P := by
      have := hind.indepFun_finsetSum_of_notMem hmeas (s := Finset.range N) (i := N) (by simp)
      convert this using 1; funext ω; simp [Finset.sum_apply]
    have hSLp : MemLp (fun ω => ∑ i ∈ Finset.range N, ξ i ω) 2 P :=
      memLp_finsetSum _ (fun i _ => hint i)
    have e : ∀ ω, (∑ i ∈ Finset.range (N+1), ξ i ω) ^ 2 = (∑ i ∈ Finset.range N, ξ i ω) ^ 2 +
        2 * ((∑ i ∈ Finset.range N, ξ i ω) * ξ N ω) + (ξ N ω) ^ 2 := fun ω => by
      rw [Finset.sum_range_succ]; ring
    simp_rw [e]
    have i1 := hSLp.integrable_sq
    have i2 : Integrable (fun ω => (∑ i ∈ Finset.range N, ξ i ω) * ξ N ω) P :=
      hind'.integrable_mul (hSLp.integrable one_le_two) ((hint N).integrable one_le_two)
    have i3 := (hint N).integrable_sq
    have j1 : Integrable (fun ω => (∑ i ∈ Finset.range N, ξ i ω) ^ 2 +
        2 * ((∑ i ∈ Finset.range N, ξ i ω) * ξ N ω)) P := i1.add (i2.const_mul 2)
    rw [integral_add j1 i3, integral_add i1 (i2.const_mul 2),
      integral_const_mul, hind'.integral_fun_mul_eq_mul_integral
        (Finset.measurable_sum _ (fun i _ => hmeas i)).aestronglyMeasurable
        (hmeas N).aestronglyMeasurable, hcent N]
    push_cast; linarith [hv N, ih]

theorem fourth_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hcent : ∀ i, ∫ ω, ξ i ω ∂P = 0) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i ω, |ξ i ω| ≤ M) (N : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range N, ξ i ω) ^ 4 ∂P ≤ 3 * N ^ 2 * M ^ 4 := by
  have hint : ∀ i, MemLp (ξ i) 2 P := fun i => memLp_of_bounded (a := -M) (b := M)
    (ae_of_all _ (fun ω => abs_le.1 (hM i ω))) (hmeas i).aestronglyMeasurable 2
  have hsq : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂P ≤ M ^ 2 := fun i => by
    have : ∫ ω, (ξ i ω) ^ 2 ∂P ≤ ∫ ω, M ^ 2 ∂P :=
      integral_mono (hint i).integrable_sq (integrable_const _) (fun ω => by
        simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i ω) 2)
    simpa using this
  have h2 := second_moment ξ hmeas hind hcent hint (M ^ 2) hsq
  induction N with
  | zero => simp
  | succ N ih =>
    set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range N, ξ i ω with hS
    have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => hmeas i)
    have hSb : ∀ ω, |S ω| ≤ N * M := fun ω => by
      calc |S ω| ≤ ∑ i ∈ Finset.range N, |ξ i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range N, M := Finset.sum_le_sum (fun i _ => hM i ω)
        _ = N * M := by simp
    have hind' : IndepFun S (ξ N) P := by
      have := hind.indepFun_finsetSum_of_notMem hmeas (s := Finset.range N) (i := N) (by simp)
      convert this using 1; funext ω; simp [hS, Finset.sum_apply]
    have hpq : ∀ a b : ℕ, ∫ ω, S ω ^ a * ξ N ω ^ b ∂P = (∫ ω, S ω ^ a ∂P) * ∫ ω, ξ N ω ^ b ∂P :=
      fun a b => (hind'.comp (measurable_id.pow_const a) (measurable_id.pow_const b)).integral_fun_mul_eq_mul_integral
        (hSm.pow_const a).aestronglyMeasurable ((hmeas N).pow_const b).aestronglyMeasurable
    have hbI : ∀ a b : ℕ, Integrable (fun ω => S ω ^ a * ξ N ω ^ b) P := fun a b =>
      intg_of_bdd ((hSm.pow_const a).mul ((hmeas N).pow_const b)) ((N * M) ^ a * M ^ b) (fun ω => by
        rw [abs_mul, abs_pow, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hSb ω) a)
          (pow_le_pow_left₀ (abs_nonneg _) (hM N ω) b) (by positivity) (by positivity))
    have e : ∀ ω, (∑ i ∈ Finset.range (N+1), ξ i ω) ^ 4 = S ω ^ 4 * ξ N ω ^ 0 +
        4 * (S ω ^ 3 * ξ N ω ^ 1) + 6 * (S ω ^ 2 * ξ N ω ^ 2) + 4 * (S ω ^ 1 * ξ N ω ^ 3)
        + S ω ^ 0 * ξ N ω ^ 4 := fun ω => by
      rw [Finset.sum_range_succ]; simp only [hS]; ring
    simp_rw [e]
    have k1 : Integrable (fun ω => S ω ^ 4 * ξ N ω ^ 0 + 4 * (S ω ^ 3 * ξ N ω ^ 1)) P :=
      (hbI 4 0).add ((hbI 3 1).const_mul 4)
    have k2 : Integrable (fun ω => S ω ^ 4 * ξ N ω ^ 0 + 4 * (S ω ^ 3 * ξ N ω ^ 1) +
        6 * (S ω ^ 2 * ξ N ω ^ 2)) P := k1.add ((hbI 2 2).const_mul 6)
    have k3 : Integrable (fun ω => S ω ^ 4 * ξ N ω ^ 0 + 4 * (S ω ^ 3 * ξ N ω ^ 1) +
        6 * (S ω ^ 2 * ξ N ω ^ 2) + 4 * (S ω ^ 1 * ξ N ω ^ 3)) P :=
      k2.add ((hbI 1 3).const_mul 4)
    rw [integral_add k3 (hbI 0 4), integral_add k2 ((hbI 1 3).const_mul 4),
      integral_add k1 ((hbI 2 2).const_mul 6), integral_add (hbI 4 0) ((hbI 3 1).const_mul 4)]
    simp only [integral_const_mul]
    rw [hpq 3 1, hpq 2 2, hpq 1 3, hpq 0 4]
    have e1 : ∫ ω, ξ N ω ^ 1 ∂P = 0 := by simpa using hcent N
    have e2 : ∫ ω, S ω ^ 1 ∂P = 0 := by
      simp only [pow_one, hS]
      rw [integral_finsetSum _ (fun i _ => (hint i).integrable one_le_two)]
      simp [hcent]
    have e3 : ∫ ω, S ω ^ 2 ∂P ≤ N * M ^ 2 := h2 N
    have e4 : ∫ ω, ξ N ω ^ 2 ∂P ≤ M ^ 2 := hsq N
    have e5 : ∫ ω, ξ N ω ^ 4 ∂P ≤ M ^ 4 := by
      have : ∫ ω, ξ N ω ^ 4 ∂P ≤ ∫ ω, M ^ 4 ∂P :=
        integral_mono (by simpa using hbI 0 4) (integrable_const _) (fun ω => by
          simp only; rw [← pow_abs_eq 4 (Or.inr rfl)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM N ω) 4)
      simpa using this
    have f4 : ∫ ω, S ω ^ 4 * ξ N ω ^ 0 ∂P = ∫ ω, S ω ^ 4 ∂P := by simp
    have f0 : ∫ ω, S ω ^ 0 ∂P = 1 := by simp
    have e7 : 0 ≤ ∫ ω, S ω ^ 2 ∂P := integral_nonneg (fun ω => sq_nonneg _)
    have e8 : 0 ≤ ∫ ω, ξ N ω ^ 2 ∂P := integral_nonneg (fun ω => sq_nonneg _)
    rw [f4, f0, e1, e2]
    push_cast
    nlinarith [mul_le_mul e3 e4 e8 (by positivity)]

-- Part C: oscillation

noncomputable def gridIdx (n m j : ℕ) : ℕ := ⌊(n:ℝ) * ((j:ℝ) / (m:ℝ))⌋₊

lemma gridIdx_mono (n m : ℕ) {j j' : ℕ} (h : j ≤ j') : gridIdx n m j ≤ gridIdx n m j' := by
  unfold gridIdx
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg m)

lemma gridIdx_zero (n m : ℕ) : gridIdx n m 0 = 0 := by simp [gridIdx]

lemma gridIdx_m (n m : ℕ) (hm : 0 < m) : gridIdx n m m = n := by
  unfold gridIdx
  rw [div_self (by positivity), mul_one, Nat.floor_natCast]

lemma gridIdx_le (n m : ℕ) (hm : 0 < m) {j : ℕ} (hj : j ≤ m) : gridIdx n m j ≤ n :=
  (gridIdx_mono n m hj).trans (gridIdx_m n m hm).le

lemma gridIdx_gap (n m : ℕ) (hm : 0 < m) (hnm : m ≤ n) (j : ℕ) :
    ((gridIdx n m (j+1) - gridIdx n m j : ℕ) : ℝ) ≤ 2 * n / m := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  rw [Nat.cast_sub (gridIdx_mono n m (Nat.le_succ j))]
  have h1 : (gridIdx n m (j+1) : ℝ) ≤ n * (((j+1 : ℕ) : ℝ) / m) := Nat.floor_le (by positivity)
  have h2 : (n:ℝ) * ((j:ℝ) / m) < gridIdx n m j + 1 := Nat.lt_floor_add_one _
  have h3 : (1:ℝ) ≤ n / m := by
    rw [le_div_iff₀ hmr]; simp only [one_mul]; exact_mod_cast hnm
  push_cast at h1
  have e : (n:ℝ) * ((j + 1) / m) = n * (j / m) + n / m := by ring
  rw [e] at h1
  have e2 : 2 * (n:ℝ) / m = n / m + n / m := by ring
  rw [e2]
  linarith

noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min M x)

lemma clip_abs (M x : ℝ) (hM : 0 ≤ M) : |clip M x| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma continuous_clip (M : ℝ) : Continuous (clip M) := by unfold clip; fun_prop

lemma clip_eq (M x : ℝ) (h : |x| ≤ M) : clip M x = x := by
  unfold clip; rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

lemma abs_sub_clip (M x : ℝ) (hM : 0 ≤ M) : |x - clip M x| ≤ |x| := by
  unfold clip
  have a1 := le_abs_self x
  have a2 := neg_abs_le x
  by_cases h1 : x ≤ M
  · rw [min_eq_right h1]
    by_cases h2 : -M ≤ x
    · rw [max_eq_right h2]; simp
    · push Not at h2
      rw [max_eq_left h2.le, abs_le]; constructor <;> linarith
  · push Not at h1
    rw [min_eq_left h1.le, max_eq_right (by linarith), abs_le]; constructor <;> linarith

theorem maxIneq' {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hcent : ∀ i, ∫ ω, ξ i ω ∂P = 0) (p : ℕ) (hp : p = 2 ∨ p = 4)
    (hint : ∀ i, MemLp (ξ i) p P) (N : ℕ) (lam : ℝ) (hlam : 0 < lam) :
    P.real {ω | ∃ k ≤ N, lam ≤ |∑ i ∈ Finset.range k, ξ i ω|} ≤
      (∫ ω, (∑ i ∈ Finset.range N, ξ i ω) ^ p ∂P) / lam ^ p := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact maxIneq ξ hmeas hind hcent p hp hint N lam hlam

theorem osc_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hcent : ∫ ω, ξ 0 ω ∂P = 0)
    (hL2 : MemLp (ξ 0) 2 P) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, ∀ n ≥ m,
      P.real {ω | ∃ j < m, ∃ k, gridIdx n m j ≤ k ∧ k ≤ gridIdx n m (j+1) ∧
        ε * Real.sqrt n ≤ |∑ i ∈ Finset.range k, ξ i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), ξ i ω|} ≤ δ := by
  have hL2i : ∀ i, MemLp (ξ i) 2 P := fun i => (hid i).memLp_iff.2 hL2
  -- truncation level
  have hw : Tendsto (fun M : ℕ => ∫ ω, (ξ 0 ω - clip M (ξ 0 ω)) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : (∫ ω, (0:ℝ) ∂P) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun ω => (ξ 0 ω) ^ 2) (fun M => ?_)
      hL2.integrable_sq (fun M => ae_of_all _ (fun ω => ?_)) (ae_of_all _ (fun ω => ?_))
    · exact (((hmeas 0).sub ((continuous_clip _).measurable.comp (hmeas 0))).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow, ← sq_abs (ξ 0 ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clip _ _ (Nat.cast_nonneg M)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈|ξ 0 ω|⌉₊] with M hM
      rw [clip_eq _ _ ((Nat.le_ceil _).trans (by exact_mod_cast hM))]; simp
  have hδε : 0 < δ / 2 * ε ^ 2 / 16 := by positivity
  obtain ⟨M, hM⟩ := (hw.eventually (ge_mem_nhds hδε)).exists
  have hMr : (0:ℝ) ≤ M := Nat.cast_nonneg M
  set w := ∫ ω, (ξ 0 ω - clip M (ξ 0 ω)) ^ 2 ∂P with hwdef
  set cM := ∫ ω, clip M (ξ 0 ω) ∂P with hcMdef
  have hcM : |cM| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => clip M (ξ 0 ω)) (C := M)
      (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact clip_abs _ _ hMr))
    simpa using this
  have hclipi : ∀ i, ∫ ω, clip M (ξ i ω) ∂P = cM := fun i =>
    ((hid i).comp (continuous_clip (M:ℝ)).measurable).integral_eq
  set ξ' : ℕ → Ω → ℝ := fun i ω => clip M (ξ i ω) - cM with hξ'
  set ξ'' : ℕ → Ω → ℝ := fun i ω => ξ i ω - clip M (ξ i ω) + cM with hξ''
  have hm' : ∀ i, Measurable (ξ' i) := fun i =>
    ((continuous_clip _).measurable.comp (hmeas i)).sub_const _
  have hm'' : ∀ i, Measurable (ξ'' i) := fun i =>
    ((hmeas i).sub ((continuous_clip _).measurable.comp (hmeas i))).add_const _
  have hind' : iIndepFun ξ' P :=
    hind.comp (fun _ x => clip M x - cM) (fun _ => ((continuous_clip _).measurable).sub_const _)
  have hind'' : iIndepFun ξ'' P :=
    hind.comp (fun _ x => x - clip M x + cM)
      (fun _ => (measurable_id.sub (continuous_clip _).measurable).add_const _)
  have hbd' : ∀ i ω, |ξ' i ω| ≤ 2 * M := fun i ω => by
    simp only [hξ']
    calc |clip M (ξ i ω) - cM| ≤ |clip M (ξ i ω)| + |cM| := abs_sub _ _
      _ ≤ M + M := add_le_add (clip_abs _ _ hMr) hcM
      _ = 2 * M := by ring
  have hξint : ∀ i, Integrable (ξ i) P := fun i => (hL2i i).integrable one_le_two
  have hclipint : ∀ i, Integrable (fun ω => clip M (ξ i ω)) P := fun i =>
    intg_of_bdd ((continuous_clip _).measurable.comp (hmeas i)) M (fun ω => clip_abs _ _ hMr)
  have hcent' : ∀ i, ∫ ω, ξ' i ω ∂P = 0 := fun i => by
    simp only [hξ']; rw [integral_sub (hclipint i) (integrable_const _), hclipi i]; simp
  have hcent0 : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i => by rw [(hid i).integral_eq]; exact hcent
  have hcent'' : ∀ i, ∫ ω, ξ'' i ω ∂P = 0 := fun i => by
    simp only [hξ'']
    have j : Integrable (fun ω => ξ i ω - clip M (ξ i ω)) P := (hξint i).sub (hclipint i)
    rw [integral_add j (integrable_const _),
      integral_sub (hξint i) (hclipint i), hclipi i, hcent0 i]; simp
  have hL2'' : ∀ i, MemLp (ξ'' i) 2 P := fun i =>
    ((hL2i i).sub (memLp_of_bounded (a := -(M:ℝ)) (b := M)
      (ae_of_all _ (fun ω => abs_le.1 (clip_abs _ _ hMr)))
      ((continuous_clip _).measurable.comp (hmeas i)).aestronglyMeasurable 2)).add (memLp_const _)
  have hv'' : ∀ i, ∫ ω, (ξ'' i ω) ^ 2 ∂P ≤ w := fun i => by
    have e1 : ∫ ω, (ξ'' i ω) ^ 2 ∂P = ∫ ω, (ξ'' 0 ω) ^ 2 ∂P :=
      ((hid i).comp (u := fun x => (x - clip M x + cM) ^ 2)
        ((measurable_id.sub (continuous_clip _).measurable).add_const _ |>.pow_const 2)).integral_eq
    rw [e1]
    have iY : Integrable (fun ω => ξ 0 ω - clip M (ξ 0 ω)) P := (hξint 0).sub (hclipint 0)
    have iY2 : Integrable (fun ω => (ξ 0 ω - clip M (ξ 0 ω)) ^ 2) P := by
      have := ((hL2i 0).sub (memLp_of_bounded (a := -(M:ℝ)) (b := M)
        (ae_of_all _ (fun ω => abs_le.1 (clip_abs _ _ hMr)))
        ((continuous_clip _).measurable.comp (hmeas 0)).aestronglyMeasurable 2)).integrable_sq
      exact this
    have eY : ∫ ω, (ξ 0 ω - clip M (ξ 0 ω)) ∂P = -cM := by
      rw [integral_sub (hξint 0) (hclipint 0), hcent]; simp [hcMdef]
    have ex : ∀ ω, (ξ'' 0 ω) ^ 2 = (ξ 0 ω - clip M (ξ 0 ω)) ^ 2 +
        2 * cM * (ξ 0 ω - clip M (ξ 0 ω)) + cM ^ 2 := fun ω => by simp only [hξ'']; ring
    simp_rw [ex]
    have j1 : Integrable (fun ω => (ξ 0 ω - clip M (ξ 0 ω)) ^ 2 +
        2 * cM * (ξ 0 ω - clip M (ξ 0 ω))) P := iY2.add (iY.const_mul _)
    rw [integral_add j1 (integrable_const _), integral_add iY2 (iY.const_mul _), integral_const_mul,
      eY]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg cM]
  -- choose m₀
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * 3072 * (M:ℝ) ^ 4 / (ε ^ 4 * δ))
  refine ⟨m₀ + 1, Nat.succ_pos _, fun m hm n hn => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hmpos
  have hnr : (0:ℝ) < n := Nat.cast_pos.2 (by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hsn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnr.le
  -- events
  set lam1 := ε * Real.sqrt n / 2 with hlam1
  set lam2 := ε * Real.sqrt n / 4 with hlam2
  have hl1 : 0 < lam1 := by positivity
  have hl2 : 0 < lam2 := by positivity
  set Bb : ℕ → Set Ω := fun j => {ω | ∃ i ≤ gridIdx n m (j+1) - gridIdx n m j,
      lam1 ≤ |∑ l ∈ Finset.range i, ξ' (gridIdx n m j + l) ω|} with hBb
  set B2 : Set Ω := {ω | ∃ k ≤ n, lam2 ≤ |∑ i ∈ Finset.range k, ξ'' i ω|} with hB2
  have hsub : {ω | ∃ j < m, ∃ k, gridIdx n m j ≤ k ∧ k ≤ gridIdx n m (j+1) ∧
        ε * Real.sqrt n ≤ |∑ i ∈ Finset.range k, ξ i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), ξ i ω|} ⊆ (⋃ j ∈ Finset.range m, Bb j) ∪ B2 := by
    rintro ω ⟨j, hj, k, hk1, hk2, hk3⟩
    have hsplit : ∀ q, ∑ i ∈ Finset.range q, ξ i ω =
        ∑ i ∈ Finset.range q, ξ' i ω + ∑ i ∈ Finset.range q, ξ'' i ω := fun q => by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hξ', hξ'']; ring
    have hkn : k ≤ n := hk2.trans (gridIdx_le n m hmpos (by omega))
    have hajn : gridIdx n m j ≤ n := hk1.trans hkn
    rw [hsplit, hsplit] at hk3
    by_cases hA : lam1 ≤ |∑ i ∈ Finset.range k, ξ' i ω - ∑ i ∈ Finset.range (gridIdx n m j), ξ' i ω|
    · left
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨j, hj, k - gridIdx n m j, by omega, ?_⟩
      have : ∑ i ∈ Finset.range k, ξ' i ω = ∑ i ∈ Finset.range (gridIdx n m j), ξ' i ω +
          ∑ l ∈ Finset.range (k - gridIdx n m j), ξ' (gridIdx n m j + l) ω := by
        rw [← Finset.sum_range_add]; congr 1; congr 1; omega
      rw [this] at hA; simpa using hA
    · right
      push Not at hA
      have hB : lam1 ≤ |∑ i ∈ Finset.range k, ξ'' i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), ξ'' i ω| := by
        have e : ε * Real.sqrt n = 2 * lam1 := by rw [hlam1]; ring
        have t1 := abs_add_le (∑ i ∈ Finset.range k, ξ' i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), ξ' i ω) (∑ i ∈ Finset.range k, ξ'' i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), ξ'' i ω)
        have e2 : ∑ i ∈ Finset.range k, ξ' i ω + ∑ i ∈ Finset.range k, ξ'' i ω -
            (∑ i ∈ Finset.range (gridIdx n m j), ξ' i ω +
              ∑ i ∈ Finset.range (gridIdx n m j), ξ'' i ω) =
            (∑ i ∈ Finset.range k, ξ' i ω - ∑ i ∈ Finset.range (gridIdx n m j), ξ' i ω) +
            (∑ i ∈ Finset.range k, ξ'' i ω - ∑ i ∈ Finset.range (gridIdx n m j), ξ'' i ω) := by ring
        rw [e2, e] at hk3
        linarith
      by_contra hc
      have h1 : |∑ i ∈ Finset.range k, ξ'' i ω| < lam2 := by
        by_contra h; exact hc ⟨k, hkn, not_lt.1 h⟩
      have h2 : |∑ i ∈ Finset.range (gridIdx n m j), ξ'' i ω| < lam2 := by
        by_contra h; exact hc ⟨_, hajn, not_lt.1 h⟩
      have := abs_sub _ _ |>.trans_lt (add_lt_add h1 h2)
      have e3 : lam2 + lam2 = lam1 := by rw [hlam1, hlam2]; ring
      linarith
  -- bound B2
  have hB2 : P.real B2 ≤ δ / 2 := by
    have := maxIneq' ξ'' hm'' hind'' hcent'' 2 (Or.inl rfl) (fun i => by exact_mod_cast hL2'' i) n lam2 hl2
    refine this.trans ?_
    have h2 := second_moment ξ'' hm'' hind'' hcent'' hL2'' w hv'' n
    rw [div_le_iff₀ (by positivity)]
    have e : lam2 ^ 2 = ε ^ 2 * n / 16 := by rw [hlam2, div_pow, mul_pow, hsn2]; ring
    rw [e]
    have hwle : w ≤ δ / 2 * ε ^ 2 / 16 := hM
    calc ∫ ω, (∑ i ∈ Finset.range n, ξ'' i ω) ^ 2 ∂P ≤ n * w := h2
      _ ≤ n * (δ / 2 * ε ^ 2 / 16) := by gcongr
      _ = δ / 2 * (ε ^ 2 * n / 16) := by ring
  -- bound each block
  have hBb : ∀ j, P.real (Bb j) ≤ 3 * (2 * n / m) ^ 2 * (2 * M) ^ 4 / lam1 ^ 4 := by
    intro j
    set a := gridIdx n m j
    have hindj : iIndepFun (fun l => ξ' (a + l)) P := hind'.precomp (add_right_injective a)
    have := maxIneq' (fun l => ξ' (a + l)) (fun l => hm' _) hindj (fun l => hcent' _) 4 (Or.inr rfl)
      (fun l => memLp_of_bounded (a := -(2 * M)) (b := 2 * M)
        (ae_of_all _ (fun ω => abs_le.1 (hbd' _ ω))) (hm' _).aestronglyMeasurable _)
      (gridIdx n m (j+1) - a) lam1 hl1
    refine this.trans ?_
    gcongr
    refine (fourth_moment (fun l => ξ' (a + l)) (fun l => hm' _) hindj (fun l => hcent' _) (2 * M)
      (by positivity) (fun l ω => hbd' _ ω) _).trans ?_
    gcongr
    exact gridIdx_gap n m hmpos hn j
  calc P.real _ ≤ P.real ((⋃ j ∈ Finset.range m, Bb j) ∪ B2) := measureReal_mono hsub
    _ ≤ P.real (⋃ j ∈ Finset.range m, Bb j) + P.real B2 := measureReal_union_le _ _
    _ ≤ ∑ j ∈ Finset.range m, P.real (Bb j) + δ / 2 :=
        add_le_add (measureReal_biUnion_finset_le _ _) hB2
    _ ≤ ∑ j ∈ Finset.range m, (3 * (2 * n / m) ^ 2 * (2 * M) ^ 4 / lam1 ^ 4) + δ / 2 := by
        gcongr with j hj; exact hBb j
    _ ≤ δ / 2 + δ / 2 := by
        gcongr
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have e : lam1 ^ 4 = ε ^ 4 * n ^ 2 / 16 := by
          rw [hlam1, div_pow, mul_pow, show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, hsn2]
          ring
        rw [e]
        have hm0r : (m₀:ℝ) + 1 ≤ m := by exact_mod_cast hm
        have key : 2 * 3072 * (M:ℝ) ^ 4 / (ε ^ 4 * δ) < m := by linarith
        rw [div_lt_iff₀ (by positivity)] at key
        have e2 : (m:ℝ) * (3 * (2 * n / m) ^ 2 * (2 * M) ^ 4 / (ε ^ 4 * n ^ 2 / 16)) =
            3072 * M ^ 4 / (ε ^ 4 * m) := by
          field_simp; ring
        rw [e2, div_le_iff₀ (by positivity)]
        nlinarith
    _ = δ := by ring

-- Part D: finite-dimensional convergence

lemma norm_pow_sub_pow_le' (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (N : ℕ) :
    ‖a ^ N - b ^ N‖ ≤ N * ‖a - b‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : a ^ (N+1) - b ^ (N+1) = a * (a ^ N - b ^ N) + (a - b) * b ^ N := by ring
    rw [e]
    calc ‖a * (a ^ N - b ^ N) + (a - b) * b ^ N‖
        ≤ ‖a * (a ^ N - b ^ N)‖ + ‖(a - b) * b ^ N‖ := norm_add_le _ _
      _ ≤ 1 * (N * ‖a - b‖) + ‖a - b‖ * 1 := by
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hb
      _ = (N + 1 : ℕ) * ‖a - b‖ := by push_cast; ring

lemma char_pow_limit (φ : ℝ → ℂ) (hφ : (fun t => φ t - (1 - (t:ℂ) ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2)
    (hφ1 : ∀ t, ‖φ t‖ ≤ 1) (s : ℝ) (N : ℕ → ℕ) (κ : ℝ)
    (hN : Tendsto (fun n : ℕ => (N n : ℝ) / n) atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => φ (s / Real.sqrt n) ^ (N n)) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2))))) := by
  set e : ℕ → ℂ := fun n => Complex.exp (Complex.ofReal (-(s ^ 2 / n / 2))) with he
  have he1 : ∀ n, ‖e n‖ ≤ 1 := fun n => by
    simp only [he, Complex.norm_exp, Complex.ofReal_re]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ s ^ 2 / n / 2 := by positivity
    linarith
  -- error bound
  have herr : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, n * ‖φ (s / Real.sqrt n) - e n‖ ≤ ε := by
    intro ε hε
    set ε' := ε / (2 * (s ^ 2 + 1)) with hε'
    have hε'pos : 0 < ε' := by positivity
    have h1 := hφ.def hε'pos
    have ht : Tendsto (fun n : ℕ => s / Real.sqrt n) atTop (𝓝 0) := by
      rw [← mul_zero s]
      simp_rw [div_eq_mul_inv]
      exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (3 * s ^ 4 / (2 * ε))
    filter_upwards [ht.eventually h1, eventually_gt_atTop 0, eventually_ge_atTop n₀] with n hn hn0 hnn₀
    have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn0
    have hsq : (s / Real.sqrt n) ^ 2 = s ^ 2 / n := by
      rw [div_pow, Real.sq_sqrt hnr.le]
    rw [hsq] at hn
    simp only [Real.norm_eq_abs, abs_div] at hn
    rw [abs_of_nonneg (sq_nonneg s), abs_of_pos hnr] at hn
    have hx : ‖(-(s ^ 2 / n / 2 : ℝ) : ℂ)‖ ≤ 1 ∨ True := Or.inr trivial
    -- bound on exp
    have hexp : ‖e n - (1 - ((s / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)‖ ≤ 3 * (s ^ 2 / n / 2) ^ 2 := by
      have hq : ((s / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2 = ((s ^ 2 / n / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, hsq]; push_cast; ring
      rw [hq]; simp only [he]
      by_cases hsmall : s ^ 2 / n / 2 ≤ 1
      · have := Complex.norm_exp_sub_one_sub_id_le (x := ((-(s ^ 2 / n / 2) : ℝ) : ℂ))
          (by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
              exact hsmall)
        have e2 : Complex.exp ((-(s ^ 2 / n / 2) : ℝ) : ℂ) - 1 - ((-(s ^ 2 / n / 2) : ℝ) : ℂ) =
            Complex.exp ((-(s ^ 2 / n / 2) : ℝ) : ℂ) - (1 - ((s ^ 2 / n / 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [e2] at this
        refine this.trans ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (s ^ 2 / n / 2)]
      · push Not at hsmall
        have h1' : ‖Complex.exp ((-(s ^ 2 / n / 2) : ℝ) : ℂ) - (1 - ((s ^ 2 / n / 2 : ℝ) : ℂ))‖
            ≤ 1 + (1 + s ^ 2 / n / 2) := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
          · rw [Complex.norm_exp]; simp only [Complex.ofReal_re]
            apply Real.exp_le_one_iff.2; have : 0 ≤ s ^ 2 / n / 2 := by positivity
            linarith
          · refine (norm_sub_le _ _).trans ?_
            rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine h1'.trans ?_
        nlinarith
    have htri : ‖φ (s / Real.sqrt n) - e n‖ ≤
        ε' * (s ^ 2 / n) + 3 * (s ^ 2 / n / 2) ^ 2 := by
      have e3 : φ (s / Real.sqrt n) - e n = (φ (s / Real.sqrt n) -
          (1 - ((s / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)) - (e n - (1 - ((s / Real.sqrt n : ℝ) : ℂ) ^ 2 / 2)) := by
        ring
      rw [e3]
      exact (norm_sub_le _ _).trans (add_le_add hn hexp)
    calc (n:ℝ) * ‖φ (s / Real.sqrt n) - e n‖ ≤ n * (ε' * (s ^ 2 / n) + 3 * (s ^ 2 / n / 2) ^ 2) := by
          gcongr
      _ = ε' * s ^ 2 + 3 * s ^ 4 / (4 * n) := by field_simp; ring
      _ ≤ ε / 2 + ε / 2 := by
          refine add_le_add ?_ ?_
          · rw [hε', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [sq_nonneg s]
          · have hn' : (n₀:ℝ) ≤ n := by exact_mod_cast hnn₀
            have h2 : 3 * s ^ 4 / (2 * ε) < n := hn₀.trans_le hn'
            rw [div_lt_iff₀ (by positivity)] at h2
            rw [div_le_iff₀ (by positivity)]
            nlinarith
      _ = ε := by ring
  -- N n * error → 0
  have hNerr : Tendsto (fun n : ℕ => (N n : ℝ) * ‖φ (s / Real.sqrt n) - e n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hNb : ∀ᶠ n : ℕ in atTop, (N n : ℝ) / n ≤ |κ| + 1 :=
      hN.eventually (ge_mem_nhds (by linarith [le_abs_self κ]))
    obtain ⟨n₁, hn₁⟩ := (eventually_atTop.1 (hNb.and ((herr (ε / (|κ| + 2)) (by positivity)).and
      (eventually_gt_atTop 0))))
    refine ⟨n₁, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hn₁ n hn
    have hnr : (0:ℝ) < n := Nat.cast_pos.2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc (N n : ℝ) * ‖φ (s / Real.sqrt n) - e n‖ = ((N n : ℝ) / n) * (n * ‖φ (s / Real.sqrt n) - e n‖) := by
          field_simp
      _ ≤ (|κ| + 1) * (ε / (|κ| + 2)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg κ]
  -- e n ^ N n → limit
  have hexpN : Tendsto (fun n : ℕ => e n ^ (N n)) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2))))) := by
    have : ∀ n : ℕ, e n ^ (N n) = Complex.exp (Complex.ofReal ((N n : ℝ) * (-(s ^ 2 / n / 2)))) :=
      fun n => by
      simp only [he]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
    simp_rw [this]
    apply (Complex.continuous_exp.comp Complex.continuous_ofReal).continuousAt.tendsto.comp
    have : (fun n : ℕ => (N n : ℝ) * (-(s ^ 2 / n / 2))) = fun n : ℕ => -(s ^ 2 / 2) * ((N n : ℝ) / n) := by
      funext n; ring
    rw [this]
    have h := hN.const_mul (-(s ^ 2 / 2))
    convert h using 2; ring
  -- combine
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => (N n : ℝ) * ‖φ (s / Real.sqrt n) - e n‖ +
      ‖e n ^ N n - Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2)))‖)
    (fun n => norm_nonneg _) (fun n => ?_) (by
    simpa using hNerr.add (tendsto_iff_norm_sub_tendsto_zero.1 hexpN))
  calc ‖φ (s / Real.sqrt n) ^ N n - Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2)))‖
      ≤ ‖φ (s / Real.sqrt n) ^ N n - e n ^ N n‖ +
          ‖e n ^ N n - Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2)))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (N n : ℝ) * ‖φ (s / Real.sqrt n) - e n‖ +
          ‖e n ^ N n - Complex.exp (Complex.ofReal (-(s ^ 2 * κ / 2)))‖ := by
        gcongr
        exact norm_pow_sub_pow_le' _ _ (hφ1 _) (he1 n) _


lemma block_val (a : ℕ → ℕ) (ha : Monotone a) (m : ℕ) (v : ℕ → ℝ) {l i : ℕ} (hl : l < m)
    (hi1 : a l ≤ i) (hi2 : i < a (l+1)) :
    (∑ l' ∈ Finset.range m, if a l' ≤ i ∧ i < a (l'+1) then v l' else 0) = v l := by
  rw [Finset.sum_eq_single l]
  · rw [if_pos ⟨hi1, hi2⟩]
  · intro l' _ hne
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · have : a (l'+1) ≤ a l := ha (by omega)
      omega
    · have : a (l+1) ≤ a l' := ha (by omega)
      omega
  · intro h; exact absurd (Finset.mem_range.2 hl) h

lemma block_prod {M : Type*} [CommMonoid M] (a : ℕ → ℕ) (ha : Monotone a) (ha0 : a 0 = 0) (m : ℕ)
    (v : ℕ → ℝ) (f : ℝ → M) : ∀ j ≤ m,
    ∏ i ∈ Finset.range (a j), f (∑ l' ∈ Finset.range m, if a l' ≤ i ∧ i < a (l'+1) then v l' else 0)
      = ∏ l ∈ Finset.range j, f (v l) ^ (a (l+1) - a l) := by
  intro j
  induction j with
  | zero => intro _; simp [ha0]
  | succ j ih =>
    intro hj
    rw [← Finset.prod_range_mul_prod_Ico _ (ha (Nat.le_succ j)), ih (by omega),
      Finset.prod_range_succ]
    congr 1
    rw [Finset.prod_congr rfl (fun i hi => by
      rw [block_val a ha m v (by omega) (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2]),
      Finset.prod_const, Nat.card_Ico]

lemma block_sum (a : ℕ → ℕ) (ha : Monotone a) (ha0 : a 0 = 0) (m : ℕ) (v : ℕ → ℝ)
    (x : ℕ → ℝ) : ∀ j ≤ m,
    ∑ i ∈ Finset.range (a j),
      (∑ l' ∈ Finset.range m, if a l' ≤ i ∧ i < a (l'+1) then v l' else 0) * x i
      = ∑ l ∈ Finset.range j,
          v l * (∑ i ∈ Finset.range (a (l+1)), x i - ∑ i ∈ Finset.range (a l), x i) := by
  intro j
  induction j with
  | zero => intro _; simp [ha0]
  | succ j ih =>
    intro hj
    rw [← Finset.sum_range_add_sum_Ico _ (ha (Nat.le_succ j)), ih (by omega),
      Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [block_val a ha m v (by omega) (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2]),
      ← Finset.mul_sum, Finset.sum_Ico_eq_sub _ (ha (Nat.le_succ j))]

lemma integral_exp_indep_fin {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {m : ℕ} (X : Fin m → Ω → ℝ) (hX : ∀ l, AEMeasurable (X l) Q)
    (hind : iIndepFun X Q) (w : Fin m → ℝ) :
    ∫ ω, Complex.exp (Complex.ofReal (∑ l, w l * X l ω) * Complex.I) ∂Q =
      ∏ l, charFun (Q.map (X l)) (w l) := by
  have key := hind.integral_fun_prod_comp
    (f := fun (l : Fin m) (x : ℝ) => Complex.exp (Complex.ofReal (w l * x) * Complex.I)) hX
    (fun l => (Continuous.aestronglyMeasurable (by fun_prop)))
  calc ∫ ω, Complex.exp (Complex.ofReal (∑ l, w l * X l ω) * Complex.I) ∂Q
      = ∫ ω, ∏ l, Complex.exp (Complex.ofReal (w l * X l ω) * Complex.I) ∂Q := by
        congr 1; funext ω
        rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
    _ = ∏ l, ∫ ω, Complex.exp (Complex.ofReal (w l * X l ω) * Complex.I) ∂Q := key
    _ = ∏ l, charFun (Q.map (X l)) (w l) := by
        refine Finset.prod_congr rfl (fun l _ => ?_)
        rw [charFun_apply, integral_map (hX l) (Continuous.aestronglyMeasurable (by fun_prop))]
        congr 1

lemma gridIdx_tendsto (m j : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => (gridIdx n m j : ℝ) / n) atTop (𝓝 ((j:ℝ) / m)) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => (j:ℝ)/m - 1/n)
    (h := fun _ => (j:ℝ)/m)
  · have := (tendsto_const_nhds (x := (j:ℝ)/m)).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using this
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn
    have := Nat.lt_floor_add_one ((n:ℝ) * ((j:ℝ) / m))
    simp only [gridIdx]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hnr]
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn
    have := Nat.floor_le (show 0 ≤ (n:ℝ) * ((j:ℝ) / m) by positivity)
    simp only [gridIdx]
    rw [div_le_iff₀ hnr]
    nlinarith

noncomputable def tg (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) / (m : ℝ≥0)

noncomputable def walkVec {Ω : Type*} (η : ℕ → Ω → ℝ) (c : ℝ) (m n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun l : Fin m => c / Real.sqrt n *
    (∑ i ∈ Finset.range (gridIdx n m ((l:ℕ)+1)), η i ω - ∑ i ∈ Finset.range (gridIdx n m l), η i ω))

noncomputable def brownVec {ΩB : Type*} (B : ℝ≥0 → ΩB → ℝ) (c : ℝ) (m : ℕ) (ω : ΩB) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun l : Fin m => c * (B (tg m ((l:ℕ)+1)) ω - B (tg m l) ω))


lemma inner_toLp_eq (m : ℕ) (f : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (WithLp.toLp 2 f : EuclideanSpace ℝ (Fin m)) u = ∑ l, f l * u.ofLp l := by
  simp [PiLp.inner_apply, mul_comm]

lemma charFun_map_eq' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ}
    (W : Ω → EuclideanSpace ℝ (Fin m)) (hW : AEMeasurable W P) (u : EuclideanSpace ℝ (Fin m)) :
    charFun (P.map W) u = ∫ ω, Complex.exp (Complex.ofReal (inner ℝ (W ω) u) * Complex.I) ∂P := by
  rw [charFun_apply, integral_map hW (Continuous.aestronglyMeasurable (by fun_prop))]

lemma integral_exp_indep_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (η : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (η i))
    (hind : iIndepFun η P) (hid : ∀ i, IdentDistrib (η i) (η 0) P P) (n : ℕ) (w : ℕ → ℝ) :
    ∫ ω, Complex.exp (Complex.ofReal (∑ i ∈ Finset.range n, w i * η i ω) * Complex.I) ∂P =
      ∏ i ∈ Finset.range n, charFun (P.map (η 0)) (w i) := by
  calc ∫ ω, Complex.exp (Complex.ofReal (∑ i ∈ Finset.range n, w i * η i ω) * Complex.I) ∂P
      = ∫ ω, Complex.exp (Complex.ofReal (∑ l : Fin n, w l * η l ω) * Complex.I) ∂P := by
        congr 1; funext ω; rw [← Fin.sum_univ_eq_sum_range (fun i => w i * η i ω)]
    _ = ∏ l : Fin n, charFun (P.map (η l)) (w l) :=
        integral_exp_indep_fin (fun i : Fin n => η i) (fun i => (hmeas i).aemeasurable)
          (hind.precomp Fin.val_injective) (fun i => w i)
    _ = ∏ i ∈ Finset.range n, charFun (P.map (η 0)) (w i) := by
        rw [← Fin.prod_univ_eq_prod_range (fun i => charFun (P.map (η 0)) (w i))]
        refine Finset.prod_congr rfl (fun l _ => ?_)
        rw [(hid l).map_eq]

theorem fdd {Ω ΩB : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩB] {P : Measure Ω}
    {Q : Measure ΩB} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (η : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (η i)) (hind : iIndepFun η P)
    (hid : ∀ i, IdentDistrib (η i) (η 0) P P) (h0 : ∫ ω, η 0 ω ∂P = 0)
    (h2 : ∫ ω, (η 0 ω) ^ 2 ∂P = 1)
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B Q) (c : ℝ) (m : ℕ) (hm : 0 < m)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, H (walkVec η c m n ω) ∂P) atTop
      (𝓝 (∫ ω, H (brownVec B c m ω) ∂Q)) := by
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  have hWm : ∀ n, Measurable (walkVec η c m n) := fun n => by
    have : walkVec η c m n = (MeasurableEquiv.toLp 2 (Fin m → ℝ)) ∘ (fun ω (l : Fin m) =>
        c / Real.sqrt n * (∑ i ∈ Finset.range (gridIdx n m ((l:ℕ)+1)), η i ω -
          ∑ i ∈ Finset.range (gridIdx n m l), η i ω)) := by
      funext ω; simp [walkVec, MeasurableEquiv.coe_toLp]
    rw [this]
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (measurable_pi_lambda _ (fun l =>
      (((Finset.measurable_sum _ (fun i _ => hmeas i)).sub
        (Finset.measurable_sum _ (fun i _ => hmeas i))).const_mul _)))
  have hBm : AEMeasurable (brownVec B c m) Q := by
    have : brownVec B c m = (MeasurableEquiv.toLp 2 (Fin m → ℝ)) ∘ (fun ω (l : Fin m) =>
        c * (B (tg m ((l:ℕ)+1)) ω - B (tg m l) ω)) := by
      funext ω; simp [brownVec, MeasurableEquiv.coe_toLp]
    rw [this]
    exact (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_lambda _ (fun l =>
        (((hB.aemeasurable _).sub (hB.aemeasurable _)).const_mul _)))
  set φ : ℝ → ℂ := charFun (P.map (η 0)) with hφdef
  have hφ : (fun t => φ t - (1 - (t:ℂ) ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 :=
    taylor_charFun_two (hmeas 0).aemeasurable h0 h2
  have hφ1 : ∀ t, ‖φ t‖ ≤ 1 := fun t => by
    have : IsProbabilityMeasure (P.map (η 0)) :=
      Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
    exact norm_charFun_le_one t
  have hamono : ∀ n, Monotone (gridIdx n m) := fun n _ _ h => gridIdx_mono n m h
  -- characteristic functions
  have hchar : ∀ u : EuclideanSpace ℝ (Fin m), Tendsto (fun n => charFun (P.map (walkVec η c m n)) u)
      atTop (𝓝 (charFun (Q.map (brownVec B c m)) u)) := by
    intro u
    set uN : ℕ → ℝ := fun l => if h : l < m then u.ofLp ⟨l, h⟩ else 0 with huN
    -- walk side
    have hwalk : ∀ n : ℕ, charFun (P.map (walkVec η c m n)) u =
        ∏ l ∈ Finset.range m, φ ((c * uN l) / Real.sqrt n) ^ (gridIdx n m (l+1) - gridIdx n m l) := by
      intro n
      set v : ℕ → ℝ := fun l => (c * uN l) / Real.sqrt n with hv
      set wt : ℕ → ℝ := fun i => ∑ l' ∈ Finset.range m,
        if gridIdx n m l' ≤ i ∧ i < gridIdx n m (l'+1) then v l' else 0 with hwt
      have hinner : ∀ ω, inner ℝ (walkVec η c m n ω) u = ∑ i ∈ Finset.range n, wt i * η i ω := by
        intro ω
        have hb := block_sum (gridIdx n m) (hamono n) (gridIdx_zero n m) m v (fun i => η i ω) m le_rfl
        rw [gridIdx_m n m hm] at hb
        rw [hb, walkVec, inner_toLp_eq,
          ← Fin.sum_univ_eq_sum_range (fun l => v l * (∑ i ∈ Finset.range (gridIdx n m (l+1)), η i ω -
            ∑ i ∈ Finset.range (gridIdx n m l), η i ω))]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        have : uN l = u.ofLp l := by simp [huN, l.2]
        simp only [hv, this]
        ring
      rw [charFun_map_eq' _ (hWm n).aemeasurable u]
      simp_rw [hinner]
      rw [integral_exp_indep_range η hmeas hind hid n wt]
      have hp := block_prod (gridIdx n m) (hamono n) (gridIdx_zero n m) m v φ m le_rfl
      rw [gridIdx_m n m hm] at hp
      exact hp
    -- Brownian side
    have hinc := hB.hasIndepIncrements m (fun j => tg m j) (fun i j hij => by
      unfold tg; exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))
    have hbrown : charFun (Q.map (brownVec B c m)) u =
        ∏ l ∈ Finset.range m, Complex.exp (Complex.ofReal (-((c * uN l) ^ 2 * (1 / m) / 2))) := by
      rw [charFun_map_eq' _ hBm u]
      have hinner : ∀ ω, inner ℝ (brownVec B c m ω) u =
          ∑ l : Fin m, (c * u.ofLp l) * (B (tg m ((l:ℕ)+1)) ω - B (tg m l) ω) := by
        intro ω
        rw [brownVec, inner_toLp_eq]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      simp_rw [hinner]
      rw [integral_exp_indep_fin (fun l : Fin m => fun ω => B (tg m ((l:ℕ)+1)) ω - B (tg m l) ω)
        (fun l => (hB.aemeasurable _).sub (hB.aemeasurable _)) hinc (fun l => c * u.ofLp l)]
      rw [← Fin.prod_univ_eq_prod_range
        (fun l => Complex.exp (Complex.ofReal (-((c * uN l) ^ 2 * (1 / m) / 2))))]
      refine Finset.prod_congr rfl (fun l _ => ?_)
      have hlaw := (hB.hasLaw_sub (tg m ((l:ℕ)+1)) (tg m l)).map_eq
      have hd : dist ((tg m ((l:ℕ)+1) : ℝ≥0) : ℝ) ((tg m l : ℝ≥0) : ℝ) = 1 / m := by
        rw [Real.dist_eq]
        simp only [tg, NNReal.coe_div, NNReal.coe_natCast]
        push_cast
        rw [show ((l:ℝ) + 1) / m - l / m = 1 / m by ring, abs_of_pos (by positivity)]
      have hnn : nndist (tg m ((l:ℕ)+1)).1 (tg m l).1 = 1 / (m : ℝ≥0) := by
        apply NNReal.eq
        rw [coe_nndist]
        change dist ((tg m ((l:ℕ)+1) : ℝ≥0) : ℝ) ((tg m l : ℝ≥0) : ℝ) = _
        rw [hd]
        simp
      rw [hnn] at hlaw
      have e1 : Q.map (fun ω => B (tg m ((l:ℕ)+1)) ω - B (tg m l) ω) =
          Q.map (B (tg m ((l:ℕ)+1)) - B (tg m l)) := rfl
      rw [e1, hlaw, charFun_gaussianReal]
      have : uN l = u.ofLp l := by simp [huN, l.2]
      rw [this]
      apply congrArg Complex.exp
      push_cast
      ring
    rw [hbrown]
    simp_rw [hwalk]
    refine tendsto_finsetProd _ (fun l hl => ?_)
    have hl' : l < m := Finset.mem_range.1 hl
    have hN : Tendsto (fun n : ℕ => ((gridIdx n m (l+1) - gridIdx n m l : ℕ) : ℝ) / n) atTop
        (𝓝 (1 / m)) := by
      have := (gridIdx_tendsto m (l+1) hm).sub (gridIdx_tendsto m l hm)
      have e : ((l+1 : ℕ) : ℝ) / m - (l : ℝ) / m = 1 / m := by push_cast; ring
      rw [e] at this
      refine this.congr (fun n => ?_)
      rw [Nat.cast_sub (gridIdx_mono n m (Nat.le_succ l)), sub_div]
    exact char_pow_limit φ hφ hφ1 (c * uN l) (fun n => gridIdx n m (l+1) - gridIdx n m l) (1 / m) hN
  -- conclude
  let μn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) := fun n =>
    ⟨P.map (walkVec η c m n), Measure.isProbabilityMeasure_map (hWm n).aemeasurable⟩
  let μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
    ⟨Q.map (brownVec B c m), Measure.isProbabilityMeasure_map hBm⟩
  have hconv : Tendsto μn atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    exact hchar
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv H
  have e1 : ∀ n, ∫ x, H x ∂(μn n : Measure (EuclideanSpace ℝ (Fin m))) =
      ∫ ω, H (walkVec η c m n ω) ∂P := fun n =>
    integral_map (hWm n).aemeasurable H.continuous.aestronglyMeasurable
  have e2 : ∫ x, H x ∂(μ : Measure (EuclideanSpace ℝ (Fin m))) = ∫ ω, H (brownVec B c m ω) ∂Q :=
    integral_map hBm H.continuous.aestronglyMeasurable
  simp_rw [e1, e2] at this
  exact this

-- Part E: Donsker

lemma integral_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (E : Set Ω) (ε : ℝ) (hε : 0 ≤ ε)
    (hfg : ∀ ω ∉ E, |f ω - g ω| ≤ ε) (hb : ∀ ω, |f ω - g ω| ≤ 2) :
    |∫ ω, f ω ∂P - ∫ ω, g ω ∂P| ≤ ε + 2 * P.real E := by
  set E' := toMeasurable P E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable P E
  have hEE : P.real E' = P.real E := by
    simp only [Measure.real, E', measure_toMeasurable]
  rw [← integral_sub hf hg]
  calc |∫ ω, (f ω - g ω) ∂P| ≤ ∫ ω, |f ω - g ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ε + 2 * E'.indicator (fun _ => (1:ℝ)) ω) ∂P := by
        refine integral_mono (hf.sub hg).abs ((integrable_const _).add
          (((integrable_const (1:ℝ)).indicator hE').const_mul 2)) (fun ω => ?_)
        by_cases hω : ω ∈ E'
        · simp only [Set.indicator_of_mem hω]; linarith [hb ω]
        · simp only [Set.indicator_of_notMem hω]
          have := hfg ω (fun h => hω (subset_toMeasurable P E h)); linarith
    _ = ε + 2 * P.real E := by
        rw [integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator hE').const_mul 2),
          integral_const_mul, integral_indicator_const _ hE', hEE]
        simp

noncomputable def Hfun (F : Path → ℝ) (m : ℕ) (d : EuclideanSpace ℝ (Fin m)) : ℝ :=
  F (stepPath m (fun _ => 1) (fun j => ∑ l ∈ Finset.range j,
    if h : l < m then d.ofLp ⟨l, h⟩ else 0))

lemma Hfun_cont {F : Path → ℝ} (hF : IsPathTest F) (m : ℕ) : Continuous (Hfun F m) := by
  refine (LipschitzWith.of_dist_le_mul (K := m) fun d d' => ?_).continuous
  rw [Real.dist_eq]
  apply test_lip hF (isCadlag_stepPath _ continuous_const _) (isCadlag_stepPath _ continuous_const _)
  intro t
  simp only [stepPath, one_mul]
  rw [← Finset.sum_sub_distrib]
  have hj := floor_le_N m t
  calc |∑ l ∈ Finset.range ⌊(m:ℝ) * (t:ℝ)⌋₊, ((if h : l < m then d.ofLp ⟨l, h⟩ else 0) -
        (if h : l < m then d'.ofLp ⟨l, h⟩ else 0))|
      ≤ ∑ l ∈ Finset.range ⌊(m:ℝ) * (t:ℝ)⌋₊, |(if h : l < m then d.ofLp ⟨l, h⟩ else 0) -
        (if h : l < m then d'.ofLp ⟨l, h⟩ else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range ⌊(m:ℝ) * (t:ℝ)⌋₊, dist d d' := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        by_cases h : l < m
        · simp only [dif_pos h]
          rw [← Real.dist_eq]
          exact PiLp.dist_apply_le d d' ⟨l, h⟩
        · simp only [dif_neg h, sub_self, abs_zero]; exact dist_nonneg
    _ = ⌊(m:ℝ) * (t:ℝ)⌋₊ * dist d d' := by simp
    _ ≤ m * dist d d' := by gcongr

noncomputable def Hbcf {F : Path → ℝ} (hF : IsPathTest F) (m : ℕ) :
    BoundedContinuousFunction (EuclideanSpace ℝ (Fin m)) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Hfun F m, Hfun_cont hF m⟩ 2 (fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := hF.1 (stepPath m (fun _ => 1) (fun j => ∑ l ∈ Finset.range j,
      if h : l < m then x.ofLp ⟨l, h⟩ else 0))
    have h2 := hF.1 (stepPath m (fun _ => 1) (fun j => ∑ l ∈ Finset.range j,
      if h : l < m then y.ofLp ⟨l, h⟩ else 0))
    unfold Hfun
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ = 2 := by norm_num)

lemma Hbcf_apply {F : Path → ℝ} (hF : IsPathTest F) (m : ℕ) (d : EuclideanSpace ℝ (Fin m)) :
    Hbcf hF m d = Hfun F m d := rfl

lemma walk_step_eq {Ω : Type*} (η : ℕ → Ω → ℝ) (c : ℝ) (m n : ℕ) (ω : Ω)
    (F : Path → ℝ) :
    F (stepPath m (fun _ => c / Real.sqrt n)
      (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) = Hfun F m (walkVec η c m n ω) := by
  unfold Hfun
  congr 1
  funext t
  simp only [stepPath, one_mul]
  have hj := floor_le_N m t
  set j := ⌊(m:ℝ) * (t:ℝ)⌋₊
  have : ∀ l ∈ Finset.range j, (if h : l < m then (walkVec η c m n ω).ofLp ⟨l, h⟩ else 0) =
      c / Real.sqrt n * (∑ i ∈ Finset.range (gridIdx n m (l+1)), η i ω) -
        c / Real.sqrt n * (∑ i ∈ Finset.range (gridIdx n m l), η i ω) := by
    intro l hl
    have hl' : l < m := lt_of_lt_of_le (Finset.mem_range.1 hl) hj
    rw [dif_pos hl']
    simp only [walkVec]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun l => c / Real.sqrt n *
    (∑ i ∈ Finset.range (gridIdx n m l), η i ω)), gridIdx_zero]
  simp

lemma brown_step_eq {ΩB : Type*} (B : ℝ≥0 → ΩB → ℝ) (c : ℝ) (m : ℕ) (ω : ΩB) (hB0 : B 0 ω = 0)
    (F : Path → ℝ) :
    F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)) = Hfun F m (brownVec B c m ω) := by
  unfold Hfun
  congr 1
  funext t
  simp only [stepPath, one_mul]
  have hj := floor_le_N m t
  set j := ⌊(m:ℝ) * (t:ℝ)⌋₊
  have : ∀ l ∈ Finset.range j, (if h : l < m then (brownVec B c m ω).ofLp ⟨l, h⟩ else 0) =
      c * B (tg m (l+1)) ω - c * B (tg m l) ω := by
    intro l hl
    have hl' : l < m := lt_of_lt_of_le (Finset.mem_range.1 hl) hj
    rw [dif_pos hl']
    simp only [brownVec]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub (fun l => c * B (tg m l) ω)]
  have : tg m 0 = 0 := by simp [tg]
  rw [this, hB0]; ring

lemma brown_test_tendsto {F : Path → ℝ} (hF : IsPathTest F) (c : ℝ) (b : ℝ≥0 → ℝ)
    (hb : Continuous b) :
    Tendsto (fun m : ℕ => F (stepPath m (fun _ => c) (fun j => b (tg m j)))) atTop
      (𝓝 (F (fun t => c * b ⟨t, t.2.1⟩))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := brown_close c b hb (ε / 2) (by positivity)
  refine ⟨m₀, fun m hm => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hZ : IsCadlag (fun t : Time => c * b ⟨t, t.2.1⟩) :=
    isCadlag_of_continuous (continuous_const.mul (hb.comp (by fun_prop)))
  have := test_lip hF hZ (isCadlag_stepPath m continuous_const _) (hm₀ m hm)
  unfold tg
  linarith

lemma osc_path (S : ℕ → ℝ) (c : ℝ) (n m : ℕ) (hm : 0 < m) (ε' : ℝ) (hε' : 0 ≤ ε')
    (hgood : ∀ j < m, ∀ k, gridIdx n m j ≤ k → k ≤ gridIdx n m (j+1) →
      |S k - S (gridIdx n m j)| < ε' * Real.sqrt n) (t : Time) :
    |stepPath n (fun _ => c / Real.sqrt n) S t -
      stepPath m (fun _ => c / Real.sqrt n) (fun j => S (gridIdx n m j)) t| ≤ |c| * ε' := by
  simp only [stepPath]
  rw [← mul_sub, abs_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; positivity
  have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hmr : (0:ℝ) < m := Nat.cast_pos.2 hm
  have ht0 : (0:ℝ) ≤ t := t.2.1
  have ht1 : (t:ℝ) ≤ 1 := t.2.2
  set j := ⌊(m:ℝ) * (t:ℝ)⌋₊ with hjdef
  set k := ⌊(n:ℝ) * (t:ℝ)⌋₊ with hkdef
  have hj1 : (j:ℝ) ≤ m * t := Nat.floor_le (by positivity)
  have hj2 : (m:ℝ) * t < j + 1 := Nat.lt_floor_add_one _
  have hjm : j ≤ m := floor_le_N m t
  have hbound : |S k - S (gridIdx n m j)| ≤ ε' * Real.sqrt n := by
    rcases Nat.lt_or_ge j m with hjl | hjg
    · refine (hgood j hjl k ?_ ?_).le
      · unfold gridIdx
        apply Nat.floor_le_floor
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        rw [div_le_iff₀ hmr]; linarith
      · unfold gridIdx
        apply Nat.floor_le_floor
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        rw [le_div_iff₀ hmr]; push_cast; linarith
    · have hjm' : j = m := le_antisymm hjm hjg
      have ht : (t:ℝ) = 1 := by
        have : (m:ℝ) ≤ m * t := by have h' := hj1; rw [hjm'] at h'; exact h'
        nlinarith
      have hk : k = n := by rw [hkdef, ht, mul_one, Nat.floor_natCast]
      rw [hk, hjm', gridIdx_m n m hm, sub_self, abs_zero]; positivity
  rw [abs_div, abs_of_pos hsn]
  calc |c| / Real.sqrt n * |S k - S (gridIdx n m j)| ≤ |c| / Real.sqrt n * (ε' * Real.sqrt n) := by
        gcongr
    _ = |c| * ε' := by field_simp

theorem donsker {Ω ΩB : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩB] {P : Measure Ω}
    {Q : Measure ΩB} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (η : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (η i)) (hind : iIndepFun η P)
    (hid : ∀ i, IdentDistrib (η i) (η 0) P P) (h0 : ∫ ω, η 0 ω ∂P = 0)
    (h2 : ∫ ω, (η 0 ω) ^ 2 ∂P = 1) (hL2 : MemLp (η 0) 2 P)
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B Q) (c : ℝ)
    (F : Path → ℝ) (hF : IsPathTest F) :
    Tendsto (fun n : ℕ => ∫ ω, F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω)) ∂P) atTop
      (𝓝 (∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q)) := by
  have hSm : ∀ k, Measurable (fun ω => ∑ i ∈ Finset.range k, η i ω) := fun k =>
    Finset.measurable_sum _ (fun i _ => hmeas i)
  have hFint : ∀ {μ : Measure Ω} [IsProbabilityMeasure μ] (g : Ω → ℝ), AEMeasurable g μ →
      (∀ ω, |g ω| ≤ 1) → Integrable g μ := fun g hg hb =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω))
  have hFintB : ∀ (g : ΩB → ℝ), AEMeasurable g Q → (∀ ω, |g ω| ≤ 1) → Integrable g Q :=
    fun g hg hb => Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs]; exact hb ω))
  have hU : ∀ n : ℕ, AEMeasurable (fun ω => F (stepPath n (fun _ => c / Real.sqrt n)
      (fun k => ∑ i ∈ Finset.range k, η i ω))) P := fun n =>
    (measurable_test_step hF n continuous_const (Mh := |c / Real.sqrt n|) (fun _ => le_rfl)
      hSm).aemeasurable
  have hPiU : ∀ m n : ℕ, AEMeasurable (fun ω => F (stepPath m (fun _ => c / Real.sqrt n)
      (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω))) P := fun m n =>
    (measurable_test_step hF m continuous_const (Mh := |c / Real.sqrt n|) (fun _ => le_rfl)
      (fun j => hSm _)).aemeasurable
  have hPiZ : ∀ m : ℕ, AEMeasurable (fun ω => F (stepPath m (fun _ => c) (fun j => B (tg m j) ω))) Q :=
    fun m => aemeasurable_test_step hF m continuous_const (Mh := |c|) (fun _ => le_rfl)
      (fun j => hB.aemeasurable _)
  -- Brownian approximation
  have hZlim : Tendsto (fun m : ℕ => ∫ ω, F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)) ∂Q)
      atTop (𝓝 (∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun m => (hPiZ m).aestronglyMeasurable)
      (integrable_const _) (fun m => ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hF.1 _)) ?_
    filter_upwards [hB.cont] with ω hω
    exact brown_test_tendsto hF c (fun s => B s ω) hω
  have hB0 : ∀ᵐ ω ∂Q, B 0 ω = 0 := hB.eval_zero_ae_eq_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := ε / 5 with he
  have hepos : 0 < e := by positivity
  obtain ⟨M1, hM1⟩ := Metric.tendsto_atTop.1 hZlim e hepos
  obtain ⟨m₀, hm₀pos, hm₀⟩ := osc_bound η hmeas hind hid h0 hL2 (e / (|c| + 1)) (by positivity)
    (e / 2) (by positivity)
  set m := max M1 m₀ with hmdef
  have hm : 0 < m := lt_of_lt_of_le hm₀pos (le_max_right _ _)
  have hfdd := fdd η hmeas hind hid h0 h2 B hB c m hm (Hbcf hF m)
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfdd e hepos
  refine ⟨max N1 m, fun n hn => ?_⟩
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hnm : m ≤ n := le_trans (le_max_right _ _) hn
  -- term 1: oscillation
  have t1 : |∫ ω, F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω)) ∂P -
      ∫ ω, F (stepPath m (fun _ => c / Real.sqrt n)
        (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) ∂P| ≤ e + 2 * (e / 2) := by
    refine integral_close (hFint _ (hU n) (fun ω => hF.1 _)) (hFint _ (hPiU m n) (fun ω => hF.1 _))
      {ω | ∃ j < m, ∃ k, gridIdx n m j ≤ k ∧ k ≤ gridIdx n m (j+1) ∧
        e / (|c| + 1) * Real.sqrt n ≤ |∑ i ∈ Finset.range k, η i ω -
          ∑ i ∈ Finset.range (gridIdx n m j), η i ω|}
      e hepos.le (fun ω hω => ?_) (fun ω => ?_) |>.trans ?_
    · apply test_lip hF (isCadlag_stepPath _ continuous_const _) (isCadlag_stepPath _ continuous_const _)
      intro t
      have := osc_path (fun k => ∑ i ∈ Finset.range k, η i ω) c n m hm (e / (|c| + 1))
        (by positivity) (fun j hj k hk1 hk2 => by
          by_contra hcon; push Not at hcon
          exact hω ⟨j, hj, k, hk1, hk2, hcon⟩) t
      refine this.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
    · calc _ ≤ |F _| + |F _| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hF.1 _) (hF.1 _)
        _ = 2 := by norm_num
    · gcongr
      exact hm₀ m (le_max_right _ _) n hnm
  -- term 2: fdd
  have t2 : |∫ ω, F (stepPath m (fun _ => c / Real.sqrt n)
        (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) ∂P -
      ∫ ω, F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)) ∂Q| < e := by
    have e1 : ∫ ω, F (stepPath m (fun _ => c / Real.sqrt n)
        (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) ∂P =
        ∫ ω, Hbcf hF m (walkVec η c m n ω) ∂P := by
      congr 1; funext ω; rw [Hbcf_apply, walk_step_eq η c m n ω F]
    have e2 : ∫ ω, F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)) ∂Q =
        ∫ ω, Hbcf hF m (brownVec B c m ω) ∂Q := by
      refine integral_congr_ae ?_
      filter_upwards [hB0] with ω hω
      rw [Hbcf_apply, brown_step_eq B c m ω hω F]
    rw [e1, e2, ← Real.dist_eq]
    exact hN1 n hnN1
  -- term 3: Brownian
  have t3 := hM1 m (le_max_left _ _)
  rw [Real.dist_eq] at t3 ⊢
  have tri1 := abs_sub_le (∫ ω, F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω)) ∂P)
      (∫ ω, F (stepPath m (fun _ => c / Real.sqrt n)
        (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) ∂P)
      (∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q)
  have tri2 := abs_sub_le (∫ ω, F (stepPath m (fun _ => c / Real.sqrt n)
        (fun j => ∑ i ∈ Finset.range (gridIdx n m j), η i ω)) ∂P)
      (∫ ω, F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)) ∂Q)
      (∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q)
  calc _ < (e + 2 * (e / 2)) + e + e := by linarith
    _ < ε := by rw [he]; linarith

-- Part F: MLE expansion

noncomputable def gfun {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (j : ℕ) (x : Obs) : ℝ :=
  ⨆ q : ℚ, if |(q:ℝ) - θ| ≤ r / (j+1) then |second x q - second x θ| else 0

lemma gfun_terms_le {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (hr : 0 < r) (j : ℕ) (x : Obs)
    (E : ℝ) (hdom : ∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ E) (q : ℚ) :
    (if |(q:ℝ) - θ| ≤ r / (j+1) then |second x q - second x θ| else 0) ≤ 2 * E := by
  have hθ : θ ∈ Icc (θ-r) (θ+r) := ⟨by linarith, by linarith⟩
  have hE : 0 ≤ E := (abs_nonneg _).trans (hdom θ hθ)
  split_ifs with hq
  · have hjr : r / (j+1) ≤ r := div_le_self hr.le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have hqI : (q:ℝ) ∈ Icc (θ-r) (θ+r) := by
      rw [abs_le] at hq; constructor <;> linarith
    calc |second x q - second x θ| ≤ |second x q| + |second x θ| := abs_sub _ _
      _ ≤ E + E := add_le_add (hdom _ hqI) (hdom _ hθ)
      _ = 2 * E := by ring
  · linarith

lemma gfun_bdd {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (hr : 0 < r) (j : ℕ) (x : Obs)
    (E : ℝ) (hdom : ∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ E) :
    BddAbove (range (fun q : ℚ =>
      if |(q:ℝ) - θ| ≤ r / (j+1) then |second x q - second x θ| else 0)) :=
  ⟨2 * E, by rintro _ ⟨q, rfl⟩; exact gfun_terms_le second θ r hr j x E hdom q⟩

lemma gfun_nonneg {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (j : ℕ) (x : Obs) :
    0 ≤ gfun second θ r j x :=
  Real.iSup_nonneg (fun q => by split_ifs <;> simp)

lemma gfun_le {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (hr : 0 < r) (j : ℕ) (x : Obs)
    (E : ℝ) (hdom : ∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ E) :
    gfun second θ r j x ≤ 2 * E :=
  ciSup_le (fun q => gfun_terms_le second θ r hr j x E hdom q)

lemma gfun_bound {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (hr : 0 < r) (x : Obs)
    (hc : ContinuousOn (second x) (Icc (θ-r) (θ+r)))
    (E : ℝ) (hdom : ∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ E) (j : ℕ) (u : ℝ)
    (hu : |u - θ| ≤ r / (j+1)) :
    |second x u - second x θ| ≤ gfun second θ r j x := by
  have hjpos : (0:ℝ) < j + 1 := by positivity
  have hδ : 0 < r / (j+1) := div_pos hr hjpos
  have hjr : r / (j+1) ≤ r := div_le_self hr.le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have huI : u ∈ Icc (θ-r) (θ+r) := by rw [abs_le] at hu; constructor <;> linarith
  by_contra hcon
  push Not at hcon
  set g := gfun second θ r j x
  have hε : 0 < |second x u - second x θ| - g := by linarith
  obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc u huI) _ hε
  -- find a rational q near u inside [θ - δ, θ + δ]
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, |(q:ℝ) - θ| ≤ r / (j+1) ∧ |(q:ℝ) - u| < ρ := by
    rw [abs_le] at hu
    by_cases hlow : θ - r / (j+1) < u
    · have hmx : max (θ - r / (j+1)) (u - ρ) < u := max_lt hlow (sub_lt_self u hρ)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hmx
      refine ⟨q, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [le_max_left (θ - r / (j+1)) (u - ρ)]
      · rw [abs_lt]; constructor <;> linarith [le_max_right (θ - r / (j+1)) (u - ρ)]
    · push Not at hlow
      have : u < min (θ + r / (j+1)) (u + ρ) := lt_min (by linarith) (by linarith)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn this
      refine ⟨q, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [min_le_left (θ + r / (j+1)) (u + ρ)]
      · rw [abs_lt]; constructor <;> linarith [min_le_right (θ + r / (j+1)) (u + ρ)]
  have hqI : (q:ℝ) ∈ Icc (θ-r) (θ+r) := by rw [abs_le] at hq1; constructor <;> linarith
  have h1 := hcont hqI (by rw [Real.dist_eq]; exact hq2)
  rw [Real.dist_eq] at h1
  have h2 : (if |(q:ℝ) - θ| ≤ r / (j+1) then |second x q - second x θ| else 0) ≤ g :=
    le_ciSup (gfun_bdd second θ r hr j x E hdom) q
  rw [if_pos hq1] at h2
  have h3 : |second x u - second x θ| ≤ |second x q - second x θ| + |second x q - second x u| := by
    calc |second x u - second x θ| = |(second x q - second x θ) - (second x q - second x u)| := by
          ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

lemma gfun_tendsto {Obs : Type*} (second : Obs → ℝ → ℝ) (θ r : ℝ) (hr : 0 < r) (x : Obs)
    (hc : ContinuousOn (second x) (Icc (θ-r) (θ+r))) :
    Tendsto (fun j => gfun second θ r j x) atTop (𝓝 0) := by
  have hθ : θ ∈ Icc (θ-r) (θ+r) := ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc θ hθ) (ε / 2) (by positivity)
  obtain ⟨J, hJ⟩ := exists_nat_gt (r / ρ)
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gfun_nonneg _ _ _ _ _)]
  have hjpos : (0:ℝ) < j + 1 := by positivity
  have hjr : r / (j+1) < ρ := by
    rw [div_lt_iff₀ hjpos]
    have : (J:ℝ) ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ hρ] at hJ
    nlinarith
  have hjr' : r / (j+1) ≤ r := div_le_self hr.le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  refine lt_of_le_of_lt (ciSup_le (fun q => ?_)) (half_lt_self hε)
  split_ifs with hq
  · have hqI : (q:ℝ) ∈ Icc (θ-r) (θ+r) := by rw [abs_le] at hq; constructor <;> linarith
    have := hcont hqI (by rw [Real.dist_eq]; linarith)
    rw [Real.dist_eq] at this
    exact this.le
  · linarith

lemma gfun_meas {Obs : Type*} [MeasurableSpace Obs] (second : Obs → ℝ → ℝ)
    (hs : Measurable (Function.uncurry second)) (θ r : ℝ) (j : ℕ) :
    Measurable (gfun second θ r j) := by
  have hsq : ∀ v : ℝ, Measurable (fun x => second x v) := fun v =>
    hs.comp (measurable_id.prodMk measurable_const)
  refine Measurable.iSup (fun q => ?_)
  by_cases hq : |(q:ℝ) - θ| ≤ r / (j+1)
  · simp only [hq, if_true]; exact ((hsq _).sub (hsq _)).abs
  · simp only [hq, if_false]; exact measurable_const

lemma mvt_sum {Obs : Type*} (x : ℕ → Obs) (s h : Obs → ℝ → ℝ) (θ r : ℝ) (k : ℕ)
    (hder : ∀ i, ∀ u ∈ Icc (θ-r) (θ+r), HasDerivAt (s (x i)) (h (x i) u) u)
    (e : ℝ) (he : |e - θ| ≤ r) :
    ∃ ζ, |ζ - θ| ≤ |e - θ| ∧ (∑ i ∈ Finset.range k, s (x i) e) -
      (∑ i ∈ Finset.range k, s (x i) θ) = (e - θ) * ∑ i ∈ Finset.range k, h (x i) ζ := by
  have hD : ∀ u ∈ Icc (θ-r) (θ+r), HasDerivAt (fun v => ∑ i ∈ Finset.range k, s (x i) v)
      (∑ i ∈ Finset.range k, h (x i) u) u := fun u hu =>
    HasDerivAt.fun_sum (fun i _ => hder i u hu)
  rw [abs_le] at he
  rcases lt_trichotomy e θ with hlt | heq | hgt
  · have hsub : Icc e θ ⊆ Icc (θ-r) (θ+r) := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (fun v => ∑ i ∈ Finset.range k, s (x i) v)
      (fun u => ∑ i ∈ Finset.range k, h (x i) u) hlt
      (fun v hv => (hD v (hsub hv)).continuousAt.continuousWithinAt)
      (fun v hv => hD v (hsub (Ioo_subset_Icc_self hv)))
    refine ⟨ζ, ?_, ?_⟩
    · rw [abs_le, abs_of_neg (by linarith)]; constructor <;> linarith [hζ.1, hζ.2]
    · rw [hζeq]; field_simp; ring
  · exact ⟨θ, by simp, by rw [heq]; simp⟩
  · have hsub : Icc θ e ⊆ Icc (θ-r) (θ+r) := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨ζ, hζ, hζeq⟩ := exists_hasDerivAt_eq_slope (fun v => ∑ i ∈ Finset.range k, s (x i) v)
      (fun u => ∑ i ∈ Finset.range k, h (x i) u) hgt
      (fun v hv => (hD v (hsub hv)).continuousAt.continuousWithinAt)
      (fun v hv => hD v (hsub (Ioo_subset_Icc_self hv)))
    refine ⟨ζ, ?_, ?_⟩
    · rw [abs_le, abs_of_pos (by linarith)]; constructor <;> linarith [hζ.1, hζ.2]
    · rw [hζeq]; field_simp


lemma det_expansion {Obs : Type*} (x : ℕ → Obs) (s h : Obs → ℝ → ℝ) (θ r I : ℝ) (hr : 0 < r)
    (hI : 0 < I) (e : ℕ → ℝ) (g : ℕ → Obs → ℝ) (G : ℕ → ℝ)
    (hder : ∀ i, ∀ u ∈ Icc (θ-r) (θ+r), HasDerivAt (s (x i)) (h (x i) u) u)
    (hg : ∀ i (j : ℕ) (u : ℝ), |u - θ| ≤ r / (j+1) → |h (x i) u - h (x i) θ| ≤ g j (x i))
    (he : Tendsto e atTop (𝓝 θ))
    (hroot : ∀ᶠ k in atTop, ∑ i ∈ Finset.range k, s (x i) (e k) = 0)
    (hslln : Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, h (x i) θ) / k) atTop (𝓝 (-I)))
    (hgl : ∀ j, Tendsto (fun k : ℕ => (∑ i ∈ Finset.range k, g j (x i)) / k) atTop (𝓝 (G j)))
    (hG : Tendsto G atTop (𝓝 0)) :
    ∀ ρ > 0, ∃ L : ℕ, ∀ k ≥ L,
      |k * (e k - θ) - (∑ i ∈ Finset.range k, s (x i) θ) / I| ≤
          ρ * |∑ i ∈ Finset.range k, s (x i) θ| ∧
        |e k - θ| ≤ ρ * |∑ i ∈ Finset.range k, s (x i) θ| := by
  intro ρ hρ
  set ρ' := min (I / 6) (ρ * I ^ 2 / 6) with hρ'
  have hρ'pos : 0 < ρ' := lt_min (by positivity) (by positivity)
  have hρ'1 : ρ' ≤ I / 6 := min_le_left _ _
  have hρ'2 : ρ' ≤ ρ * I ^ 2 / 6 := min_le_right _ _
  obtain ⟨j, hj⟩ := ((hG.eventually (gt_mem_nhds hρ'pos))).exists
  have hjpos : (0:ℝ) < j + 1 := by positivity
  have hδ : 0 < r / (j+1) := div_pos hr hjpos
  have hjr : r / (j+1) ≤ r := div_le_self hr.le (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  have ev1 : ∀ᶠ k in atTop, |e k - θ| ≤ r / (j+1) := by
    have := (Metric.tendsto_nhds.1 he) _ hδ
    filter_upwards [this] with k hk; rw [Real.dist_eq] at hk; exact hk.le
  have ev3 : ∀ᶠ k in atTop, |(∑ i ∈ Finset.range k, h (x i) θ) / k + I| < ρ' := by
    have := (Metric.tendsto_nhds.1 hslln) _ hρ'pos
    filter_upwards [this] with k hk; rw [Real.dist_eq, sub_neg_eq_add] at hk; exact hk
  have ev4 : ∀ᶠ k in atTop, |(∑ i ∈ Finset.range k, g j (x i)) / k - G j| < ρ' := by
    have := (Metric.tendsto_nhds.1 (hgl j)) _ hρ'pos
    filter_upwards [this] with k hk; rw [Real.dist_eq] at hk; exact hk
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / (I * ρ))
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ev1.and (hroot.and (ev3.and (ev4.and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop n₀))))))
  refine ⟨L, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL k hk
  have hkr : (0:ℝ) < k := Nat.cast_pos.2 h5
  set S := ∑ i ∈ Finset.range k, s (x i) θ with hS
  obtain ⟨ζ, hζ, hmvt⟩ := mvt_sum x s h θ r k hder (e k) (h1.trans hjr)
  rw [h2, zero_sub] at hmvt
  set J := -(∑ i ∈ Finset.range k, h (x i) ζ) / k with hJ
  have hζ' : |ζ - θ| ≤ r / (j+1) := hζ.trans h1
  have hJI : |J - I| < 3 * ρ' := by
    have hsum : |∑ i ∈ Finset.range k, h (x i) ζ - ∑ i ∈ Finset.range k, h (x i) θ| ≤
        ∑ i ∈ Finset.range k, g j (x i) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hg i j ζ hζ'))
    have hgk : (∑ i ∈ Finset.range k, g j (x i)) / k < G j + ρ' := by
      have := (abs_lt.1 h4).2; linarith
    have e1 : J - I = -((∑ i ∈ Finset.range k, h (x i) θ) / k + I) -
        (∑ i ∈ Finset.range k, h (x i) ζ - ∑ i ∈ Finset.range k, h (x i) θ) / k := by
      rw [hJ]; field_simp; ring
    rw [e1]
    calc |-((∑ i ∈ Finset.range k, h (x i) θ) / k + I) -
          (∑ i ∈ Finset.range k, h (x i) ζ - ∑ i ∈ Finset.range k, h (x i) θ) / k|
        ≤ |(∑ i ∈ Finset.range k, h (x i) θ) / k + I| +
          |∑ i ∈ Finset.range k, h (x i) ζ - ∑ i ∈ Finset.range k, h (x i) θ| / k := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_neg, abs_div, abs_of_pos hkr]
      _ < ρ' + (G j + ρ') := by
          refine add_lt_add_of_lt_of_le h3 ?_
          refine le_trans ?_ hgk.le
          exact div_le_div_of_nonneg_right hsum hkr.le
      _ < 3 * ρ' := by linarith
  have hJpos : I / 2 ≤ J := by
    have := (abs_lt.1 hJI).1; linarith
  have hJ0 : 0 < J := by linarith
  have hSeq : S = k * J * (e k - θ) := by
    rw [hJ]; field_simp; linarith [hmvt]
  have hkD : k * (e k - θ) = S / J := by
    rw [hSeq]; field_simp
  constructor
  · rw [hkD]
    have e2 : S / J - S / I = S * (I - J) / (J * I) := by field_simp
    rw [e2, abs_div, abs_mul, abs_of_pos (mul_pos hJ0 hI)]
    rw [div_le_iff₀ (mul_pos hJ0 hI)]
    have : |I - J| ≤ 3 * ρ' := by rw [abs_sub_comm]; exact hJI.le
    calc |S| * |I - J| ≤ |S| * (3 * ρ') := by gcongr
      _ ≤ |S| * (ρ * (I / 2 * I)) := by
          have e3 : ρ * (I / 2 * I) = 3 * (ρ * I ^ 2 / 6) := by ring
          have h3r : 3 * ρ' ≤ ρ * (I / 2 * I) := by rw [e3]; linarith
          exact mul_le_mul_of_nonneg_left h3r (abs_nonneg _)
      _ ≤ ρ * |S| * (J * I) := by
          have : I / 2 * I ≤ J * I := by gcongr
          have h := mul_le_mul_of_nonneg_left this (mul_nonneg hρ.le (abs_nonneg S))
          calc |S| * (ρ * (I / 2 * I)) = ρ * |S| * (I / 2 * I) := by ring
            _ ≤ _ := h
  · have hD : e k - θ = S / (k * J) := by
      rw [hSeq]; field_simp
    rw [hD, abs_div, abs_of_pos (mul_pos hkr hJ0), div_le_iff₀ (mul_pos hkr hJ0)]
    have hk2 : 2 / (I * ρ) < k := hn₀.trans_le (by exact_mod_cast h6)
    rw [div_lt_iff₀ (by positivity)] at hk2
    have : 1 ≤ ρ * (k * J) := by nlinarith
    nlinarith [abs_nonneg S]


lemma approx_point (n : ℕ) (hn : 0 < n) (t : Time) (e S : ℕ → ℝ) (θ I ρ lam ε : ℝ) (L : ℕ)
    (M : ℝ) (hI : 0 < I) (hρ : ρ = ε / (4 * lam)) (hlam : 0 < lam) (hε : 0 < ε)
    (hA : ∀ k, L ≤ k → |k * (e k - θ) - S k / I| ≤ ρ * |S k| ∧ |e k - θ| ≤ ρ * |S k|)
    (hmax : ∀ k ≤ n, |S k| < lam * Real.sqrt n)
    (hR : ∑ k ∈ Finset.range L, (|e k - θ| + |S k| / I) < M)
    (hnM : (L + 1) * M ≤ ε * Real.sqrt n) :
    |(t:ℝ) * Real.sqrt n * (e ⌊(n:ℝ) * (t:ℝ)⌋₊ - θ) -
      1 / (I * Real.sqrt n) * S ⌊(n:ℝ) * (t:ℝ)⌋₊| ≤ ε := by
  have hnr : (0:ℝ) < n := Nat.cast_pos.2 hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hsn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnr.le
  have ht0 : (0:ℝ) ≤ t := t.2.1
  set k := ⌊(n:ℝ) * (t:ℝ)⌋₊ with hkdef
  have hk1 : (k:ℝ) ≤ n * t := Nat.floor_le (by positivity)
  have hk2 : (n:ℝ) * t < k + 1 := Nat.lt_floor_add_one _
  have hkn : k ≤ n := floor_le_N n t
  have e1 : (t:ℝ) * Real.sqrt n * (e k - θ) - 1 / (I * Real.sqrt n) * S k =
      (((n:ℝ) * (t:ℝ)) * (e k - θ) - S k / I) / Real.sqrt n := by
    rw [eq_div_iff hsn.ne']
    have h3 : 1 / (I * Real.sqrt n) * S k * Real.sqrt n = S k / I := by field_simp
    calc ((t:ℝ) * Real.sqrt n * (e k - θ) - 1 / (I * Real.sqrt n) * S k) * Real.sqrt n
        = t * (Real.sqrt n * Real.sqrt n) * (e k - θ) - 1 / (I * Real.sqrt n) * S k * Real.sqrt n := by
          ring
      _ = ((n:ℝ) * (t:ℝ)) * (e k - θ) - S k / I := by rw [hsn2, h3]; ring
  rw [e1, abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
  have hR0 : 0 ≤ ∑ k ∈ Finset.range L, (|e k - θ| + |S k| / I) :=
    Finset.sum_nonneg (fun k _ => by positivity)
  rcases le_or_gt L k with hLk | hkL
  · obtain ⟨hA1, hA2⟩ := hA k hLk
    have hSk := hmax k hkn
    have e2 : ((n:ℝ) * (t:ℝ)) * (e k - θ) - S k / I = (k * (e k - θ) - S k / I) + ((n:ℝ) * (t:ℝ) - k) * (e k - θ) := by
      ring
    rw [e2]
    calc |(k * (e k - θ) - S k / I) + ((n:ℝ) * (t:ℝ) - k) * (e k - θ)|
        ≤ |k * (e k - θ) - S k / I| + |((n:ℝ) * (t:ℝ) - k) * (e k - θ)| := abs_add_le _ _
      _ ≤ ρ * |S k| + 1 * (ρ * |S k|) := by
          refine add_le_add hA1 ?_
          rw [abs_mul]
          refine mul_le_mul ?_ hA2 (abs_nonneg _) zero_le_one
          rw [abs_le]; constructor <;> linarith
      _ ≤ 2 * ρ * (lam * Real.sqrt n) := by
          have : 0 ≤ ρ := by rw [hρ]; positivity
          nlinarith
      _ ≤ ε * Real.sqrt n := by
          rw [hρ]; field_simp; nlinarith
  · have hterm : |e k - θ| + |S k| / I ≤ ∑ k ∈ Finset.range L, (|e k - θ| + |S k| / I) :=
      Finset.single_le_sum (f := fun k => |e k - θ| + |S k| / I) (fun k _ => by positivity)
        (Finset.mem_range.2 hkL)
    have hnt : (n:ℝ) * t ≤ L := by
      have : ((k:ℕ):ℝ) + 1 ≤ L := by exact_mod_cast hkL
      linarith
    calc |((n:ℝ) * (t:ℝ)) * (e k - θ) - S k / I| ≤ ((n:ℝ) * (t:ℝ)) * |e k - θ| + |S k| / I := by
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos hI]
      _ ≤ L * (|e k - θ| + |S k| / I) + 1 * (|e k - θ| + |S k| / I) := by
          have h1 : 0 ≤ |e k - θ| := abs_nonneg _
          have h2 : 0 ≤ |S k| / I := by positivity
          nlinarith
      _ = (L + 1) * (|e k - θ| + |S k| / I) := by ring
      _ ≤ (L + 1) * M := by
          gcongr
          linarith
      _ ≤ ε * Real.sqrt n := hnM


theorem mle_ae {Obs Ω : Type*} [MeasurableSpace Obs] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Obs} {logLik score second : Obs → ℝ → ℝ} {θ r : ℝ}
    {estimate : ℕ → Ω → ℝ} (hfit : RegularFit P X logLik score second θ r estimate) :
    ∀ᵐ ω ∂P, ∀ ρ > 0, ∃ L : ℕ, ∀ k ≥ L,
      |k * (estimate k ω - θ) - (∑ i ∈ Finset.range k, score (X i ω) θ) /
          (-(∫ ω, second (X 0 ω) θ ∂P))| ≤ ρ * |∑ i ∈ Finset.range k, score (X i ω) θ| ∧
        |estimate k ω - θ| ≤ ρ * |∑ i ∈ Finset.range k, score (X i ω) θ| := by
  obtain ⟨env, henv_int, henv⟩ := hfit.domination
  have hXm := hfit.observation_measurable
  have hmap : ∀ i, P.map (X i) = P.map (X 0) := fun i => (hfit.same_law i).map_eq
  have hgood : ∀ᵐ x ∂(P.map (X 0)), ContinuousOn (second x) (Icc (θ-r) (θ+r)) ∧
      (∀ u ∈ Icc (θ-r) (θ+r), HasDerivAt (score x) (second x u) u) ∧
      (∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ env x) := by
    filter_upwards [hfit.derivatives, henv] with x h1 h2
    exact ⟨h1.1, fun u hu => (h1.2 u hu).2, h2⟩
  have hgoodi : ∀ᵐ ω ∂P, ∀ i, (ContinuousOn (second (X i ω)) (Icc (θ-r) (θ+r)) ∧
      (∀ u ∈ Icc (θ-r) (θ+r), HasDerivAt (score (X i ω)) (second (X i ω) u) u) ∧
      (∀ u ∈ Icc (θ-r) (θ+r), |second (X i ω) u| ≤ env (X i ω))) := by
    rw [ae_all_iff]
    intro i
    exact ae_of_ae_map (hXm i).aemeasurable (by rw [hmap i]; exact hgood)
  have hsm := hfit.second_measurable
  have hsθ : Measurable (fun x => second x θ) := hsm.comp (measurable_id.prodMk measurable_const)
  have henvX : Integrable (fun ω => env (X 0 ω)) P := henv_int.comp_measurable (hXm 0)
  have hr := hfit.radius_pos
  have hθI : θ ∈ Icc (θ-r) (θ+r) := ⟨by linarith, by linarith⟩
  have hint2 : Integrable (fun ω => second (X 0 ω) θ) P := by
    refine henvX.mono' (hsθ.comp (hXm 0)).aestronglyMeasurable ?_
    filter_upwards [hgoodi] with ω hω
    rw [Real.norm_eq_abs]; exact (hω 0).2.2 θ hθI
  have hslln := strong_law_ae_real (fun i ω => second (X i ω) θ) hint2
    (fun i j hij => (hfit.independent.indepFun hij).comp hsθ hsθ)
    (fun i => (hfit.same_law i).comp hsθ)
  have hgm := fun j => gfun_meas second hsm θ r j
  have hintg : ∀ j, Integrable (fun ω => gfun second θ r j (X 0 ω)) P := fun j => by
    refine (henvX.const_mul 2).mono' ((hgm j).comp (hXm 0)).aestronglyMeasurable ?_
    filter_upwards [hgoodi] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (gfun_nonneg _ _ _ _ _)]
    exact gfun_le second θ r hr j _ _ (hω 0).2.2
  have hsllng : ∀ᵐ ω ∂P, ∀ j, Tendsto (fun k : ℕ =>
      (∑ i ∈ Finset.range k, gfun second θ r j (X i ω)) / k)
      atTop (𝓝 (∫ ω, gfun second θ r j (X 0 ω) ∂P)) := by
    rw [ae_all_iff]
    intro j
    exact strong_law_ae_real (fun i ω => gfun second θ r j (X i ω)) (hintg j)
      (fun i i' hii' => (hfit.independent.indepFun hii').comp (hgm j) (hgm j))
      (fun i => (hfit.same_law i).comp (hgm j))
  have hG : Tendsto (fun j => ∫ ω, gfun second θ r j (X 0 ω) ∂P) atTop (𝓝 0) := by
    have h0 : (∫ ω, (0:ℝ) ∂P) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun ω => 2 * env (X 0 ω))
      (fun j => ((hgm j).comp (hXm 0)).aestronglyMeasurable) (henvX.const_mul 2) (fun j => ?_) ?_
    · filter_upwards [hgoodi] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (gfun_nonneg _ _ _ _ _)]
      exact gfun_le second θ r hr j _ _ (hω 0).2.2
    · filter_upwards [hgoodi] with ω hω
      exact gfun_tendsto second θ r hr _ (hω 0).1
  filter_upwards [hgoodi, hslln, hsllng, hfit.consistent, hfit.score_root] with ω hω h1 h2 h3 h4
  intro ρ hρ
  exact det_expansion (fun i => X i ω) score second θ r (-(∫ ω, second (X 0 ω) θ ∂P))
    hr hfit.information_pos (fun k => estimate k ω) (gfun second θ r)
    (fun j => ∫ ω, gfun second θ r j (X 0 ω) ∂P)
    (fun i => (hω i).2.1)
    (fun i j u hu => gfun_bound second θ r hr _ (hω i).1 _ (hω i).2.2 j u hu)
    h3 h4 (by rw [neg_neg]; exact h1) h2 hG ρ hρ

theorem mle_approx {Obs Ω : Type*} [MeasurableSpace Obs] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Obs} {logLik score second : Obs → ℝ → ℝ} {θ r : ℝ}
    {estimate : ℕ → Ω → ℝ} (hfit : RegularFit P X logLik score second θ r estimate)
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set Ω, P.real E ≤ δ ∧ ∀ ω ∉ E, ∀ t : Time,
      |(t:ℝ) * Real.sqrt n * (estimate ⌊(n:ℝ) * (t:ℝ)⌋₊ ω - θ) -
        1 / ((-(∫ ω, second (X 0 ω) θ ∂P)) * Real.sqrt n) *
          ∑ i ∈ Finset.range ⌊(n:ℝ) * (t:ℝ)⌋₊, score (X i ω) θ| ≤ ε := by
  set I := -(∫ ω, second (X 0 ω) θ ∂P) with hIdef
  have hI : 0 < I := hfit.information_pos
  set V := ∫ ω, (score (X 0 ω) θ) ^ 2 ∂P with hVdef
  have hXm := hfit.observation_measurable
  have hscm : Measurable (fun x => score x θ) :=
    hfit.score_measurable.comp (measurable_id.prodMk measurable_const)
  set ξ : ℕ → Ω → ℝ := fun i ω => score (X i ω) θ with hξ
  have hξm : ∀ i, Measurable (ξ i) := fun i => hscm.comp (hXm i)
  have hξind : iIndepFun ξ P := hfit.independent.comp (fun _ x => score x θ) (fun _ => hscm)
  have hξid : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i => (hfit.same_law i).comp hscm
  have hξL2_0 : MemLp (ξ 0) 2 P :=
    (memLp_two_iff_integrable_sq (hξm 0).aestronglyMeasurable).2 hfit.score_square_integrable
  have hξL2 : ∀ i, MemLp (ξ i) 2 P := fun i => (hξid i).memLp_iff.2 hξL2_0
  have hξc : ∀ i, ∫ ω, ξ i ω ∂P = 0 := fun i => by
    rw [(hξid i).integral_eq]; exact hfit.score_centered
  have hξv : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂P ≤ V := fun i =>
    le_of_eq (((hξid i).comp (measurable_id.pow_const 2)).integral_eq)
  have hV0 : 0 ≤ V := integral_nonneg (fun ω => sq_nonneg _)
  set S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range k, ξ i ω with hS
  have hSm : ∀ k, Measurable (S k) := fun k => Finset.measurable_sum _ (fun i _ => hξm i)
  set lam := 3 * V / δ + 1 with hlam
  have hlam1 : 1 ≤ lam := by have : 0 ≤ 3 * V / δ := by positivity
                             linarith
  have hlampos : 0 < lam := by linarith
  have hVlam : V / lam ^ 2 ≤ δ / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : lam ≤ lam ^ 2 := by nlinarith
    have h2 : 3 * V / δ ≤ lam := by linarith
    rw [div_le_iff₀ hδ] at h2
    nlinarith
  set ρ := ε / (4 * lam) with hρ
  have hρpos : 0 < ρ := by positivity
  set A : ℕ → Set Ω := fun L => {ω | ∀ k, L ≤ k → |k * (estimate k ω - θ) - S k ω / I| ≤
    ρ * |S k ω| ∧ |estimate k ω - θ| ≤ ρ * |S k ω|} with hA
  have hem : ∀ k, Measurable (estimate k) := hfit.estimator_measurable
  have hAm : ∀ L, MeasurableSet (A L) := fun L => by
    have : A L = ⋂ k, ⋂ (_ : L ≤ k), ({ω | |k * (estimate k ω - θ) - S k ω / I| ≤ ρ * |S k ω|} ∩
        {ω | |estimate k ω - θ| ≤ ρ * |S k ω|}) := by
      ext ω; simp only [hA, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    rw [this]
    refine MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      (measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)))
    · exact ((((hem k).sub_const θ).const_mul _).sub ((hSm k).div_const _)).abs
    · exact (hSm k).abs.const_mul _
    · exact ((hem k).sub_const θ).abs
    · exact (hSm k).abs.const_mul _
  have hAmono : Monotone A := fun L L' hLL' ω hω k hk => hω k (hLL'.trans hk)
  have hAae : ∀ᵐ ω ∂P, ∃ L, ω ∈ A L := by
    filter_upwards [mle_ae hfit] with ω hω
    obtain ⟨L, hL⟩ := hω ρ hρpos
    exact ⟨L, fun k hk => hL k hk⟩
  obtain ⟨L, hL⟩ : ∃ L, P.real (A L)ᶜ ≤ δ / 3 := by
    have hlim : Tendsto (fun L => P (A L)ᶜ) atTop (𝓝 (P (⋂ L, (A L)ᶜ))) :=
      tendsto_measure_iInter_atTop (fun L => (hAm L).compl.nullMeasurableSet)
        (fun L L' h => Set.compl_subset_compl.2 (hAmono h)) ⟨0, measure_ne_top _ _⟩
    have h0 : P (⋂ L, (A L)ᶜ) = 0 := by
      have := ae_iff.1 hAae
      convert this using 2
      ext ω; simp
    rw [h0] at hlim
    obtain ⟨L, hL⟩ := (ENNReal.tendsto_nhds_zero.1 hlim (ENNReal.ofReal (δ / 3))
      (by simp; positivity)).exists
    exact ⟨L, ENNReal.toReal_le_of_le_ofReal (by positivity) hL⟩
  set R : Ω → ℝ := fun ω => ∑ k ∈ Finset.range L, (|estimate k ω - θ| + |S k ω| / I) with hR
  have hRm : Measurable R := Finset.measurable_sum _ (fun k _ =>
    ((hem k).sub_const θ).abs.add ((hSm k).abs.div_const _))
  obtain ⟨M, hM⟩ : ∃ M : ℕ, P.real {ω | (M:ℝ) ≤ R ω} ≤ δ / 3 := by
    have hlim : Tendsto (fun M : ℕ => P {ω | (M:ℝ) ≤ R ω}) atTop
        (𝓝 (P (⋂ M : ℕ, {ω | (M:ℝ) ≤ R ω}))) :=
      tendsto_measure_iInter_atTop (fun M => (measurableSet_le measurable_const hRm).nullMeasurableSet)
        (fun M M' h ω hω => show (M:ℝ) ≤ R ω from le_trans (by exact_mod_cast h) (show (M':ℝ) ≤ R ω from hω)) ⟨0, measure_ne_top _ _⟩
    have h0 : (⋂ M : ℕ, {ω | (M:ℝ) ≤ R ω}) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨M, hM⟩ := exists_nat_gt (R ω)
      exact ⟨M, hM⟩
    rw [h0, measure_empty] at hlim
    obtain ⟨M, hM⟩ := (ENNReal.tendsto_nhds_zero.1 hlim (ENNReal.ofReal (δ / 3))
      (by simp; positivity)).exists
    exact ⟨M, ENNReal.toReal_le_of_le_ofReal (by positivity) hM⟩
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (((L + 1) * M / ε) ^ 2)
  filter_upwards [eventually_ge_atTop (n₁ + 1)] with n hn
  have hnpos : 0 < n := by omega
  have hnr : (0:ℝ) < n := Nat.cast_pos.2 hnpos
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  set Emax : Set Ω := {ω | ∃ k ≤ n, lam * Real.sqrt n ≤ |S k ω|} with hEmax
  have hPmax : P.real Emax ≤ δ / 3 := by
    have h1 := maxIneq' ξ hξm hξind hξc 2 (Or.inl rfl) (fun i => by exact_mod_cast hξL2 i) n
      (lam * Real.sqrt n) (by positivity)
    have h2 := second_moment ξ hξm hξind hξc hξL2 V hξv n
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have e : (lam * Real.sqrt n) ^ 2 = lam ^ 2 * n := by rw [mul_pow, Real.sq_sqrt hnr.le]
    rw [e]
    have : V ≤ δ / 3 * lam ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hVlam
    calc ∫ ω, (∑ i ∈ Finset.range n, ξ i ω) ^ 2 ∂P ≤ n * V := h2
      _ ≤ n * (δ / 3 * lam ^ 2) := by gcongr
      _ = δ / 3 * (lam ^ 2 * n) := by ring
  refine ⟨Emax ∪ (A L)ᶜ ∪ {ω | (M:ℝ) ≤ R ω}, ?_, fun ω hω t => ?_⟩
  · calc P.real (Emax ∪ (A L)ᶜ ∪ {ω | (M:ℝ) ≤ R ω})
        ≤ P.real (Emax ∪ (A L)ᶜ) + P.real {ω | (M:ℝ) ≤ R ω} := measureReal_union_le _ _
      _ ≤ (P.real Emax + P.real (A L)ᶜ) + P.real {ω | (M:ℝ) ≤ R ω} := by
          gcongr; exact measureReal_union_le _ _
      _ ≤ δ / 3 + δ / 3 + δ / 3 := by gcongr
      _ = δ := by ring
  · simp only [Set.mem_union, not_or] at hω
    obtain ⟨⟨hω1, hω2⟩, hω3⟩ := hω
    have hAω : ω ∈ A L := by simpa using hω2
    have hmax : ∀ k ≤ n, |S k ω| < lam * Real.sqrt n := fun k hk => by
      by_contra hc; push Not at hc; exact hω1 ⟨k, hk, hc⟩
    have hRω : R ω < M := by simpa using hω3
    have hnM : (L + 1) * (M:ℝ) ≤ ε * Real.sqrt n := by
      have h1 : ((L + 1) * M / ε) ^ 2 < n := hn₁.trans_le (by exact_mod_cast (by omega : n₁ ≤ n))
      have h2 : (L + 1) * (M:ℝ) / ε < Real.sqrt n := by
        rw [Real.lt_sqrt (by positivity)]; exact h1
      rw [div_lt_iff₀ hε] at h2
      linarith
    exact approx_point n hnpos t (fun k => estimate k ω) (fun k => S k ω) θ I ρ lam ε L M hI hρ
      hlampos hε (fun k hk => hAω k hk) hmax hRω hnM


theorem aux.{u, v, w} :
    ∀ {Obs : Type w} {Ω : Type u} {ΩB : Type v}
      [MeasurableSpace Obs] [MeasurableSpace Ω] [MeasurableSpace ΩB]
      (P : Measure Ω) (Q : Measure ΩB) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (X : ℕ → Ω → Obs) (logLik score second : Obs → ℝ → ℝ)
      (θ r : ℝ) (estimate : ℕ → Ω → ℝ) (B : ℝ≥0 → ΩB → ℝ),
      RegularFit P X logLik score second θ r estimate → IsBrownianReal B Q →
    let V := ∫ ω, (score (X 0 ω) θ)^2 ∂P
    let I := -(∫ ω, second (X 0 ω) θ ∂P)
    PathLawsConverge P Q
      (fun n ω t => (t : ℝ) * Real.sqrt n *
        (estimate (⌊(n : ℝ)*(t : ℝ)⌋₊) ω - θ))
      (fun ω t => (Real.sqrt V/I) * B ⟨(t : ℝ),t.2.1⟩ ω) := by
  intro Obs Ω ΩB _ _ _ P Q _ _ X logLik score second θ r estimate B hfit hB V I
  have hI : 0 < I := hfit.information_pos
  have hV : 0 < V := hfit.score_variance_pos
  have hsV : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  have hXm := hfit.observation_measurable
  have hscm : Measurable (fun x => score x θ) :=
    hfit.score_measurable.comp (measurable_id.prodMk measurable_const)
  have hem : ∀ k, Measurable (fun ω => estimate k ω - θ) := fun k =>
    (hfit.estimator_measurable k).sub_const θ
  have hh : ∀ n : ℕ, Continuous (fun t : Time => (t:ℝ) * Real.sqrt n) := fun n =>
    continuous_subtype_val.mul continuous_const
  have hhb : ∀ n : ℕ, ∀ t : Time, |(t:ℝ) * Real.sqrt n| ≤ Real.sqrt n := fun n t => by
    rw [abs_of_nonneg (mul_nonneg t.2.1 (Real.sqrt_nonneg _))]
    have := t.2.2
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have hXcad : ∀ (n : ℕ) (ω : Ω), IsCadlag (stepPath n (fun t : Time => (t:ℝ) * Real.sqrt n)
      (fun k => estimate k ω - θ)) := fun n ω => isCadlag_stepPath n (hh n) _
  set c := Real.sqrt V / I with hc
  set η : ℕ → Ω → ℝ := fun i ω => score (X i ω) θ / Real.sqrt V with hη
  have hηm : ∀ i, Measurable (η i) := fun i => (hscm.comp (hXm i)).div_const _
  have hηeq : ∀ (n : ℕ) (ω : Ω) (k : ℕ), c / Real.sqrt n * ∑ i ∈ Finset.range k, η i ω =
      1 / (I * Real.sqrt n) * ∑ i ∈ Finset.range k, score (X i ω) θ := fun n ω k => by
    simp only [hη]
    rw [← Finset.sum_div]
    have h1 : Real.sqrt V / Real.sqrt V = 1 := div_self hsV.ne'
    calc c / Real.sqrt n * ((∑ i ∈ Finset.range k, score (X i ω) θ) / Real.sqrt V)
        = (Real.sqrt V / Real.sqrt V) *
          (1 / (I * Real.sqrt n) * ∑ i ∈ Finset.range k, score (X i ω) θ) := by rw [hc]; ring
      _ = _ := by rw [h1, one_mul]
  have hind : iIndepFun η P :=
    hfit.independent.comp (fun _ x => score x θ / Real.sqrt V) (fun _ => hscm.div_const _)
  have hid : ∀ i, IdentDistrib (η i) (η 0) P P := fun i =>
    (hfit.same_law i).comp (hscm.div_const _)
  have h0 : ∫ ω, η 0 ω ∂P = 0 := by
    simp only [hη]; rw [integral_div, hfit.score_centered, zero_div]
  have h2 : ∫ ω, (η 0 ω) ^ 2 ∂P = 1 := by
    simp only [hη, div_pow, Real.sq_sqrt hV.le]
    rw [integral_div]; exact div_self hV.ne'
  have hL2 : MemLp (η 0) 2 P := by
    rw [memLp_two_iff_integrable_sq (hηm 0).aestronglyMeasurable]
    simp only [hη, div_pow, Real.sq_sqrt hV.le]
    exact hfit.score_square_integrable.div_const _
  refine ⟨fun n => ae_of_all _ (fun ω => hXcad n ω), ?_, fun F hF => ⟨fun n => ?_, ?_, ?_⟩⟩
  · filter_upwards [hB.cont] with ω hω
    exact isCadlag_of_continuous (continuous_const.mul (hω.comp (by fun_prop)))
  · exact (measurable_test_step hF n (hh n) (hhb n) hem).aemeasurable
  · refine aemeasurable_of_tendsto_metrizable_ae atTop
      (f := fun (m : ℕ) ω => F (stepPath m (fun _ => c) (fun j => B (tg m j) ω)))
      (fun m => aemeasurable_test_step hF m continuous_const (Mh := |c|) (fun _ => le_rfl)
        (fun j => hB.aemeasurable _)) ?_
    filter_upwards [hB.cont] with ω hω
    exact brown_test_tendsto hF c (fun s => B s ω) hω
  · have hD := donsker η hηm hind hid h0 h2 hL2 B hB c F hF
    rw [Metric.tendsto_atTop] at hD ⊢
    intro ε hε
    obtain ⟨N1, hN1⟩ := hD (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
      (mle_approx hfit (ε / 4) (by positivity) (ε / 8) (by positivity))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    obtain ⟨E, hE, hEω⟩ := hN2 n (le_trans (le_max_right _ _) hn)
    have hd := hN1 n (le_trans (le_max_left _ _) hn)
    have hFX := measurable_test_step hF n (hh n) (hhb n) hem
    have hFW := measurable_test_step hF n continuous_const (Mh := |c / Real.sqrt n|)
      (fun _ => le_rfl) (fun k => Finset.measurable_sum (Finset.range k) (fun i _ => hηm i))
    have hint : ∀ g : Ω → ℝ, Measurable g → (∀ ω, |g ω| ≤ 1) → Integrable g P := fun g hg hb =>
      Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ (fun ω => by
        rw [Real.norm_eq_abs]; exact hb ω))
    have hpt : ∀ ω ∉ E, |F (stepPath n (fun t : Time => (t:ℝ) * Real.sqrt n)
        (fun k => estimate k ω - θ)) - F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω))| ≤ ε / 4 := fun ω hω => by
      apply test_lip hF (hXcad n ω) (isCadlag_stepPath _ continuous_const _)
      intro t
      have := hEω ω hω t
      simp only [stepPath]
      rw [hηeq n ω]
      exact this
    have hb2 : ∀ ω, |F (stepPath n (fun t : Time => (t:ℝ) * Real.sqrt n)
        (fun k => estimate k ω - θ)) - F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω))| ≤ 2 := fun ω => by
      calc _ ≤ |F _| + |F _| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (hF.1 _) (hF.1 _)
        _ = 2 := by norm_num
    have hcl := integral_close (hint _ hFX (fun ω => hF.1 _)) (hint _ hFW (fun ω => hF.1 _)) E
      (ε / 4) (by positivity) hpt hb2
    rw [Real.dist_eq] at hd ⊢
    show |∫ ω, F (stepPath n (fun t : Time => (t:ℝ) * Real.sqrt n)
        (fun k => estimate k ω - θ)) ∂P - ∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q| < ε
    have tri := abs_sub_le (∫ ω, F (stepPath n (fun t : Time => (t:ℝ) * Real.sqrt n)
        (fun k => estimate k ω - θ)) ∂P)
      (∫ ω, F (stepPath n (fun _ => c / Real.sqrt n)
        (fun k => ∑ i ∈ Finset.range k, η i ω)) ∂P)
      (∫ ω, F (fun t => c * B ⟨t, t.2.1⟩ ω) ∂Q)
    linarith

end OMA.W3032

open Filter MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_335530.main := OMA.W3032.aux
