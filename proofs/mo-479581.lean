-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_479581
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Disproof of MathOverflow 479581

We construct a counterexample sequence `a : ℕ → Set.Ioc (0 : ℝ) 1` whose values decay to `0`
along rapidly growing blocks of sizes `2^(m k)` with constant value `2^(-(m k))` on block `k`.
The resulting Bernoulli product measure `μ` is atomless (`NullSingletonClass μ`), and `0` is a
cluster point of `a`.

Suppose for contradiction that an equivalent product measure `σ` (in fact, any equivalent
probability measure `σ`) is invariant under an ergodic subgroup `H` of the full group of finite
coordinate permutations. Using the Radon-Nikodym derivative `ρ = dμ/dσ` and the explicit Jacobian
of finite coordinate permutations under `μ`, we find a threshold `D` and block index `K₁` and two
positive-measure sets `A₀, A₁` (distinguished by whether block `K₁` has `0` or at least `1`
`true` coordinate) such that `σ (A₀ ∩ φ ⁻¹' A₁) = 0` for every `φ ∈ H`. Maximizing `σ` over
countable unions of `H`-preimages of `A₁` yields a measurable `H`-a.e.-invariant set separating
`A₁` from `A₀`, contradicting `ErgodicSMul H X σ`.
-/

namespace OMA_Disproof_mo_479581

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology

private abbrev X := ℕ → Bool

/-! ### Section 1: Rapidly growing exponents and disjoint blocks -/

private def m : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 2) ^ 4 * m k

private lemma m_pos (k : ℕ) : 0 < m k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold m
    exact Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) ih

private lemma m_le_succ (k : ℕ) : m k ≤ m (k + 1) := by
  change m k ≤ (k + 2) ^ 4 * m k
  exact Nat.le_mul_of_pos_left (m k) (Nat.pow_pos (Nat.succ_pos (k + 1)))

private lemma m_mono : Monotone m :=
  monotone_nat_of_le_succ m_le_succ

private lemma le_m (k : ℕ) : k + 1 ≤ m k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    unfold m
    have h1 : k + 2 ≤ (k + 2) ^ 4 := by
      have : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow 3 (k + 2) (Nat.succ_pos _)
      calc k + 2 = (k + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (k + 2) * (k + 2) ^ 3 := Nat.mul_le_mul_left _ this
        _ = (k + 2) ^ 4 := by ring
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (m_pos k))

private lemma m_gap {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ 3 * m (k - 1) + k ≤ m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  change 2 * (j + 1) ^ 3 * m j + (j + 1) ≤ (j + 2) ^ 4 * m j
  have hm : 1 ≤ m j := m_pos j
  have hpoly : 2 * (j + 1) ^ 3 + (j + 1) ≤ (j + 2) ^ 4 := by
    have hexp : (j + 2) ^ 4 = 2 * (j + 1) ^ 3 + (j + 1) +
        (j ^ 4 + 6 * j ^ 3 + 18 * j ^ 2 + 25 * j + 13) := by ring
    omega
  calc 2 * (j + 1) ^ 3 * m j + (j + 1)
      ≤ 2 * (j + 1) ^ 3 * m j + (j + 1) * m j := by
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hm) _
    _ = (2 * (j + 1) ^ 3 + (j + 1)) * m j := by ring
    _ ≤ (j + 2) ^ 4 * m j := Nat.mul_le_mul_right _ hpoly

private def S : ℕ → ℕ
  | 0 => 0
  | k + 1 => S k + 2 ^ m k

private lemma S_strictMono : StrictMono S :=
  strictMono_nat_of_lt_succ fun k => by
    change S k < S k + 2 ^ m k
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (show 0 < 2 by decide))

private lemma S_mono : Monotone S := S_strictMono.monotone

private lemma le_S (k : ℕ) : k ≤ S k := S_strictMono.id_le k

private def blockFnAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < S (fuel + 1) then blockFnAux fuel n else fuel + 1

private lemma blockFnAux_spec (fuel n : ℕ) (hn : n < S (fuel + 1)) :
    S (blockFnAux fuel n) ≤ n ∧ n < S (blockFnAux fuel n + 1) := by
  induction fuel with
  | zero =>
    exact ⟨Nat.zero_le n, hn⟩
  | succ fuel ih =>
    unfold blockFnAux
    split_ifs with h
    · exact ih h
    · exact ⟨Nat.le_of_not_lt h, hn⟩

private def blockFn (n : ℕ) : ℕ := blockFnAux n n

private lemma blockFn_spec (n : ℕ) :
    S (blockFn n) ≤ n ∧ n < S (blockFn n + 1) :=
  blockFnAux_spec n n (lt_of_lt_of_le (Nat.lt_succ_self n) (le_S (n + 1)))

private lemma blockFn_eq_of_mem {n k : ℕ} (h1 : S k ≤ n) (h2 : n < S (k + 1)) :
    blockFn n = k := by
  obtain ⟨hb1, hb2⟩ := blockFn_spec n
  rcases lt_trichotomy (blockFn n) k with hlt | heq | hgt
  · have : S (blockFn n + 1) ≤ S k := S_mono (Nat.succ_le_of_lt hlt)
    omega
  · exact heq
  · have : S (k + 1) ≤ S (blockFn n) := S_mono (Nat.succ_le_of_lt hgt)
    omega

private lemma blockFn_ge_of_S_le {n K : ℕ} (h : S K ≤ n) : K ≤ blockFn n := by
  by_contra hlt
  push Not at hlt
  have h1 : S (blockFn n + 1) ≤ S K := S_mono (Nat.succ_le_of_lt hlt)
  have h2 : n < S (blockFn n + 1) := (blockFn_spec n).2
  omega

private def blk (k : ℕ) : Finset ℕ := Finset.Ico (S k) (S (k + 1))

private lemma mem_blk_iff {n k : ℕ} : n ∈ blk k ↔ blockFn n = k := by
  simp only [blk, Finset.mem_Ico]
  refine ⟨fun ⟨h1, h2⟩ => blockFn_eq_of_mem h1 h2, fun h => ?_⟩
  subst h
  exact blockFn_spec n

private lemma card_blk (k : ℕ) : (blk k).card = 2 ^ m k := by
  simp only [blk, Nat.card_Ico, S, Nat.add_sub_cancel_left]

private lemma disjoint_blk {j k : ℕ} (h : j ≠ k) : Disjoint (blk j) (blk k) := by
  rw [Finset.disjoint_left]
  intro n hnj hnk
  rw [mem_blk_iff] at hnj hnk
  exact h (hnj.symm.trans hnk)

private lemma range_S_eq_biUnion (K : ℕ) :
    Finset.range (S K) = (Finset.range K).biUnion blk := by
  ext n
  simp only [Finset.mem_range, Finset.mem_biUnion, mem_blk_iff]
  constructor
  · intro hn
    refine ⟨blockFn n, ?_, rfl⟩
    by_contra hge
    push Not at hge
    have h1 : S K ≤ S (blockFn n) := S_mono hge
    have h2 : S (blockFn n) ≤ n := (blockFn_spec n).1
    omega
  · rintro ⟨k, hk, rfl⟩
    exact lt_of_lt_of_le (blockFn_spec n).2 (S_mono (Nat.succ_le_of_lt hk))

/-! ### Section 2: The counterexample sequence and product measure -/

private noncomputable def aVal (n : ℕ) : ℝ := ((2 : ℝ) ^ m (blockFn n))⁻¹

private lemma aVal_pos (n : ℕ) : 0 < aVal n := by
  unfold aVal
  exact inv_pos.mpr (pow_pos (by norm_num) _)

private lemma aVal_le_one (n : ℕ) : aVal n ≤ 1 := by
  unfold aVal
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m (blockFn n) := one_le_pow₀ (by norm_num)
  exact inv_le_one_of_one_le₀ h1

private noncomputable def aSeq (n : ℕ) : Set.Ioc (0 : ℝ) 1 :=
  ⟨aVal n, aVal_pos n, aVal_le_one n⟩

private noncomputable def pSeq (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨aVal n / (1 + aVal n), by
    have ha : 0 ≤ aVal n := (aVal_pos n).le
    have hd : 0 < 1 + aVal n := add_pos_of_pos_of_nonneg zero_lt_one ha
    exact ⟨div_nonneg ha hd.le, (div_le_one hd).2 (le_add_of_nonneg_left zero_le_one)⟩⟩

private noncomputable def μ₀ (n : ℕ) : Measure Bool :=
  bernoulliMeasure true false (pSeq n)

private instance (n : ℕ) : IsProbabilityMeasure (μ₀ n) := by
  unfold μ₀
  infer_instance

private noncomputable def μ : Measure X := Measure.infinitePi μ₀

private instance : IsProbabilityMeasure μ := by
  unfold μ
  infer_instance

private lemma μ₀_true (n : ℕ) :
    μ₀ n {true} = ENNReal.ofReal (aVal n / (1 + aVal n)) := by
  unfold μ₀
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton _) (by simp) (by simp)]
  have hnn : (0 : ℝ) ≤ aVal n / (1 + aVal n) := (pSeq n).2.1
  rw [ENNReal.ofReal_eq_coe_nnreal hnn]
  rfl

private lemma μ₀_false (n : ℕ) :
    μ₀ n {false} = ENNReal.ofReal (1 / (1 + aVal n)) := by
  unfold μ₀
  rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton _) (by simp) (by simp)]
  have ha := aVal_pos n
  have hhd : (1 + aVal n : ℝ) ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one ha.le).ne'
  have hsub : (1 : ℝ) - aVal n / (1 + aVal n) = 1 / (1 + aVal n) := by
    field_simp
    ring
  have hnn : (0 : ℝ) ≤ 1 / (1 + aVal n) := by positivity
  rw [ENNReal.ofReal_eq_coe_nnreal hnn]
  congr 1
  ext
  simpa [pSeq] using hsub

private lemma μ₀_singleton_pos (n : ℕ) (b : Bool) : 0 < μ₀ n {b} := by
  cases b with
  | false =>
    rw [μ₀_false, ENNReal.ofReal_pos]
    have := aVal_pos n
    positivity
  | true =>
    rw [μ₀_true, ENNReal.ofReal_pos]
    have := aVal_pos n
    positivity

private lemma μ₀_singleton_ne_top (n : ℕ) (b : Bool) : μ₀ n {b} ≠ ⊤ :=
  measure_ne_top (μ₀ n) {b}

private lemma μ₀_singleton_le_false (n : ℕ) (b : Bool) :
    μ₀ n {b} ≤ ENNReal.ofReal (1 / (1 + aVal n)) := by
  cases b with
  | false => rw [μ₀_false]
  | true =>
    rw [μ₀_true]
    refine ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (aVal_le_one n)
      (add_pos_of_pos_of_nonneg zero_lt_one (aVal_pos n).le).le

private lemma tendsto_aVal : Tendsto (fun n => (aSeq n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨S K, fun n hn => ?_⟩
  have hbk : K ≤ blockFn n := blockFn_ge_of_S_le hn
  have hmk : K ≤ m (blockFn n) := le_trans hbk (le_trans (Nat.le_succ _) (le_m (blockFn n)))
  have hpos : 0 < aVal n := aVal_pos n
  have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ m (blockFn n) :=
    pow_le_pow_right₀ (by norm_num) hmk
  have hle : aVal n ≤ (1 / 2 : ℝ) ^ K := by
    unfold aVal
    rw [one_div, inv_pow]
    exact inv_anti₀ (pow_pos (by norm_num) _) hpow
  rw [Real.dist_eq, sub_zero]
  change |aVal n| < ε
  rw [abs_of_pos hpos]
  exact lt_of_le_of_lt hle hK

private lemma mapClusterPt_aSeq : MapClusterPt 0 atTop (fun n => (aSeq n : ℝ)) :=
  tendsto_aVal.mapClusterPt

/-! ### Section 3: Elementary real bounds and NullSingletonClass μ -/

private lemma blk_false_prod_le_half (k : ℕ) :
    (1 / (1 + ((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k) ≤ 1 / 2 := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ m k := pow_pos (by norm_num) _
  have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ m k)⁻¹ := inv_nonneg.mpr hMpos.le
  have hbern : (2 : ℝ) ≤ (1 + ((2 : ℝ) ^ m k)⁻¹) ^ (2 ^ m k) := by
    have h1 : 1 + (2 ^ m k : ℕ) * ((2 : ℝ) ^ m k)⁻¹ ≤
        (1 + ((2 : ℝ) ^ m k)⁻¹) ^ (2 ^ m k) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ((2 : ℝ) ^ m k)⁻¹) (2 ^ m k)
    have h2 : ((2 ^ m k : ℕ) : ℝ) * ((2 : ℝ) ^ m k)⁻¹ = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact mul_inv_cancel₀ hMpos.ne'
    linarith
  rw [one_div, inv_pow, one_div]
  exact inv_anti₀ (by norm_num) hbern

private lemma one_third_le_blk_false_prod (k : ℕ) :
    (1 / 3 : ℝ) ≤ (1 / (1 + ((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k) := by
  have hMpos : (0 : ℝ) < (2 : ℝ) ^ m k := pow_pos (by norm_num) _
  have hbase_pos : (0 : ℝ) < 1 + ((2 : ℝ) ^ m k)⁻¹ := by positivity
  have hexp : (1 + ((2 : ℝ) ^ m k)⁻¹) ^ (2 ^ m k) ≤ 3 := by
    have h1 : 1 + ((2 : ℝ) ^ m k)⁻¹ ≤ Real.exp (((2 : ℝ) ^ m k)⁻¹) := by
      linarith [Real.add_one_le_exp (((2 : ℝ) ^ m k)⁻¹)]
    have h2 : (1 + ((2 : ℝ) ^ m k)⁻¹) ^ (2 ^ m k) ≤
        (Real.exp (((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k) :=
      pow_le_pow_left₀ hbase_pos.le h1 _
    have h3 : (Real.exp (((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k) = Real.exp 1 := by
      rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ hMpos.ne']
    have h4 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  rw [one_div, one_div, inv_pow]
  exact inv_anti₀ (pow_pos hbase_pos _) hexp

private lemma prod_blk_false_eq (k : ℕ) :
    ∏ n ∈ blk k, ENNReal.ofReal (1 / (1 + aVal n)) =
      ENNReal.ofReal ((1 / (1 + ((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k)) := by
  have hcongr : ∀ n ∈ blk k,
      ENNReal.ofReal (1 / (1 + aVal n)) = ENNReal.ofReal (1 / (1 + ((2 : ℝ) ^ m k)⁻¹)) := by
    intro n hn
    rw [mem_blk_iff] at hn
    simp [aVal, hn]
  rw [Finset.prod_congr rfl hcongr, Finset.prod_const, card_blk]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma nullSingletonClass_μ : NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  have hle : ∀ K : ℕ, μ {x} ≤ (ENNReal.ofReal (1 / 2)) ^ K := by
    intro K
    have hsub : ({x} : Set X) ⊆ Set.pi (Finset.range (S K) : Set ℕ) (fun n => {x n}) := by
      intro y hy n _
      rw [Set.mem_singleton_iff] at hy ⊢
      rw [hy]
    calc μ {x}
        ≤ μ (Set.pi (Finset.range (S K) : Set ℕ) (fun n => {x n})) := measure_mono hsub
      _ = ∏ n ∈ Finset.range (S K), μ₀ n {x n} :=
          Measure.infinitePi_pi μ₀ (fun _ _ => MeasurableSet.singleton _)
      _ ≤ ∏ n ∈ Finset.range (S K), ENNReal.ofReal (1 / (1 + aVal n)) :=
          Finset.prod_le_prod' (fun n _ => μ₀_singleton_le_false n (x n))
      _ = ∏ k ∈ Finset.range K, ∏ n ∈ blk k, ENNReal.ofReal (1 / (1 + aVal n)) := by
          rw [range_S_eq_biUnion, Finset.prod_biUnion]
          intro j _ k _ hjk
          exact disjoint_blk hjk
      _ ≤ ∏ _k ∈ Finset.range K, ENNReal.ofReal (1 / 2) := by
          refine Finset.prod_le_prod' fun k _ => ?_
          rw [prod_blk_false_eq]
          exact ENNReal.ofReal_le_ofReal (blk_false_prod_le_half k)
      _ = (ENNReal.ofReal (1 / 2)) ^ K := by
          rw [Finset.prod_const, Finset.card_range]
  have htend : Tendsto (fun K : ℕ => (ENNReal.ofReal (1 / 2)) ^ K) atTop (𝓝 0) := by
    refine ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

/-! ### Section 4: Block counts and probabilistic bounds -/

private def N (k : ℕ) (x : X) : ℕ := ((blk k).filter (fun n => x n = true)).card

private lemma N_eq_sum (k : ℕ) (x : X) :
    N k x = ∑ n ∈ blk k, if x n = true then 1 else 0 := by
  unfold N
  rw [Finset.card_filter]

private lemma measurable_N (k : ℕ) : Measurable (N k) := by
  have hfun : N k = fun x => ∑ n ∈ blk k, (fun b : Bool => if b = true then (1 : ℕ) else 0) (x n) := by
    ext x
    exact N_eq_sum k x
  rw [hfun]
  have hbool : Measurable (fun b : Bool => if b = true then (1 : ℕ) else 0) := Measurable.of_discrete
  refine Finset.measurable_sum _ fun n _ => hbool.comp (measurable_pi_apply n)

private lemma lintegral_N_le_one (k : ℕ) : ∫⁻ x, (N k x : ℝ≥0∞) ∂μ ≤ 1 := by
  have hcast : ∀ x : X, (N k x : ℝ≥0∞) =
      ∑ n ∈ blk k, Set.indicator {y : X | y n = true} (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    rw [N_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : x n = true <;> simp [Set.indicator, h]
  have hm : ∀ n : ℕ, MeasurableSet {y : X | y n = true} := fun n => by
    change MeasurableSet ((fun y : X => y n) ⁻¹' {true})
    exact (measurable_pi_apply n) (MeasurableSet.singleton true)
  simp_rw [hcast]
  rw [lintegral_finsetSum (blk k) (fun n _ => measurable_const.indicator (hm n))]
  have hterm : ∀ n ∈ blk k,
      ∫⁻ x, Set.indicator {y : X | y n = true} (fun _ => (1 : ℝ≥0∞)) x ∂μ ≤
        ENNReal.ofReal (((2 : ℝ) ^ m k)⁻¹) := by
    intro n hn
    rw [lintegral_indicator (hm n), setLIntegral_one]
    have heval : μ {y : X | y n = true} = μ₀ n {true} := by
      change μ ((Function.eval n) ⁻¹' {true}) = μ₀ n {true}
      rw [← Measure.map_apply (measurable_pi_apply n) (MeasurableSet.singleton true)]
      unfold μ
      rw [Measure.infinitePi_map_eval]
    rw [heval, μ₀_true]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_blk_iff] at hn
    have ha : aVal n = ((2 : ℝ) ^ m k)⁻¹ := by simp [aVal, hn]
    rw [ha]
    exact div_le_self (inv_nonneg.mpr (pow_nonneg (by norm_num) _))
      (le_add_of_nonneg_right (inv_nonneg.mpr (pow_nonneg (by norm_num) _)))
  calc ∑ n ∈ blk k, ∫⁻ x, Set.indicator {y : X | y n = true} (fun _ => (1 : ℝ≥0∞)) x ∂μ
      ≤ ∑ _n ∈ blk k, ENNReal.ofReal (((2 : ℝ) ^ m k)⁻¹) := Finset.sum_le_sum hterm
    _ = (2 ^ m k : ℕ) * ENNReal.ofReal (((2 : ℝ) ^ m k)⁻¹) := by
        rw [Finset.sum_const, card_blk, nsmul_eq_mul]
    _ = ENNReal.ofReal (((2 ^ m k : ℕ) : ℝ) * ((2 : ℝ) ^ m k)⁻¹) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_pos (by norm_num) _).ne',
          ENNReal.ofReal_one]

private def badBlock (k : ℕ) : Set X := {x | k ^ 3 ≤ ∑ j ∈ Finset.range k, N j x}

private lemma measurableSet_badBlock (k : ℕ) : MeasurableSet (badBlock k) := by
  have hsum : Measurable (fun x : X => ∑ j ∈ Finset.range k, N j x) :=
    Finset.measurable_sum _ fun j _ => measurable_N j
  exact measurableSet_le measurable_const hsum

private lemma μ_badBlock_le {k : ℕ} (hk : 2 ≤ k) :
    μ (badBlock k) ≤ ENNReal.ofReal (1 / ((k - 1 : ℝ)) - 1 / (k : ℝ)) := by
  let f : X → ℝ≥0∞ := fun x => ((∑ j ∈ Finset.range k, N j x : ℕ) : ℝ≥0∞)
  have hf_meas : Measurable f :=
    measurable_from_top.comp (Finset.measurable_sum _ fun j _ => measurable_N j)
  have hf_int : ∫⁻ x, f x ∂μ ≤ (k : ℝ≥0∞) := by
    have hcast : ∀ x, f x = ∑ j ∈ Finset.range k, (N j x : ℝ≥0∞) := fun x => by
      simp [f]
    have hN : ∀ j : ℕ, Measurable (fun x : X => (N j x : ℝ≥0∞)) := fun j =>
      measurable_from_top.comp (measurable_N j)
    simp_rw [hcast]
    rw [lintegral_finsetSum (Finset.range k) (fun j _ => hN j)]
    calc ∑ j ∈ Finset.range k, ∫⁻ x, (N j x : ℝ≥0∞) ∂μ
        ≤ ∑ _j ∈ Finset.range k, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => lintegral_N_le_one j
      _ = (k : ℝ≥0∞) := by simp
  have hmarkov : ((k ^ 3 : ℕ) : ℝ≥0∞) * μ (badBlock k) ≤ ∫⁻ x, f x ∂μ := by
    have hsub : badBlock k ⊆ {x | ((k ^ 3 : ℕ) : ℝ≥0∞) ≤ f x} := by
      intro x hx
      show ((k ^ 3 : ℕ) : ℝ≥0∞) ≤ f x
      exact Nat.cast_le.mpr hx
    exact le_trans (mul_le_mul' le_rfl (measure_mono hsub))
      (mul_meas_ge_le_lintegral₀ hf_meas.aemeasurable _)
  have hmul : ((k ^ 3 : ℕ) : ℝ≥0∞) * μ (badBlock k) ≤ (k : ℝ≥0∞) :=
    le_trans hmarkov hf_int
  have hk3_ne0 : ((k ^ 3 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (pow_ne_zero 3 (by omega))
  have hk3_ne_top : ((k ^ 3 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hdiv : μ (badBlock k) ≤ (k : ℝ≥0∞) / ((k ^ 3 : ℕ) : ℝ≥0∞) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hk3_ne0) (Or.inl hk3_ne_top)]
    rwa [mul_comm]
  refine le_trans hdiv ?_
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hk1_pos : (0 : ℝ) < k - 1 := by linarith
  have hreal : (k : ℝ) / ((k ^ 3 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    rw [Nat.cast_pow]
    have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp
      ring
    rw [hdiff]
    have hfrac : (k : ℝ) / (k : ℝ) ^ 3 = 1 / ((k : ℝ) * (k : ℝ)) := by
      field_simp
    rw [hfrac]
    exact one_div_le_one_div_of_le (mul_pos hk1_pos hk_pos) (by nlinarith)
  calc (k : ℝ≥0∞) / ((k ^ 3 : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal ((k : ℝ) / ((k ^ 3 : ℕ) : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
        ENNReal.ofReal_le_ofReal hreal

private lemma μ_iUnion_badBlock_le {K : ℕ} (hK : 2 ≤ K) :
    μ (⋃ k : ℕ, badBlock (K + k)) ≤ ENNReal.ofReal (1 / ((K : ℝ) - 1)) := by
  refine le_trans (measure_iUnion_le _) ?_
  refine le_trans (ENNReal.tsum_le_tsum fun i => μ_badBlock_le (by omega : 2 ≤ K + i)) ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun M => ?_
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hnonneg : ∀ i : ℕ, 0 ≤ 1 / (((K + i : ℕ) : ℝ) - 1) - 1 / ((K + i : ℕ) : ℝ) := by
    intro i
    have h1 : (0 : ℝ) < ((K + i : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K + i : ℕ) := by exact_mod_cast (show 2 ≤ K + i by omega)
      linarith
    have h2 : ((K + i : ℕ) : ℝ) - 1 ≤ ((K + i : ℕ) : ℝ) := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htelesc :
      ∑ i ∈ Finset.range M, (1 / (((K + i : ℕ) : ℝ) - 1) - 1 / ((K + i : ℕ) : ℝ)) =
        1 / ((K : ℝ) - 1) - 1 / ((K : ℝ) - 1 + M) := by
    have hcongr : ∀ i ∈ Finset.range M,
        1 / (((K + i : ℕ) : ℝ) - 1) - 1 / ((K + i : ℕ) : ℝ) =
          1 / ((K : ℝ) - 1 + i) - 1 / ((K : ℝ) - 1 + ((i + 1 : ℕ) : ℝ)) := by
      intro i _
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_sub' (fun i => 1 / ((K : ℝ) - 1 + i)) M]
    simp
  rw [htelesc]
  have : 0 ≤ 1 / ((K : ℝ) - 1 + M) := by positivity
  linarith

private lemma set_N_eq_zero (k : ℕ) :
    {x : X | N k x = 0} = Set.pi (blk k : Set ℕ) (fun _ => {false}) := by
  ext x
  simp only [Set.mem_ofPred_eq, N, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro h n hn
    cases hx : x n with
    | false => rfl
    | true => exact False.elim (h hn hx)
  · intro h n hn hx
    have := h n hn
    rw [hx] at this
    exact Bool.noConfusion this

private lemma μ_N_eq_zero (k : ℕ) :
    μ {x : X | N k x = 0} = ENNReal.ofReal ((1 / (1 + ((2 : ℝ) ^ m k)⁻¹)) ^ (2 ^ m k)) := by
  rw [set_N_eq_zero]
  unfold μ
  rw [Measure.infinitePi_pi μ₀ (fun _ _ => MeasurableSet.singleton _)]
  simp_rw [μ₀_false]
  exact prod_blk_false_eq k

private lemma one_third_le_μ_N_eq_zero (k : ℕ) :
    ENNReal.ofReal (1 / 3) ≤ μ {x : X | N k x = 0} := by
  rw [μ_N_eq_zero]
  exact ENNReal.ofReal_le_ofReal (one_third_le_blk_false_prod k)

private lemma one_half_le_μ_N_pos (k : ℕ) :
    ENNReal.ofReal (1 / 2) ≤ μ {x : X | 1 ≤ N k x} := by
  have hcompl : {x : X | 1 ≤ N k x} = {x : X | N k x = 0}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  have hm0 : MeasurableSet {x : X | N k x = 0} :=
    (measurable_N k) (MeasurableSet.singleton 0)
  rw [hcompl, measure_compl hm0 (measure_ne_top μ _), measure_univ]
  have hle : μ {x : X | N k x = 0} ≤ ENNReal.ofReal (1 / 2) := by
    rw [μ_N_eq_zero]
    exact ENNReal.ofReal_le_ofReal (blk_false_prod_le_half k)
  have hsub : 1 - ENNReal.ofReal (1 / 2) ≤ 1 - μ {x : X | N k x = 0} :=
    tsub_le_tsub_left hle 1
  refine le_trans ?_ hsub
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

/-! ### Section 5: Finite coordinate permutations and their Jacobian -/

private def Tπ (π : Equiv.Perm ℕ) (x : X) : X := fun n => x (π n)

private lemma measurable_Tπ (π : Equiv.Perm ℕ) : Measurable (Tπ π) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (π n)

private lemma Tπ_symm_comp (π : Equiv.Perm ℕ) (x : X) : Tπ π.symm (Tπ π x) = x := by
  ext n
  simp [Tπ]

private lemma Tπ_comp_symm (π : Equiv.Perm ℕ) (x : X) : Tπ π (Tπ π.symm x) = x := by
  ext n
  simp [Tπ]

private lemma Tπ_image_eq_preimage (π : Equiv.Perm ℕ) (B : Set X) :
    Tπ π '' B = Tπ π.symm ⁻¹' B := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Tπ_symm_comp]
  · intro hy
    exact ⟨Tπ π.symm y, hy, Tπ_comp_symm π y⟩

private noncomputable def J (Kmax : ℕ) (π : Equiv.Perm ℕ) (x : X) : ℝ≥0∞ :=
  ∏ n ∈ Finset.range (S Kmax), (μ₀ (π.symm n) {x n} / μ₀ n {x n})

private lemma measurable_J (Kmax : ℕ) (π : Equiv.Perm ℕ) : Measurable (J Kmax π) := by
  unfold J
  refine Finset.measurable_prod _ fun n _ => ?_
  have h1 : Measurable (fun b : Bool => μ₀ (π.symm n) {b} / μ₀ n {b}) := Measurable.of_discrete
  exact h1.comp (measurable_pi_apply n)

private lemma μ_map_Tπ_symm (π : Equiv.Perm ℕ) :
    μ.map (Tπ π.symm) = Measure.infinitePi (fun n => μ₀ (π.symm n)) := by
  refine Measure.eq_infinitePi (fun n => μ₀ (π.symm n)) fun s t ht => ?_
  rw [Measure.map_apply (measurable_Tπ π.symm) (MeasurableSet.pi s.countable_toSet fun _ _ => ht _)]
  have hpre : Tπ π.symm ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.image π.symm : Finset ℕ) : Set ℕ) (fun j => t (π j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, Tπ]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (π.symm i) ⟨i, hi, rfl⟩
  rw [hpre]
  unfold μ
  rw [Measure.infinitePi_pi μ₀ (fun _ _ => ht _),
    Finset.prod_image (fun _ _ _ _ h => π.symm.injective h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma single_coord_lintegral (n : ℕ) (π : Equiv.Perm ℕ) (s F : Finset ℕ)
    (t : ℕ → Set Bool) (hF : ∀ k, k ∉ F → π.symm k = k) :
    ∑ b : Bool,
      ((if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) b else 1) *
       (if n ∈ F then μ₀ (π.symm n) {b} / μ₀ n {b} else 1)) * μ₀ n {b} =
    if n ∈ s then μ₀ (π.symm n) (t n) else 1 := by
  classical
  have hmul_div : ∀ b : Bool,
      (if n ∈ F then μ₀ (π.symm n) {b} / μ₀ n {b} else 1) * μ₀ n {b} = μ₀ (π.symm n) {b} := by
    intro b
    split_ifs with hnF
    · exact ENNReal.div_mul_cancel (μ₀_singleton_pos n b).ne' (μ₀_singleton_ne_top n b)
    · rw [one_mul, hF n hnF]
  have hre : ∀ b : Bool,
      ((if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) b else 1) *
       (if n ∈ F then μ₀ (π.symm n) {b} / μ₀ n {b} else 1)) * μ₀ n {b} =
      (if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) b else 1) * μ₀ (π.symm n) {b} := by
    intro b
    rw [mul_assoc, hmul_div b]
  simp_rw [hre]
  split_ifs with hns
  · have hbool : ∀ b : Bool,
        Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) b * μ₀ (π.symm n) {b} =
        if b ∈ t n then μ₀ (π.symm n) {b} else 0 := by
      intro b
      by_cases hb : b ∈ t n <;> simp [Set.indicator, hb]
    simp_rw [hbool]
    have hsplit : t n = (if true ∈ t n then {true} else ∅) ∪ (if false ∈ t n then {false} else ∅) := by
      ext b
      cases b <;> by_cases ht : true ∈ t n <;> by_cases hf : false ∈ t n <;> simp [ht, hf]
    have hdisj : Disjoint (if true ∈ t n then ({true} : Set Bool) else ∅)
        (if false ∈ t n then ({false} : Set Bool) else ∅) := by
      split_ifs <;> simp
    rw [Fintype.sum_bool]
    conv_rhs => rw [hsplit]
    rw [measure_union hdisj (by split_ifs <;> simp)]
    split_ifs <;> simp
  · simp_rw [one_mul]
    rw [Fintype.sum_bool]
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext b; cases b <;> simp
    rw [← measure_union (by simp) (MeasurableSet.singleton false), huniv, measure_univ]

private lemma μ_withDensity_J (Kmax : ℕ) (π : Equiv.Perm ℕ)
    (hsupp : ∀ n, π n ≠ n → n < S Kmax) :
    μ.withDensity (J Kmax π) = Measure.infinitePi (fun n => μ₀ (π.symm n)) := by
  let F : Finset ℕ := Finset.range (S Kmax)
  have hF_symm : ∀ k, k ∉ F → π.symm k = k := by
    intro k hk
    by_contra hne
    have h1 : π (π.symm k) ≠ π.symm k := by
      rw [Equiv.apply_symm_apply]
      exact Ne.symm hne
    have h2 : π.symm k < S Kmax := hsupp (π.symm k) h1
    have h3 : π k ≠ k := by
      intro hpk
      have hsk : π.symm k = k := by simpa using congrArg π.symm hpk.symm
      exact hne hsk
    have h4 : k < S Kmax := hsupp k h3
    exact hk (Finset.mem_range.mpr h4)
  refine Measure.eq_infinitePi (fun n => μ₀ (π.symm n)) fun s t ht => ?_
  have hms : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun _ _ => ht _
  rw [withDensity_apply _ hms, ← lintegral_indicator hms]
  let U : Finset ℕ := s ∪ F
  let factor : ℕ → Bool → ℝ≥0∞ := fun n b =>
    (if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) b else 1) *
    (if n ∈ F then μ₀ (π.symm n) {b} / μ₀ n {b} else 1)
  have hind : ∀ x : X,
      Set.indicator (Set.pi (s : Set ℕ) t) (J Kmax π) x =
        ∏ i : U, factor i.1 (U.restrict x i) := by
    intro x
    have hprod_split : (∏ i : U, factor i.1 (U.restrict x i)) =
        (∏ n ∈ U, if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) (x n) else 1) *
        (∏ n ∈ U, if n ∈ F then μ₀ (π.symm n) {x n} / μ₀ n {x n} else 1) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort U]
      rfl
    rw [hprod_split]
    have hpart1 : (∏ n ∈ U, if n ∈ s then Set.indicator (t n) (fun _ => (1 : ℝ≥0∞)) (x n) else 1) =
        Set.indicator (Set.pi (s : Set ℕ) t) (fun _ => (1 : ℝ≥0∞)) x := by
      rw [← Finset.prod_filter]
      have hfilt : U.filter (· ∈ s) = s := by
        ext n; simp [U]
      rw [hfilt]
      by_cases hx : x ∈ Set.pi (s : Set ℕ) t
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_eq_one fun n hn => ?_
        rw [Set.indicator_of_mem (hx n hn)]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hx
        obtain ⟨n, hn, hxn⟩ := hx
        exact Finset.prod_eq_zero hn (Set.indicator_of_notMem hxn _)
    have hpart2 : (∏ n ∈ U, if n ∈ F then μ₀ (π.symm n) {x n} / μ₀ n {x n} else 1) =
        J Kmax π x := by
      rw [← Finset.prod_filter]
      have hfilt : U.filter (· ∈ F) = F := by
        ext n; simp [U]
      rw [hfilt]
      rfl
    rw [hpart1, hpart2]
    by_cases hx : x ∈ Set.pi (s : Set ℕ) t <;> simp [Set.indicator, hx]
  simp_rw [hind]
  unfold μ
  rw [lintegral_restrict_infinitePi μ₀ (f := fun y : (i : U) → Bool => ∏ i : U, factor i.1 (y i))
    Measurable.of_discrete]
  rw [lintegral_fintype]
  have hpi_sing : ∀ y : (i : U) → Bool,
      (∏ i : U, factor i.1 (y i)) * Measure.pi (fun i : U => μ₀ i.1) {y} =
        ∏ i : U, (factor i.1 (y i) * μ₀ i.1 {y i}) := by
    intro y
    rw [Measure.pi_singleton, ← Finset.prod_mul_distrib]
  simp_rw [hpi_sing]
  rw [← Fintype.prod_sum (fun (i : U) (b : Bool) => factor i.1 b * μ₀ i.1 {b})]
  have hcoord : ∀ i : U,
      ∑ b : Bool, factor i.1 b * μ₀ i.1 {b} =
        if i.1 ∈ s then μ₀ (π.symm i.1) (t i.1) else 1 := fun i =>
    single_coord_lintegral i.1 π s F t hF_symm
  simp_rw [hcoord]
  rw [Finset.prod_coe_sort U (fun n => if n ∈ s then μ₀ (π.symm n) (t n) else 1),
    ← Finset.prod_filter]
  have hfilt : U.filter (· ∈ s) = s := by
    ext n; simp [U]
  rw [hfilt]

private lemma μ_Tπ_image (Kmax : ℕ) (π : Equiv.Perm ℕ)
    (hsupp : ∀ n, π n ≠ n → n < S Kmax) {B : Set X} (hB : MeasurableSet B) :
    μ (Tπ π '' B) = ∫⁻ x in B, J Kmax π x ∂μ := by
  have heq : μ.map (Tπ π.symm) = μ.withDensity (J Kmax π) :=
    (μ_map_Tπ_symm π).trans (μ_withDensity_J Kmax π hsupp).symm
  have happ : (μ.map (Tπ π.symm)) B = (μ.withDensity (J Kmax π)) B := by rw [heq]
  rw [Measure.map_apply (measurable_Tπ π.symm) hB, ← Tπ_image_eq_preimage,
    withDensity_apply _ hB] at happ
  exact happ

/-! ### Section 6: Evaluating the Jacobian via block counts -/

private lemma ratio_on_blk {k n : ℕ} (hn : n ∈ blk k) (b1 b2 : Bool) :
    μ₀ n {b2} / μ₀ n {b1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((m k : ℤ) * ((if b1 = true then (1 : ℤ) else 0) -
        (if b2 = true then (1 : ℤ) else 0)))) := by
  rw [mem_blk_iff] at hn
  have ha : aVal n = ((2 : ℝ) ^ m k)⁻¹ := by simp [aVal, hn]
  have hd : (0 : ℝ) < 1 + aVal n := add_pos_of_pos_of_nonneg zero_lt_one (aVal_pos n).le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m k := pow_pos (by norm_num) _
  cases b1 <;> cases b2
  · simp [ENNReal.div_self (μ₀_singleton_pos n false).ne' (μ₀_singleton_ne_top n false)]
  · rw [μ₀_true, μ₀_false, ← ENNReal.ofReal_div_of_pos (div_pos zero_lt_one hd)]
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, mul_neg, mul_one, zpow_neg, zpow_natCast]
    rw [div_div_div_cancel_right₀ hd.ne', div_one, ha]
  · rw [μ₀_false, μ₀_true, ← ENNReal.ofReal_div_of_pos (div_pos (aVal_pos n) hd)]
    congr 1
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, mul_one, zpow_natCast]
    rw [div_div_div_cancel_right₀ hd.ne', ha, one_div, inv_inv]
  · simp [ENNReal.div_self (μ₀_singleton_pos n true).ne' (μ₀_singleton_ne_top n true)]

private lemma ennreal_prod_div {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ≥0∞)
    (hg0 : ∀ i ∈ s, g i ≠ 0) (hgt : ∀ i ∈ s, g i ≠ ⊤) :
    ∏ i ∈ s, (f i / g i) = (∏ i ∈ s, f i) / (∏ i ∈ s, g i) := by
  have hinv : ∀ t : Finset ι, (∀ i ∈ t, g i ≠ 0) → (∀ i ∈ t, g i ≠ ⊤) →
      ∏ i ∈ t, (g i)⁻¹ = (∏ i ∈ t, g i)⁻¹ := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _ _
      simp
    | @insert a t ha ih =>
      intro ht0 htt
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => htt i (Finset.mem_insert_of_mem hi)),
        ENNReal.mul_inv (Or.inl (ht0 a (Finset.mem_insert_self a t)))
          (Or.inl (htt a (Finset.mem_insert_self a t)))]
  simp_rw [div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, hinv s hg0 hgt]

private lemma two_zpow_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (2 : ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2 : ℝ) ^ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]

private lemma J_eq_two_zpow (Kmax : ℕ) (π : Equiv.Perm ℕ)
    (hsupp : ∀ n, π n ≠ n → n < S Kmax) (x : X) :
    J Kmax π x = ENNReal.ofReal
      ((2 : ℝ) ^ (∑ k ∈ Finset.range Kmax,
        (m k : ℤ) * ((N k x : ℤ) - (N k (Tπ π x) : ℤ)))) := by
  let F : Finset ℕ := Finset.range (S Kmax)
  have hπF : ∀ n, n ∈ F ↔ π n ∈ F := by
    intro n
    simp only [F, Finset.mem_range]
    constructor
    · intro hn
      by_cases heq : π n = n
      · rwa [heq]
      · have hne2 : π (π n) ≠ π n := fun h => heq (π.injective h)
        exact hsupp (π n) hne2
    · intro hπn
      by_cases heq : π n = n
      · rwa [← heq]
      · exact hsupp n heq
  have hprod_div : J Kmax π x =
      (∏ n ∈ F, μ₀ (π.symm n) {x n}) / (∏ n ∈ F, μ₀ n {x n}) := by
    unfold J
    exact ennreal_prod_div F (fun n => μ₀ (π.symm n) {x n}) (fun n => μ₀ n {x n})
      (fun n _ => (μ₀_singleton_pos n (x n)).ne')
      (fun n _ => μ₀_singleton_ne_top n (x n))
  have hnum : (∏ n ∈ F, μ₀ (π.symm n) {x n}) = ∏ n ∈ F, μ₀ n {Tπ π x n} := by
    refine Finset.prod_bij (fun n _ => π.symm n) ?_ ?_ ?_ ?_
    · intro n hn
      have h1 : π (π.symm n) ∈ F := by simpa using hn
      exact (hπF (π.symm n)).mpr h1
    · intro n1 _ n2 _ h
      exact π.symm.injective h
    · intro b hb
      exact ⟨π b, (hπF b).mp hb, by simp⟩
    · intro n _
      simp [Tπ]
  rw [hprod_div, hnum,
    ← ennreal_prod_div F (fun n => μ₀ n {Tπ π x n}) (fun n => μ₀ n {x n})
      (fun n _ => (μ₀_singleton_pos n (x n)).ne')
      (fun n _ => μ₀_singleton_ne_top n (x n))]
  rw [show F = (Finset.range Kmax).biUnion blk from range_S_eq_biUnion Kmax,
    Finset.prod_biUnion (fun j _ k _ hjk => disjoint_blk hjk)]
  have hblk : ∀ k ∈ Finset.range Kmax,
      (∏ n ∈ blk k, μ₀ n {Tπ π x n} / μ₀ n {x n}) =
        ENNReal.ofReal ((2 : ℝ) ^ ((m k : ℤ) * ((N k x : ℤ) - (N k (Tπ π x) : ℤ)))) := by
    intro k _
    have hterm : ∀ n ∈ blk k,
        μ₀ n {Tπ π x n} / μ₀ n {x n} =
          ENNReal.ofReal ((2 : ℝ) ^ ((m k : ℤ) * ((if x n = true then (1 : ℤ) else 0) -
            (if Tπ π x n = true then (1 : ℤ) else 0)))) :=
      fun n hn => ratio_on_blk hn (x n) (Tπ π x n)
    rw [Finset.prod_congr rfl hterm,
      ← ENNReal.ofReal_prod_of_nonneg (fun n _ => (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le)]
    congr 1
    rw [← two_zpow_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have hc : ∀ z : X, (∑ n ∈ blk k, if z n = true then (1 : ℤ) else 0) = (N k z : ℤ) := by
      intro z
      rw [N_eq_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hc x, hc (Tπ π x)]
  rw [Finset.prod_congr rfl hblk,
    ← ENNReal.ofReal_prod_of_nonneg (fun k _ => (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le),
    ← two_zpow_sum]

/-! ### Section 7: Exponent separation and zero-intersection lemma -/

private lemma abs_exponent_ge {Kmax K1 D : ℕ} {x y : X}
    (hK1_ge : 2 * D + 2 ≤ K1)
    (hK1_lt : K1 < Kmax)
    (hx_bd : ∀ k, K1 ≤ k → ∑ j ∈ Finset.range k, N j x < k ^ 3)
    (hy_bd : ∀ k, K1 ≤ k → ∑ j ∈ Finset.range k, N j y < k ^ 3)
    (hdiff : N K1 x ≠ N K1 y) :
    ((2 * D + 1 : ℕ) : ℤ) ≤
      |∑ k ∈ Finset.range Kmax, (m k : ℤ) * ((N k x : ℤ) - (N k y : ℤ))| := by
  let Sdiff : Finset ℕ := (Finset.range Kmax).filter (fun k => K1 ≤ k ∧ N k x ≠ N k y)
  have hK1_mem : K1 ∈ Sdiff := by
    simp only [Sdiff, Finset.mem_filter, Finset.mem_range]
    exact ⟨hK1_lt, le_rfl, hdiff⟩
  let K : ℕ := Sdiff.max' ⟨K1, hK1_mem⟩
  have hK_mem : K ∈ Sdiff := Finset.max'_mem Sdiff ⟨K1, hK1_mem⟩
  simp only [Sdiff, Finset.mem_filter, Finset.mem_range] at hK_mem
  obtain ⟨hK_lt, hK1_le_K, hNK_ne⟩ := hK_mem
  have hK_top : ∀ k, K < k → k < Kmax → N k x = N k y := by
    intro k hKk hkmax
    by_contra hne
    have hmem : k ∈ Sdiff := by
      simp only [Sdiff, Finset.mem_filter, Finset.mem_range]
      exact ⟨hkmax, le_trans hK1_le_K (le_of_lt hKk), hne⟩
    have hle : k ≤ K := Finset.le_max' Sdiff k hmem
    omega
  have hsum_cut :
      (∑ k ∈ Finset.range Kmax, (m k : ℤ) * ((N k x : ℤ) - (N k y : ℤ))) =
      (∑ k ∈ Finset.range (K + 1), (m k : ℤ) * ((N k x : ℤ) - (N k y : ℤ))) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hK_lt)) ?_
    intro k hk hkn
    simp only [Finset.mem_range] at hk hkn
    have hKk : K < k := by omega
    rw [hK_top k hKk hk, sub_self, mul_zero]
  rw [hsum_cut, Finset.sum_range_succ]
  set tail : ℤ := ∑ k ∈ Finset.range K, (m k : ℤ) * ((N k x : ℤ) - (N k y : ℤ))
  set lead : ℤ := (m K : ℤ) * ((N K x : ℤ) - (N K y : ℤ))
  have hK_pos : 1 ≤ K := by omega
  have hlead_abs : (m K : ℤ) ≤ |lead| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    have hdiff_ge : (1 : ℤ) ≤ |(N K x : ℤ) - (N K y : ℤ)| := by
      have hne : (N K x : ℤ) - (N K y : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hNK_ne)
      exact Int.one_le_abs hne
    calc (m K : ℤ) = (m K : ℤ) * 1 := (mul_one _).symm
      _ ≤ (m K : ℤ) * |(N K x : ℤ) - (N K y : ℤ)| :=
        mul_le_mul_of_nonneg_left hdiff_ge (Int.natCast_nonneg _)
  have htail_abs : |tail| ≤ (2 * K ^ 3 * m (K - 1) : ℕ) := by
    calc |tail|
        ≤ ∑ k ∈ Finset.range K, |(m k : ℤ) * ((N k x : ℤ) - (N k y : ℤ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (m (K - 1) : ℤ) * ((N k x : ℤ) + (N k y : ℤ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          have hmk : (m k : ℤ) ≤ (m (K - 1) : ℤ) := by
            exact_mod_cast m_mono (by omega : k ≤ K - 1)
          have habs : |(N k x : ℤ) - (N k y : ℤ)| ≤ (N k x : ℤ) + (N k y : ℤ) := by
            have hx0 : (0 : ℤ) ≤ N k x := Int.natCast_nonneg _
            have hy0 : (0 : ℤ) ≤ N k y := Int.natCast_nonneg _
            rw [abs_le]
            constructor <;> linarith
          exact mul_le_mul hmk habs (abs_nonneg _) (Int.natCast_nonneg _)
      _ = (m (K - 1) : ℤ) * ((∑ k ∈ Finset.range K, (N k x : ℤ)) +
            (∑ k ∈ Finset.range K, (N k y : ℤ))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (m (K - 1) : ℤ) * (((K ^ 3 : ℕ) : ℤ) + ((K ^ 3 : ℕ) : ℤ)) := by
          have hxK : ∑ k ∈ Finset.range K, (N k x : ℤ) ≤ ((K ^ 3 : ℕ) : ℤ) := by
            have := le_of_lt (hx_bd K hK1_le_K)
            exact_mod_cast this
          have hyK : ∑ k ∈ Finset.range K, (N k y : ℤ) ≤ ((K ^ 3 : ℕ) : ℤ) := by
            have := le_of_lt (hy_bd K hK1_le_K)
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_left (add_le_add hxK hyK) (Int.natCast_nonneg _)
      _ = ((2 * K ^ 3 * m (K - 1) : ℕ) : ℤ) := by
          push_cast
          ring
  have htri : |lead| - |tail| ≤ |tail + lead| := by
    have h1 := abs_sub_abs_le_abs_sub lead (-tail)
    simp only [abs_neg, sub_neg_eq_add] at h1
    rwa [add_comm] at h1
  have hgap : ((2 * K ^ 3 * m (K - 1) + K : ℕ) : ℤ) ≤ (m K : ℤ) := by
    exact_mod_cast m_gap hK_pos
  have hK_ge : ((2 * D + 1 : ℕ) : ℤ) ≤ (K : ℤ) := by
    have : 2 * D + 1 ≤ K := by omega
    exact_mod_cast this
  push_cast at htail_abs hK_ge hgap ⊢
  linarith

private lemma countable_finSupport_perms :
    ({π : Equiv.Perm ℕ | {n | π n ≠ n}.Finite}).Countable := by
  let Sfin := {π : Equiv.Perm ℕ | {n | π n ≠ n}.Finite}
  let f : Sfin → Finset (ℕ × ℕ) := fun π =>
    (π.2.toFinset).image (fun n => (n, π.1 n))
  have hf : Function.Injective f := by
    rintro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    apply Subtype.ext
    ext n
    by_cases hn1 : π₁ n = n
    · by_cases hn2 : π₂ n = n
      · rw [hn1, hn2]
      · have hmem2 : (n, π₂ n) ∈ f ⟨π₂, h₂⟩ := by
          simp only [f, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨n, hn2, rfl⟩
        rw [← heq] at hmem2
        simp only [f, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem2
        obtain ⟨k, hk, hpair⟩ := hmem2
        have hkn : k = n := (Prod.mk.inj hpair).1
        subst hkn
        exact False.elim (hk hn1)
    · have hmem1 : (n, π₁ n) ∈ f ⟨π₁, h₁⟩ := by
        simp only [f, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨n, hn1, rfl⟩
      rw [heq] at hmem1
      simp only [f, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem1
      obtain ⟨k, _, hpair⟩ := hmem1
      have hkn : k = n := (Prod.mk.inj hpair).1
      subst hkn
      exact (Prod.mk.inj hpair).2.symm
  exact Set.countable_coe_iff.mp (hf.countable)

/-! ### Section 8: Ergodic contradiction for arbitrary (possibly uncountable) subgroups -/

private lemma ergodic_contradiction
    (σ : Measure X) [IsProbabilityMeasure σ]
    (H : Subgroup (Equiv.Perm X))
    (hMeas : ∀ φ ∈ H, Measurable φ)
    (hErg : ErgodicSMul H X σ)
    {A₀ A₁ : Set X} (hm₁ : MeasurableSet A₁)
    (hA₀ : 0 < σ A₀) (hA₁ : 0 < σ A₁)
    (hdisj : ∀ φ ∈ H, σ (A₀ ∩ φ ⁻¹' A₁) = 0) : False := by
  let family : Set ℝ≥0∞ := {r | ∃ g : ℕ → H, r = σ (⋃ n, (g n).1 ⁻¹' A₁)}
  let M : ℝ≥0∞ := sSup family
  have hM_le_one : M ≤ 1 := by
    refine sSup_le ?_
    rintro r ⟨g, rfl⟩
    exact prob_le_one
  have hM_ne_top : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hM_le_one
  have hA₁_mem : σ A₁ ∈ family := by
    refine ⟨fun _ => 1, ?_⟩
    simp [Set.iUnion_const]
  have hM_pos : 0 < M := lt_of_lt_of_le hA₁ (le_sSup hA₁_mem)
  have hex : ∀ k : ℕ, ∃ g : ℕ → H, M - ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
      σ (⋃ n, (g n).1 ⁻¹' A₁) := by
    intro k
    have hlt : M - ENNReal.ofReal (1 / ((k : ℝ) + 1)) < M := by
      refine ENNReal.sub_lt_self hM_ne_top hM_pos.ne' ?_
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      positivity
    obtain ⟨r, hr, hlt'⟩ := lt_sSup_iff.mp hlt
    obtain ⟨g, rfl⟩ := hr
    exact ⟨g, hlt'.le⟩
  choose g hg using hex
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let G : ℕ → H := fun n => g (e n).1 (e n).2
  let U : Set X := ⋃ n, (G n).1 ⁻¹' A₁
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun n => (hMeas _ (G n).2) hm₁
  have hU_eq : U = ⋃ k, ⋃ m, (g k m).1 ⁻¹' A₁ := by
    ext x
    simp only [U, G, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨(e n).1, (e n).2, hn⟩
    · rintro ⟨k, m, hkm⟩
      refine ⟨e.symm (k, m), ?_⟩
      simpa using hkm
  have hU_le_M : σ U ≤ M := le_sSup ⟨G, rfl⟩
  have hM_le_U : M ≤ σ U := by
    have hbound : ∀ k : ℕ, M - ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ σ U := by
      intro k
      refine le_trans (hg k) (measure_mono ?_)
      rw [hU_eq]
      exact Set.subset_iUnion (fun j => ⋃ m, (g j m).1 ⁻¹' A₁) k
    have htend : Tendsto (fun k : ℕ => M - ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 M) := by
      have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl hM_ne_top)
    exact le_of_tendsto htend (Eventually.of_forall hbound)
  have hU_eq_M : σ U = M := le_antisymm hU_le_M hM_le_U
  have hU_inv : ∀ h : H, (fun x => h • x) ⁻¹' U =ᵐ[σ] U := by
    intro h
    let V : Set X := U ∪ (fun x => h • x) ⁻¹' U
    have hV_mem : σ V ∈ family := by
      let G' : ℕ → H := fun n => if n % 2 = 0 then G (n / 2) else G (n / 2) * h
      refine ⟨G', ?_⟩
      congr 1
      ext x
      simp only [V, U, Set.mem_union, Set.mem_preimage, Set.mem_iUnion]
      have hsmul : ∀ (a : H) (y : X), a • y = a.1 y := fun _ _ => rfl
      constructor
      · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
        · refine ⟨2 * n, ?_⟩
          have h1 : 2 * n % 2 = 0 := by omega
          have h2 : 2 * n / 2 = n := by omega
          simpa [G', h1, h2] using hn
        · refine ⟨2 * n + 1, ?_⟩
          have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
          have h2 : (2 * n + 1) / 2 = n := by omega
          simpa [G', h1, h2, Subgroup.coe_mul, hsmul] using hn
      · rintro ⟨n, hn⟩
        by_cases hev : n % 2 = 0
        · left
          exact ⟨n / 2, by simpa [G', hev] using hn⟩
        · right
          exact ⟨n / 2, by simpa [G', hev, Subgroup.coe_mul, hsmul] using hn⟩
    have hV_le : σ V ≤ σ U := hU_eq_M.symm ▸ le_sSup hV_mem
    have hV_eq : σ V = σ U := le_antisymm hV_le (measure_mono Set.subset_union_left)
    have hpre_meas : MeasurableSet ((fun x => h • x) ⁻¹' U) := (hMeas h.1 h.2) hU_meas
    have hpre_eq : σ ((fun x => h • x) ⁻¹' U) = σ U :=
      hErg.toSMulInvariantMeasure.measure_preimage_smul h hU_meas
    have hdiff1 : σ (((fun x => h • x) ⁻¹' U) \ U) = 0 := by
      have heq : ((fun x => h • x) ⁻¹' U) \ U = V \ U := by
        ext x; simp [V]
      rw [heq, measure_sdiff Set.subset_union_left hU_meas.nullMeasurableSet (measure_ne_top σ U),
        hV_eq, tsub_self]
    have hdiff2 : σ (U \ ((fun x => h • x) ⁻¹' U)) = 0 := by
      have heq : U \ ((fun x => h • x) ⁻¹' U) = V \ ((fun x => h • x) ⁻¹' U) := by
        ext x; simp [V]
      rw [heq, measure_sdiff Set.subset_union_right hpre_meas.nullMeasurableSet
        (measure_ne_top σ _), hV_eq, hpre_eq, tsub_self]
    rw [ae_eq_set]
    exact ⟨hdiff1, hdiff2⟩
  have hconst := hErg.aeconst_of_forall_preimage_smul_ae_eq hU_meas hU_inv
  rcases eventuallyConst_set'.mp hconst with h0 | h1
  · have hU0 : σ U = 0 := by simpa [ae_eq_empty] using h0
    have : (0 : ℝ≥0∞) < 0 := by
      calc (0 : ℝ≥0∞) < M := hM_pos
        _ = σ U := hU_eq_M.symm
        _ = 0 := hU0
    exact lt_irrefl 0 this
  · have hUc0 : σ Uᶜ = 0 := by simpa [ae_eq_univ] using h1
    have hA0U : σ (A₀ ∩ U) = 0 := by
      have hunion : A₀ ∩ U = ⋃ n, (A₀ ∩ (G n).1 ⁻¹' A₁) := Set.inter_iUnion _ _
      rw [hunion]
      exact measure_iUnion_null fun n => hdisj (G n).1 (G n).2
    have hA0_le : σ A₀ ≤ σ (A₀ ∩ U) + σ Uᶜ := by
      have hsub : A₀ ⊆ (A₀ ∩ U) ∪ Uᶜ := fun x hx => by
        by_cases hxU : x ∈ U
        · exact Or.inl ⟨hx, hxU⟩
        · exact Or.inr hxU
      exact le_trans (measure_mono hsub) (measure_union_le _ _)
    rw [hA0U, hUc0, add_zero] at hA0_le
    exact not_lt_of_ge hA0_le hA₀

/-! ### Section 9: Main disproof assembly -/

private lemma main_disproof_aux
    (σ : Measure X) [IsProbabilityMeasure σ]
    (hμσ : μ ≪ σ) (hσμ : σ ≪ μ)
    (H : Subgroup (Equiv.Perm X))
    (hH : ∀ φ ∈ H, Measurable φ ∧
      ∀ x : X, ∃ π : Equiv.Perm ℕ, {n | π n ≠ n}.Finite ∧ ∀ n, φ x n = x (π n))
    (hErg : ErgodicSMul H X σ) : False := by
  let ρ : X → ℝ≥0∞ := μ.rnDeriv σ
  have hρ_meas : Measurable ρ := Measure.measurable_rnDeriv μ σ
  have hwith : σ.withDensity ρ = μ := Measure.withDensity_rnDeriv_eq μ σ hμσ
  have hρ_lt_top : ∀ᵐ x ∂σ, ρ x < ⊤ := Measure.rnDeriv_lt_top μ σ
  have hρ_pos_σ : ∀ᵐ x ∂σ, 0 < ρ x := by
    have hmeas0 : MeasurableSet {x | ρ x = 0} := hρ_meas (MeasurableSet.singleton 0)
    have hzero : μ {x | ρ x = 0} = 0 := by
      rw [← hwith, withDensity_apply _ hmeas0]
      have : ∀ x ∈ {x | ρ x = 0}, ρ x = 0 := fun _ hx => hx
      rw [setLIntegral_congr_fun hmeas0 this, lintegral_zero]
    have hzero_σ : σ {x | ρ x = 0} = 0 := hσμ hzero
    rw [ae_iff]
    convert hzero_σ using 2
    ext x
    simp [pos_iff_ne_zero]
  have hρ_bounds_μ : ∀ᵐ x ∂μ, 0 < ρ x ∧ ρ x < ⊤ :=
    hμσ.ae_le (hρ_pos_σ.and hρ_lt_top)
  let G : ℕ → Set X := fun D =>
    {x | ENNReal.ofReal (((2 : ℝ) ^ D)⁻¹) ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal ((2 : ℝ) ^ D)}
  have hG_mono : Monotone G := by
    intro D₁ D₂ hle x ⟨h1, h2⟩
    have hpow : (2 : ℝ) ^ D₁ ≤ (2 : ℝ) ^ D₂ := pow_le_pow_right₀ (by norm_num) hle
    refine ⟨le_trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos (by norm_num) _) hpow)) h1,
      le_trans h2 (ENNReal.ofReal_le_ofReal hpow)⟩
  have hG_meas : ∀ D, MeasurableSet (G D) := fun D =>
    (measurableSet_le measurable_const hρ_meas).inter (measurableSet_le hρ_meas measurable_const)
  have hG_iUnion : μ (⋃ D, G D) = 1 := by
    have hsub : {x | 0 < ρ x ∧ ρ x < ⊤} ⊆ ⋃ D, G D := by
      intro x ⟨hpos, htop⟩
      rw [Set.mem_iUnion]
      have hrpos : 0 < (ρ x).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
      obtain ⟨D₁, hD₁⟩ := exists_pow_lt_of_lt_one hrpos (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨D₂, hD₂⟩ := exists_nat_gt (ρ x).toReal
      let D := max D₁ D₂
      refine ⟨D, ?_, ?_⟩
      · have h1 : ((2 : ℝ) ^ D)⁻¹ ≤ (ρ x).toReal := by
          have h1a : ((2 : ℝ) ^ D)⁻¹ ≤ ((2 : ℝ) ^ D₁)⁻¹ :=
            inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
          have h1b : ((2 : ℝ) ^ D₁)⁻¹ = (1 / 2 : ℝ) ^ D₁ := by rw [one_div, inv_pow]
          linarith
        rw [← ENNReal.ofReal_toReal htop.ne]
        exact ENNReal.ofReal_le_ofReal h1
      · have h2 : (ρ x).toReal ≤ (2 : ℝ) ^ D := by
          have h2a : (D₂ : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right D₁ D₂
          have h2b : (D : ℝ) ≤ (2 : ℝ) ^ D := by
            exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
          linarith
        rw [← ENNReal.ofReal_toReal htop.ne]
        exact ENNReal.ofReal_le_ofReal h2
    have hcompl_zero : μ (⋃ D, G D)ᶜ = 0 := by
      refine measure_mono_null (Set.compl_subset_compl.mpr hsub) ?_
      change μ {x | ¬ (0 < ρ x ∧ ρ x < ⊤)} = 0
      exact ae_iff.mp hρ_bounds_μ
    rw [← measure_univ (μ := μ)]
    have := measure_add_measure_compl (MeasurableSet.iUnion hG_meas) (μ := μ)
    rw [hcompl_zero, add_zero] at this
    exact this
  have htend_G : Tendsto (fun D => μ (G D)) atTop (𝓝 1) := by
    rw [← hG_iUnion]
    exact tendsto_measure_iUnion_atTop hG_mono
  have hlt1 : ENNReal.ofReal (19 / 20) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨D, hGD⟩ : ∃ D, ENNReal.ofReal (19 / 20) < μ (G D) := by
    have hev : ∀ᶠ D in atTop, ENNReal.ofReal (19 / 20) < μ (G D) :=
      (tendsto_order.mp htend_G).1 _ hlt1
    exact hev.exists
  let K1 : ℕ := max 21 (2 * D + 2)
  have hK1_ge21 : 21 ≤ K1 := le_max_left _ _
  have hK1_geD : 2 * D + 2 ≤ K1 := le_max_right _ _
  let badTail : Set X := ⋃ k : ℕ, badBlock (K1 + k)
  have hbadTail_meas : MeasurableSet badTail :=
    MeasurableSet.iUnion fun k => measurableSet_badBlock (K1 + k)
  have hbadTail_le : μ badTail ≤ ENNReal.ofReal (1 / 20) := by
    refine le_trans (μ_iUnion_badBlock_le (by omega : 2 ≤ K1)) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have : (21 : ℝ) ≤ K1 := by exact_mod_cast hK1_ge21
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let G' : Set X := G D \ badTail
  have hG'_meas : MeasurableSet G' := (hG_meas D).diff hbadTail_meas
  have hG'_compl : μ G'ᶜ ≤ ENNReal.ofReal (1 / 10) := by
    have hsub : G'ᶜ ⊆ (G D)ᶜ ∪ badTail := by
      intro x hx
      simp only [G', Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hx
      by_cases hxG : x ∈ G D
      · exact Or.inr (hx hxG)
      · exact Or.inl hxG
    have hGDc : μ (G D)ᶜ ≤ ENNReal.ofReal (1 / 20) := by
      rw [measure_compl (hG_meas D) (measure_ne_top μ _), measure_univ]
      have hsub' : 1 - μ (G D) ≤ 1 - ENNReal.ofReal (19 / 20) := tsub_le_tsub_left hGD.le 1
      refine le_trans hsub' ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    calc μ G'ᶜ ≤ μ ((G D)ᶜ ∪ badTail) := measure_mono hsub
      _ ≤ μ (G D)ᶜ + μ badTail := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 20) + ENNReal.ofReal (1 / 20) := add_le_add hGDc hbadTail_le
      _ = ENNReal.ofReal (1 / 10) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  let A₀ : Set X := G' ∩ {x | N K1 x = 0}
  let A₁ : Set X := G' ∩ {x | 1 ≤ N K1 x}
  have hmA₀ : MeasurableSet A₀ := hG'_meas.inter ((measurable_N K1) (MeasurableSet.singleton 0))
  have hmA₁ : MeasurableSet A₁ := hG'_meas.inter (measurableSet_le measurable_const (measurable_N K1))
  have hμA₀ : 0 < μ A₀ := by
    have hsplit : μ {x | N K1 x = 0} ≤ μ A₀ + μ G'ᶜ := by
      have hsub : {x | N K1 x = 0} ⊆ A₀ ∪ G'ᶜ := fun x hx => by
        by_cases hxG : x ∈ G'
        · exact Or.inl ⟨hxG, hx⟩
        · exact Or.inr hxG
      exact le_trans (measure_mono hsub) (measure_union_le _ _)
    by_contra h0
    have hA00 : μ A₀ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hA00, zero_add] at hsplit
    have hbad : ENNReal.ofReal (1 / 3) ≤ ENNReal.ofReal (1 / 10) :=
      le_trans (one_third_le_μ_N_eq_zero K1) (le_trans hsplit hG'_compl)
    have : (1 / 3 : ℝ) ≤ 1 / 10 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hbad
    norm_num at this
  have hμA₁ : 0 < μ A₁ := by
    have hsplit : μ {x | 1 ≤ N K1 x} ≤ μ A₁ + μ G'ᶜ := by
      have hsub : {x | 1 ≤ N K1 x} ⊆ A₁ ∪ G'ᶜ := fun x hx => by
        by_cases hxG : x ∈ G'
        · exact Or.inl ⟨hxG, hx⟩
        · exact Or.inr hxG
      exact le_trans (measure_mono hsub) (measure_union_le _ _)
    by_contra h0
    have hA10 : μ A₁ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hA10, zero_add] at hsplit
    have hbad : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 10) :=
      le_trans (one_half_le_μ_N_pos K1) (le_trans hsplit hG'_compl)
    have : (1 / 2 : ℝ) ≤ 1 / 10 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hbad
    norm_num at this
  have hσA₀ : 0 < σ A₀ := by
    by_contra h0
    exact hμA₀.ne' (hμσ (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
  have hσA₁ : 0 < σ A₁ := by
    by_contra h0
    exact hμA₁.ne' (hμσ (nonpos_iff_eq_zero.mp (not_lt.mp h0)))
  have hdisj : ∀ φ ∈ H, σ (A₀ ∩ φ ⁻¹' A₁) = 0 := by
    intro φ hφ
    have hφ_meas : Measurable φ := (hH φ hφ).1
    have hφ_symm_meas : Measurable φ.symm := (hH φ⁻¹ (H.inv_mem hφ)).1
    have hφ_pres : MeasurePreserving φ σ σ := by
      refine ⟨hφ_meas, ?_⟩
      ext s hs
      rw [Measure.map_apply hφ_meas hs]
      exact hErg.toSMulInvariantMeasure.measure_preimage_smul ⟨φ, hφ⟩ hs
    let E : Equiv.Perm ℕ → Set X := fun π => {x | φ x = Tπ π x}
    have hE_meas : ∀ π, MeasurableSet (E π) := by
      intro π
      have heq : E π = ⋂ n : ℕ, (({x | φ x n = true} ∩ {x | x (π n) = true}) ∪
          ({x | φ x n = false} ∩ {x | x (π n) = false})) := by
        ext x
        simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
          funext_iff, Tπ]
        refine forall_congr' fun n => ?_
        cases φ x n <;> cases x (π n) <;> simp
      rw [heq]
      refine MeasurableSet.iInter fun n => ?_
      have hm1 : ∀ b, MeasurableSet {x : X | φ x n = b} := fun b =>
        ((measurable_pi_apply n).comp hφ_meas) (MeasurableSet.singleton b)
      have hm2 : ∀ b, MeasurableSet {x : X | x (π n) = b} := fun b => by
        change MeasurableSet ((fun x : X => x (π n)) ⁻¹' {b})
        exact (measurable_pi_apply (π n)) (MeasurableSet.singleton b)
      exact ((hm1 true).inter (hm2 true)).union ((hm1 false).inter (hm2 false))
    have hcover : A₀ ∩ φ ⁻¹' A₁ ⊆
        ⋃ π ∈ {π : Equiv.Perm ℕ | {n | π n ≠ n}.Finite}, (E π ∩ (A₀ ∩ φ ⁻¹' A₁)) := by
      intro x hx
      obtain ⟨π, hπfin, hπeq⟩ := (hH φ hφ).2 x
      rw [Set.mem_iUnion₂]
      refine ⟨π, hπfin, ?_, hx⟩
      ext n
      exact hπeq n
    refine measure_mono_null hcover ?_
    rw [measure_biUnion_null_iff countable_finSupport_perms]
    intro π hπfin
    let Kmax : ℕ := max (K1 + 1) (hπfin.toFinset.sup id + 1)
    have hK1_lt : K1 < Kmax := Nat.lt_of_succ_le (le_max_left _ _)
    have hsupp : ∀ n, π n ≠ n → n < S Kmax := by
      intro n hn
      have h1 : n ≤ hπfin.toFinset.sup id :=
        Finset.le_sup (f := id) (hπfin.mem_toFinset.mpr hn)
      have h2 : n < Kmax := lt_of_le_of_lt h1 (Nat.lt_of_succ_le (le_max_right _ _))
      exact lt_of_lt_of_le h2 (le_S Kmax)
    let B : Set X := E π ∩ (A₀ ∩ φ ⁻¹' A₁)
    have hB_meas : MeasurableSet B := (hE_meas π).inter (hmA₀.inter (hφ_meas hmA₁))
    have hlint_eq : ∀ {W : Set X}, MeasurableSet W → W ⊆ B →
        ∫⁻ x in W, ρ (φ x) ∂σ = ∫⁻ x in W, J Kmax π x * ρ x ∂σ := by
      intro W hW hWB
      have himg_eq : φ '' W = Tπ π '' W := by
        ext y
        simp only [Set.mem_image]
        refine exists_congr fun x => and_congr_right fun hxW => ?_
        rw [(hWB hxW).1]
      have hW_img_meas : MeasurableSet (φ '' W) := by
        have : φ '' W = φ.symm ⁻¹' W := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨x, hx, hxy⟩ => by simpa [← hxy] using hx, fun hy => ⟨φ.symm y, hy, by simp⟩⟩
        rw [this]
        exact hφ_symm_meas hW
      have hlhs : μ (φ '' W) = ∫⁻ x in W, ρ (φ x) ∂σ := by
        rw [← hwith, withDensity_apply _ hW_img_meas]
        have hpre : φ ⁻¹' (φ '' W) = W := Set.preimage_image_eq W φ.injective
        rw [← hφ_pres.setLIntegral_comp_preimage hW_img_meas hρ_meas, hpre]
      have hrhs : μ (φ '' W) = ∫⁻ x in W, J Kmax π x * ρ x ∂σ := by
        rw [himg_eq, μ_Tπ_image Kmax π hsupp hW, ← hwith,
          setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_meas (measurable_J Kmax π) hW]
        refine setLIntegral_congr_fun hW fun x _ => mul_comm _ _
      exact hlhs.symm.trans hrhs
    let C : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ D)
    let Cinv : ℝ≥0∞ := ENNReal.ofReal (((2 : ℝ) ^ D)⁻¹)
    let Bpos : Set X := B ∩ {x | ENNReal.ofReal ((2 : ℝ) ^ (2 * D + 1)) ≤ J Kmax π x}
    let Bneg : Set X := B ∩ {x | J Kmax π x ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * D + 1))⁻¹)}
    have hBpos_meas : MeasurableSet Bpos :=
      hB_meas.inter (measurableSet_le measurable_const (measurable_J Kmax π))
    have hBneg_meas : MeasurableSet Bneg :=
      hB_meas.inter (measurableSet_le (measurable_J Kmax π) measurable_const)
    have hB_cover : B ⊆ Bpos ∪ Bneg := by
      intro x hxB
      have hxE : φ x = Tπ π x := hxB.1
      have hxA0 : x ∈ A₀ := hxB.2.1
      have hyA1 : Tπ π x ∈ A₁ := hxE ▸ hxB.2.2
      have hx_bd : ∀ k, K1 ≤ k → ∑ j ∈ Finset.range k, N j x < k ^ 3 := by
        intro k hk
        have hnot : x ∉ badTail := hxA0.1.2
        have hnotk : x ∉ badBlock k := by
          intro hmem
          apply hnot
          rw [Set.mem_iUnion]
          exact ⟨k - K1, by simpa [Nat.add_sub_of_le hk] using hmem⟩
        exact Nat.lt_of_not_le hnotk
      have hy_bd : ∀ k, K1 ≤ k → ∑ j ∈ Finset.range k, N j (Tπ π x) < k ^ 3 := by
        intro k hk
        have hnot : Tπ π x ∉ badTail := hyA1.1.2
        have hnotk : Tπ π x ∉ badBlock k := by
          intro hmem
          apply hnot
          rw [Set.mem_iUnion]
          exact ⟨k - K1, by simpa [Nat.add_sub_of_le hk] using hmem⟩
        exact Nat.lt_of_not_le hnotk
      have hdiff : N K1 x ≠ N K1 (Tπ π x) := by
        have h0 : N K1 x = 0 := hxA0.2
        have h1 : 1 ≤ N K1 (Tπ π x) := hyA1.2
        omega
      set e : ℤ := ∑ k ∈ Finset.range Kmax, (m k : ℤ) * ((N k x : ℤ) - (N k (Tπ π x) : ℤ))
      have habs : ((2 * D + 1 : ℕ) : ℤ) ≤ |e| :=
        abs_exponent_ge hK1_geD hK1_lt hx_bd hy_bd hdiff
      have hJx : J Kmax π x = ENNReal.ofReal ((2 : ℝ) ^ e) := J_eq_two_zpow Kmax π hsupp x
      rcases le_or_gt 0 e with he0 | he0
      · left
        refine ⟨hxB, ?_⟩
        change ENNReal.ofReal ((2 : ℝ) ^ (2 * D + 1)) ≤ J Kmax π x
        rw [hJx]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_nonneg he0] at habs
        calc ((2 : ℝ) ^ (2 * D + 1)) = (2 : ℝ) ^ ((2 * D + 1 : ℕ) : ℤ) := by rw [zpow_natCast]
          _ ≤ (2 : ℝ) ^ e := zpow_le_zpow_right₀ (by norm_num) habs
      · right
        refine ⟨hxB, ?_⟩
        change J Kmax π x ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * D + 1))⁻¹)
        rw [hJx]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_of_neg he0] at habs
        have hle_neg : e ≤ -((2 * D + 1 : ℕ) : ℤ) := by linarith
        calc (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (-((2 * D + 1 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) hle_neg
          _ = ((2 : ℝ) ^ (2 * D + 1))⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hBpos_zero : σ Bpos = 0 := by
      have heq := hlint_eq hBpos_meas Set.inter_subset_left
      have hlhs_le : ∫⁻ x in Bpos, ρ (φ x) ∂σ ≤ C * σ Bpos := by
        calc ∫⁻ x in Bpos, ρ (φ x) ∂σ
            ≤ ∫⁻ _ in Bpos, C ∂σ :=
              setLIntegral_mono' hBpos_meas fun x hx => hx.1.2.2.1.1.2
          _ = C * σ Bpos := by rw [setLIntegral_const]
      have hrhs_ge : (2 * C) * σ Bpos ≤ ∫⁻ x in Bpos, J Kmax π x * ρ x ∂σ := by
        have hmul_const : (2 * C) = ENNReal.ofReal ((2 : ℝ) ^ (2 * D + 1)) * Cinv := by
          simp only [C, Cinv]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          have h2 : (2 : ℝ) ^ (2 * D + 1) = 2 * ((2 : ℝ) ^ D * (2 : ℝ) ^ D) := by
            rw [pow_succ, two_mul, pow_add]
            ring
          rw [h2, mul_assoc, mul_inv_cancel_right₀ (pow_pos (by norm_num) _).ne']
        calc (2 * C) * σ Bpos
            = ∫⁻ _ in Bpos, (2 * C) ∂σ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in Bpos, J Kmax π x * ρ x ∂σ := by
              refine setLIntegral_mono' hBpos_meas fun x hx => ?_
              rw [hmul_const]
              exact mul_le_mul' hx.2 hx.1.2.1.1.1.1
      have hineq : (2 * C) * σ Bpos ≤ C * σ Bpos := le_trans hrhs_ge (heq.symm ▸ hlhs_le)
      have hC_pos : C ≠ 0 := by
        simp only [C, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity
      have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
      have hσ_top : σ Bpos ≠ ⊤ := measure_ne_top σ Bpos
      by_contra hne0
      have hmul_pos : 0 < C * σ Bpos := ENNReal.mul_pos hC_pos hne0
      have hmul_top : C * σ Bpos ≠ ⊤ := ENNReal.mul_ne_top hC_top hσ_top
      have hstrict : C * σ Bpos < (2 * C) * σ Bpos := by
        rw [mul_assoc]
        have := ENNReal.mul_lt_mul_right hmul_pos.ne' hmul_top (show (1 : ℝ≥0∞) < 2 by norm_num)
        simpa [mul_comm] using this
      exact not_lt_of_ge hineq hstrict
    have hBneg_zero : σ Bneg = 0 := by
      have heq := hlint_eq hBneg_meas Set.inter_subset_left
      have hlhs_ge : Cinv * σ Bneg ≤ ∫⁻ x in Bneg, ρ (φ x) ∂σ := by
        calc Cinv * σ Bneg
            = ∫⁻ _ in Bneg, Cinv ∂σ := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in Bneg, ρ (φ x) ∂σ := by
              refine setLIntegral_mono' hBneg_meas fun x hx => hx.1.2.2.1.1.1
      have hrhs_le : ∫⁻ x in Bneg, J Kmax π x * ρ x ∂σ ≤ (Cinv / 2) * σ Bneg := by
        have hmul_const : ENNReal.ofReal (((2 : ℝ) ^ (2 * D + 1))⁻¹) * C = Cinv / 2 := by
          simp only [C, Cinv]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_div_of_pos (by norm_num)]
          congr 1
          have h2 : (2 : ℝ) ^ (2 * D + 1) = 2 * ((2 : ℝ) ^ D * (2 : ℝ) ^ D) := by
            rw [pow_succ, two_mul, pow_add]
            ring
          rw [h2]
          field_simp
        calc ∫⁻ x in Bneg, J Kmax π x * ρ x ∂σ
            ≤ ∫⁻ _ in Bneg, (Cinv / 2) ∂σ := by
              refine setLIntegral_mono' hBneg_meas fun x hx => ?_
              rw [← hmul_const]
              exact mul_le_mul' hx.2 hx.1.2.1.1.1.2
          _ = (Cinv / 2) * σ Bneg := setLIntegral_const _ _
      have hineq : Cinv * σ Bneg ≤ (Cinv / 2) * σ Bneg := le_trans hlhs_ge (heq ▸ hrhs_le)
      have hCi_pos : Cinv ≠ 0 := by
        simp only [Cinv, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        positivity
      have hCi_top : Cinv ≠ ⊤ := ENNReal.ofReal_ne_top
      have hσ_top : σ Bneg ≠ ⊤ := measure_ne_top σ Bneg
      by_contra hne0
      have h2_mul : (2 : ℝ≥0∞) * (Cinv / 2 * σ Bneg) = Cinv * σ Bneg := by
        rw [← mul_assoc, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      have hhalf_pos : 0 < Cinv / 2 * σ Bneg :=
        ENNReal.mul_pos (ENNReal.div_ne_zero.mpr ⟨hCi_pos, by norm_num⟩) hne0
      have hhalf_top : Cinv / 2 * σ Bneg ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.div_ne_top hCi_top (by norm_num)) hσ_top
      have hstrict : (Cinv / 2) * σ Bneg < Cinv * σ Bneg := by
        rw [← h2_mul]
        have := ENNReal.mul_lt_mul_right hhalf_pos.ne' hhalf_top (show (1 : ℝ≥0∞) < 2 by norm_num)
        simpa [mul_comm] using this
      exact not_lt_of_ge hineq hstrict
    have hB0 : σ B ≤ σ Bpos + σ Bneg := le_trans (measure_mono hB_cover) (measure_union_le _ _)
    rw [hBpos_zero, hBneg_zero, add_zero] at hB0
    exact le_antisymm hB0 bot_le
  exact ergodic_contradiction σ H (fun φ hφ => (hH φ hφ).1) hErg hmA₁ hσA₀ hσA₁ hdisj

end OMA_Disproof_mo_479581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479581.main) := by
  intro hmain
  obtain ⟨q, H, hμσ, hσμ, hH, hErg⟩ :=
    hmain OMA_Disproof_mo_479581.aSeq OMA_Disproof_mo_479581.mapClusterPt_aSeq
      OMA_Disproof_mo_479581.nullSingletonClass_μ
  exact OMA_Disproof_mo_479581.main_disproof_aux
    (MeasureTheory.Measure.infinitePi (fun n => ProbabilityTheory.bernoulliMeasure true false (q n)))
    hμσ hσμ H hH hErg
