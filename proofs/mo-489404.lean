import OMAStatements.S_mo_489404

open OMA.S_mo_489404
open Set

namespace OMA.P_mo_489404

open Set Filter Topology

noncomputable def s (n : ℕ) : ℝ := (1/4 : ℝ) ^ (n * n)

lemma s_pos (n : ℕ) : 0 < s n := by unfold s; positivity

lemma s_le_one (n : ℕ) : s n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma s_anti {n m : ℕ} (h : n ≤ m) : s m ≤ s n :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul h h)

lemma s_tendsto : Tendsto s atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (s_pos n).le) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self n)

noncomputable def cc (n j : ℕ) : ℝ := (1/2 : ℝ) ^ (n + 1) * s n * (1 - s n) ^ j

lemma cc_nonneg (n j : ℕ) : 0 ≤ cc n j := by
  unfold cc
  have := s_pos n
  have : 0 ≤ 1 - s n := by linarith [s_le_one n]
  positivity

lemma cc_le (n j : ℕ) : cc n j ≤ s n := by
  unfold cc
  have h1 := s_pos n
  have h2 := s_le_one n
  have a : (1/2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have b : (1 - s n) ^ j ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have b0 : 0 ≤ (1 - s n) ^ j := pow_nonneg (by linarith) _
  calc (1/2 : ℝ) ^ (n + 1) * s n * (1 - s n) ^ j ≤ 1 * s n * 1 := by gcongr
    _ = s n := by ring

lemma hasSum_cc (n : ℕ) : HasSum (cc n) ((1/2 : ℝ) ^ (n + 1)) := by
  have h1 := s_pos n
  have h2 := s_le_one n
  have hg := (hasSum_geometric_of_lt_one (r := 1 - s n) (by linarith) (by linarith)).mul_left
    ((1/2 : ℝ) ^ (n + 1) * s n)
  have e : (1/2 : ℝ) ^ (n + 1) = (1/2 : ℝ) ^ (n + 1) * s n * (1 - (1 - s n))⁻¹ := by
    rw [sub_sub_cancel, mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]
  rw [e]
  exact hg

noncomputable def c (k : ℕ) : ℝ := cc (Nat.unpair k).1 (Nat.unpair k).2

lemma c_nonneg (k : ℕ) : 0 ≤ c k := cc_nonneg _ _

lemma c_le_s (k : ℕ) : c k ≤ s (Nat.unpair k).1 := cc_le _ _

lemma summable_unpair_iff (G : ℕ → ℕ → ℝ) :
    Summable (fun k => G (Nat.unpair k).1 (Nat.unpair k).2) ↔
      Summable (fun p : ℕ × ℕ => G p.1 p.2) :=
  Nat.pairEquiv.symm.summable_iff (f := fun p : ℕ × ℕ => G p.1 p.2)

lemma tsum_unpair (G : ℕ → ℕ → ℝ) (hG : Summable (fun p : ℕ × ℕ => G p.1 p.2)) :
    ∑' k, G (Nat.unpair k).1 (Nat.unpair k).2 = ∑' n, ∑' j, G n j := by
  have h := Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ => G p.1 p.2)
  rw [show (∑' k, G (Nat.unpair k).1 (Nat.unpair k).2) = ∑' p : ℕ × ℕ, G p.1 p.2 from h]
  exact hG.tsum_prod' (fun n => hG.prod_factor n)

lemma summable_cc_prod : Summable (fun p : ℕ × ℕ => cc p.1 p.2) := by
  rw [summable_prod_of_nonneg (fun p => cc_nonneg p.1 p.2)]
  refine ⟨fun n => (hasSum_cc n).summable, ?_⟩
  have : (fun n : ℕ => ∑' j, cc n j) = fun n => (1/2 : ℝ) ^ (n + 1) :=
    funext fun n => (hasSum_cc n).tsum_eq
  show Summable (fun n : ℕ => ∑' j, cc n j)
  rw [this]
  exact ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (1/2)).congr (fun n => by ring)

lemma summable_c : Summable c := (summable_unpair_iff cc).2 summable_cc_prod

noncomputable def X (ε : ℕ → Fin 2) (k : ℕ) : ℝ := (ε (Nat.unpair k).1 : ℝ) * c k

lemma digit_bounds (a : Fin 2) : 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ 1 := by
  fin_cases a <;> simp

lemma abs_X_le (ε : ℕ → Fin 2) (k : ℕ) : |X ε k| ≤ c k := by
  unfold X
  obtain ⟨h0, h1⟩ := digit_bounds (ε (Nat.unpair k).1)
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (c_nonneg k)]
  exact mul_le_of_le_one_left (c_nonneg k) h1

lemma abs_X_sub_le (ε ε' : ℕ → Fin 2) (n : ℕ) (h : ∀ m < n, ε m = ε' m) (k : ℕ) :
    |X ε k - X ε' k| ≤ if n ≤ (Nat.unpair k).1 then c k else 0 := by
  unfold X
  split_ifs with hk
  · obtain ⟨a0, a1⟩ := digit_bounds (ε (Nat.unpair k).1)
    obtain ⟨b0, b1⟩ := digit_bounds (ε' (Nat.unpair k).1)
    rw [← sub_mul, abs_mul, abs_of_nonneg (c_nonneg k)]
    have : |(ε (Nat.unpair k).1 : ℝ) - ε' (Nat.unpair k).1| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    exact mul_le_of_le_one_left (c_nonneg k) this
  · simp [h _ (not_le.1 hk)]

lemma memX1 (ε : ℕ → Fin 2) : Memℓp (X ε) 1 := by
  apply memℓp_gen
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact Summable.of_nonneg_of_le (fun k => abs_nonneg _) (abs_X_le ε) summable_c

lemma memX (p : ENNReal) (hp : 1 ≤ p) (ε : ℕ → Fin 2) : Memℓp (X ε) p :=
  (memX1 ε).of_exponent_ge hp

noncomputable def Φ (p : ENNReal) [Fact (1 ≤ p)] (ε : ℕ → Fin 2) : lp (fun _ : ℕ => ℝ) p :=
  ⟨X ε, memX p Fact.out ε⟩

lemma X_injective : Function.Injective X := by
  intro ε ε' h
  funext n
  have h1 := congrFun h (Nat.pair n 0)
  simp only [X, Nat.unpair_pair] at h1
  have hc : 0 < c (Nat.pair n 0) := by
    simp only [c, Nat.unpair_pair, cc, pow_zero, mul_one]
    have := s_pos n
    positivity
  have := mul_right_cancel₀ hc.ne' h1
  exact Fin.ext (by exact_mod_cast this)

lemma Φ_injective (p : ENNReal) [Fact (1 ≤ p)] : Function.Injective (Φ p) := fun ε ε' h =>
  X_injective (congrArg (fun x : lp (fun _ : ℕ => ℝ) p => (x : ℕ → ℝ)) h)

lemma set_eq (p : ENNReal) [Fact (1 ≤ p)] : asSubsetOfLp p (range X) = range (Φ p) := by
  ext x
  simp only [asSubsetOfLp, mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨ε, hε⟩
    exact ⟨ε, lp.ext hε⟩
  · rintro ⟨ε, rfl⟩
    exact ⟨ε, rfl⟩

lemma norm_one_eq (f : lp (fun _ : ℕ => ℝ) 1) : ‖f‖ = ∑' k, |f k| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp

lemma summable_abs_lp1 (f : lp (fun _ : ℕ => ℝ) 1) : Summable fun k => |f k| := by
  have := (lp.memℓp f).summable (by simp : 0 < (1:ENNReal).toReal)
  simpa using this

noncomputable def T (n : ℕ) : ℝ := ∑' k, (if n ≤ (Nat.unpair k).1 then c k else 0)

lemma T_tendsto : Tendsto T atTop (𝓝 0) := by
  unfold T
  have := tendsto_tsum_of_dominated_convergence
    (f := fun n k => if n ≤ (Nat.unpair k).1 then c k else 0) (g := fun _ => (0:ℝ))
    (bound := c) (𝓕 := atTop) summable_c ?_ ?_
  · simpa using this
  · intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (Nat.unpair k).1] with n hn
    simp [not_le.2 hn]
  · exact Eventually.of_forall fun n k => by
      split_ifs <;> simp [abs_of_nonneg (c_nonneg k), c_nonneg k]

lemma dist1_le (ε ε' : ℕ → Fin 2) (n : ℕ) (h : ∀ m < n, ε m = ε' m) :
    dist (Φ 1 ε) (Φ 1 ε') ≤ T n := by
  rw [dist_eq_norm, norm_one_eq, T]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_abs_lp1 _) ?_
  · simp only [lp.coeFn_sub, Pi.sub_apply]
    exact abs_X_sub_le ε ε' n h k
  · exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> simp [c_nonneg k])
      (fun k => by split_ifs <;> simp [c_nonneg k]) summable_c

lemma dist2_le (ε ε' : ℕ → Fin 2) (n : ℕ) (h : ∀ m < n, ε m = ε' m) :
    dist (Φ 2 ε) (Φ 2 ε') ≤ Real.sqrt (s n * ∑' k, c k) := by
  rw [dist_eq_norm]
  apply Real.le_sqrt_of_sq_le
  have h2 : (0:ℝ) < (2:ENNReal).toReal := by simp
  have key := lp.norm_rpow_eq_tsum h2 (Φ 2 ε - Φ 2 ε')
  have hsum := (lp.memℓp (Φ 2 ε - Φ 2 ε')).summable h2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at key hsum
  rw [key, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) hsum (summable_c.mul_left _)
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  show (X ε k - X ε' k) ^ 2 ≤ s n * c k
  have hb := abs_X_sub_le ε ε' n h k
  have hs := s_pos n
  have hc := c_nonneg k
  split_ifs at hb with hk
  · have h3 : c k ≤ s n := (c_le_s k).trans (s_anti hk)
    calc (X ε k - X ε' k) ^ 2 = |X ε k - X ε' k| ^ 2 := (sq_abs _).symm
      _ ≤ c k ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = c k * c k := sq _
      _ ≤ s n * c k := mul_le_mul_of_nonneg_right h3 hc
  · have : |X ε k - X ε' k| = 0 := le_antisymm hb (abs_nonneg _)
    rw [abs_eq_zero] at this
    rw [this, zero_pow two_ne_zero]
    exact mul_nonneg hs.le hc

lemma cont_of_bound {Y : Type*} [PseudoMetricSpace Y] (F : (ℕ → Fin 2) → Y) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hF : ∀ n ε ε', (∀ m < n, ε m = ε' m) → dist (F ε) (F ε') ≤ δ n) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro ε
  rw [Metric.continuousAt_iff']
  intro η hη
  obtain ⟨n, hn⟩ := (hδ.eventually (gt_mem_nhds hη)).exists
  have hm : ∀ m, ∀ᶠ ε' in 𝓝 ε, ε' m = ε m := fun m =>
    (continuous_apply m).continuousAt.eventually_mem ((isOpen_discrete {ε m}).mem_nhds
      (mem_singleton _))
  filter_upwards [(Filter.eventually_all_finset (Finset.range n)).2 (fun m _ => hm m)] with ε' h'
  exact (hF n ε' ε (fun m hm' => h' m (Finset.mem_range.2 hm'))).trans_lt hn

lemma dim_zero {Y : Type*} [MetricSpace Y] (F : (ℕ → Fin 2) → Y) (hc : Continuous F)
    (hi : Function.Injective F) :
    smallInductiveDimension (range F) = ((0 : ℕ∞) : WithBot ℕ∞) := by
  let e : (ℕ → Fin 2) ≃ₜ range F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective F hi) (hc.subtype_mk _)
  haveI : TotallyDisconnectedSpace (range F) := e.totallyDisconnectedSpace
  haveI : CompactSpace (range F) := isCompact_iff_compactSpace.1 (isCompact_range hc)
  refine (smallInductiveDimension_eq 0 ?_ ?_).trans (by simp)
  · exact hasSmallInductiveDimensionLT_one_iff.2 isTopologicalBasis_isClopen
  · rw [hasSmallInductiveDimensionLT_zero_iff, not_isEmpty_iff]
    exact ⟨⟨F (fun _ => 0), mem_range_self _⟩⟩

lemma cont1 : Continuous (Φ 1) :=
  cont_of_bound (Φ 1) T T_tendsto (fun n ε ε' h => dist1_le ε ε' n h)

lemma sqrt_tendsto : Tendsto (fun n => Real.sqrt (s n * ∑' k, c k)) atTop (𝓝 0) := by
  have := (s_tendsto.mul_const (∑' k, c k)).sqrt
  simpa using this

lemma cont2 : Continuous (Φ 2) :=
  cont_of_bound (Φ 2) _ sqrt_tendsto (fun n ε ε' h => dist2_le ε ε' n h)

noncomputable def g (x : lp (fun _ : ℕ => ℝ) 1) : ℝ := ∑' k, x k

lemma g_lip : LipschitzWith 1 g := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hx : Summable fun k => x k := Summable.of_norm (by simpa using summable_abs_lp1 x)
  have hy : Summable fun k => y k := Summable.of_norm (by simpa using summable_abs_lp1 y)
  have hs := summable_abs_lp1 (x - y)
  simp only [lp.coeFn_sub, Pi.sub_apply] at hs
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, norm_one_eq, g, g,
    ← Summable.tsum_sub hx hy]
  simp only [lp.coeFn_sub, Pi.sub_apply]
  simpa [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := fun k => x k - y k) (by simpa [Real.norm_eq_abs] using hs)

lemma g_Φ (ε : ℕ → Fin 2) : g (Φ 1 ε) = Real.ofDigits ε := by
  have hsum : Summable (fun p : ℕ × ℕ => (ε p.1 : ℝ) * cc p.1 p.2) :=
    Summable.of_nonneg_of_le (fun p => mul_nonneg (digit_bounds _).1 (cc_nonneg _ _))
      (fun p => mul_le_of_le_one_left (cc_nonneg _ _) (digit_bounds _).2) summable_cc_prod
  calc g (Φ 1 ε) = ∑' n, ∑' j, (ε n : ℝ) * cc n j :=
        tsum_unpair (fun n j => (ε n : ℝ) * cc n j) hsum
    _ = Real.ofDigits ε := by
        unfold Real.ofDigits
        congr 1
        funext n
        rw [tsum_mul_left, (hasSum_cc n).tsum_eq]
        simp [Real.ofDigitsTerm, one_div, inv_pow]

lemma dimH1 : 1 ≤ dimH (range (Φ 1)) := by
  have hsub : Icc (0:ℝ) 1 ⊆ g '' range (Φ 1) := by
    intro y hy
    obtain ⟨ε, -, hε⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hy
    exact ⟨Φ 1 ε, mem_range_self ε, (g_Φ ε).trans hε⟩
  have hI : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · rw [interior_Icc]
      exact nonempty_Ioo.2 (by norm_num)
  calc (1 : ENNReal) = dimH (Icc (0:ℝ) 1) := hI.symm
    _ ≤ dimH (g '' range (Φ 1)) := dimH_mono hsub
    _ ≤ dimH (range (Φ 1)) := g_lip.dimH_image_le _

lemma key_tendsto (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    Tendsto (fun n : ℕ => (2:ℝ) ^ n * ρ ^ (n * n)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/4) h1
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop N] with n hn
  have a : ρ ^ (n * n) ≤ ρ ^ (N * n) :=
    pow_le_pow_of_le_one h0.le h1.le (Nat.mul_le_mul_right n hn)
  have b : ρ ^ (N * n) ≤ (1/4 : ℝ) ^ n := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0.le _) hN.le n
  calc (2:ℝ) ^ n * ρ ^ (n * n) ≤ 2 ^ n * (1/4 : ℝ) ^ n := by gcongr; exact a.trans b
    _ = (1/2 : ℝ) ^ n := by rw [← mul_pow]; norm_num

lemma dimH2 : dimH (range (Φ 2)) = 0 := by
  borelize ↥(lp (fun _ : ℕ => ℝ) 2)
  set C := ∑' k, c k with hC
  have hC0 : 0 ≤ C := tsum_nonneg c_nonneg
  refine le_antisymm ?_ (by simp)
  apply dimH_le
  intro d hd
  by_contra hpos
  have dne : d ≠ 0 := by
    rintro rfl
    simp at hpos
  have dpos : (0:ℝ) < d := NNReal.coe_pos.2 (pos_iff_ne_zero.2 dne)
  have hr : Tendsto (fun n => ENNReal.ofReal (Real.sqrt (s n * C))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal sqrt_tendsto
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (range (Φ 2)) (l := atTop)
    (fun n => ENNReal.ofReal (Real.sqrt (s n * C))) hr
    (fun n (σ : Fin n → Fin 2) => Φ 2 '' {ε | ∀ i : Fin n, ε i = σ i}) ?_ ?_
  rotate_left
  · refine Eventually.of_forall fun n σ => Metric.ediam_le ?_
    rintro _ ⟨ε, hε, rfl⟩ _ ⟨ε', hε', rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply dist2_le ε ε' n
    intro m hm
    exact (hε ⟨m, hm⟩).trans (hε' ⟨m, hm⟩).symm
  · refine Eventually.of_forall fun n => ?_
    rintro _ ⟨ε, rfl⟩
    exact mem_iUnion.2 ⟨fun i => ε i, ε, fun i => rfl, rfl⟩
  -- the real sequence
  set ρ : ℝ := (1/2 : ℝ) ^ (d : ℝ) with hρ
  have ρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have ρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) dpos
  have hpow : ∀ m : ℕ, ((1/2:ℝ) ^ m) ^ (d:ℝ) = ρ ^ m := fun m => by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsq : ∀ n, Real.sqrt (s n * C) = (1/2:ℝ) ^ (n * n) * Real.sqrt C := fun n => by
    rw [Real.sqrt_mul (s_pos n).le, s, show (1/4:ℝ) = (1/2)^2 by norm_num, ← pow_mul,
      mul_comm 2, pow_mul, Real.sqrt_sq (by positivity)]
  have hw : Tendsto (fun n : ℕ => (2:ℝ) ^ n * (Real.sqrt (s n * C)) ^ (d:ℝ)) atTop (𝓝 0) := by
    have := (key_tendsto ρ ρ0 ρ1).const_mul (Real.sqrt C ^ (d:ℝ))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [hsq, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), hpow]
    ring
  have hv : ∀ n : ℕ, ((2:ENNReal) ^ n) * (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ) =
      ENNReal.ofReal ((2:ℝ) ^ n * (Real.sqrt (s n * C)) ^ (d:ℝ)) := by
    intro n
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) dpos.le,
      ENNReal.ofReal_pow (by norm_num)]
    simp
  have hvT : Tendsto (fun n : ℕ => ((2:ENNReal) ^ n) *
      (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ)) atTop (𝓝 0) := by
    simp_rw [hv]
    simpa using ENNReal.tendsto_ofReal hw
  have hbound : ∀ n : ℕ, (∑ σ : Fin n → Fin 2, Metric.ediam (Φ 2 '' {ε | ∀ i : Fin n, ε i = σ i})
      ^ (d:ℝ)) ≤ ((2:ENNReal) ^ n) * (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ) := by
    intro n
    calc (∑ σ : Fin n → Fin 2, Metric.ediam (Φ 2 '' {ε | ∀ i : Fin n, ε i = σ i}) ^ (d:ℝ))
        ≤ ∑ σ : Fin n → Fin 2, (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ) := by
          refine Finset.sum_le_sum fun σ _ => ENNReal.rpow_le_rpow ?_ dpos.le
          refine Metric.ediam_le ?_
          rintro _ ⟨ε, hε, rfl⟩ _ ⟨ε', hε', rfl⟩
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          apply dist2_le ε ε' n
          intro m hm
          exact (hε ⟨m, hm⟩).trans (hε' ⟨m, hm⟩).symm
      _ = ((2:ENNReal) ^ n) * (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlim : liminf (fun n : ℕ => ∑ σ : Fin n → Fin 2,
      Metric.ediam (Φ 2 '' {ε | ∀ i : Fin n, ε i = σ i}) ^ (d:ℝ)) atTop = 0 := by
    refine le_antisymm ?_ (by simp)
    calc _ ≤ liminf (fun n : ℕ => ((2:ENNReal) ^ n) *
          (ENNReal.ofReal (Real.sqrt (s n * C))) ^ (d:ℝ)) atTop :=
          liminf_le_liminf (Eventually.of_forall hbound)
      _ = 0 := hvT.liminf_eq
  rw [hlim, nonpos_iff_eq_zero] at hle
  rw [hle] at hd
  exact ENNReal.zero_ne_top hd

end OMA.P_mo_489404

theorem OMA.solution : type_of% @OMA.S_mo_489404.main := by
  refine ⟨1, 2, le_rfl, ENNReal.one_ne_top, one_le_two, by norm_num, range OMA.P_mo_489404.X,
    ⟨OMA.P_mo_489404.X (fun _ => 0), mem_range_self _⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨ε, rfl⟩
    exact ⟨OMA.P_mo_489404.memX1 ε, OMA.P_mo_489404.memX 2 one_le_two ε⟩
  · show IsFractal (asSubsetOfLp 1 (range OMA.P_mo_489404.X))
    rw [OMA.P_mo_489404.set_eq, IsFractal,
      OMA.P_mo_489404.dim_zero _ OMA.P_mo_489404.cont1 (OMA.P_mo_489404.Φ_injective 1)]
    simp only [WithBot.map_coe, ENat.toENNReal_zero, ne_eq, WithBot.coe_inj]
    intro h
    have := OMA.P_mo_489404.dimH1
    rw [← h] at this
    exact absurd this (by norm_num)
  · show ¬ IsFractal (asSubsetOfLp 2 (range OMA.P_mo_489404.X))
    rw [OMA.P_mo_489404.set_eq, IsFractal,
      OMA.P_mo_489404.dim_zero _ OMA.P_mo_489404.cont2 (OMA.P_mo_489404.Φ_injective 2),
      OMA.P_mo_489404.dimH2]
    simp
