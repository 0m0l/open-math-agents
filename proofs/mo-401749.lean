-- mo-401749 (question 4 of the post): proof. For the discrete risk process R_n = u + c n - (V_1 + ... + V_n)
-- with i.i.d. claims that are v_D with probability 1 - q and Pareto(v_P, 1/2) (infinite mean) with
-- probability q, ruin (R_n < 0 for some n >= 1) has probability 1 for every u >= 0 and every c > 0.
-- Idea: the events {V_j > (K (j+1))^2}, K = v_P + u + c + 1, are independent and their probabilities are at
-- least a constant times 1/(j+1), so their sum diverges; by the second Borel-Cantelli lemma infinitely many of them occur almost
-- surely, and since claims are nonnegative, any one of them already forces R_j < 0.
-- Scope: this answers ONE numbered question of the post ("Is it actually true that the infinite-time ruin
-- probability is 1?"). The post's main conjecture about the running average before ruin is not addressed.
-- Prior work: the fact is known. Denisov, Foss, Korshunov, "Tail asymptotics for the supremum of a random
-- walk when the mean is not finite", Queueing Systems 46 (2004) 15-33, arXiv:1303.4715, write for a random
-- walk with steps xi and supremum M: "In the present paper, we consider mainly the case where the xi's have
-- infinite mean. In this case, we should assume E xi^- = infinity, otherwise M = infinity." Here the step
-- is V - c, with positive part of infinite mean and negative part bounded by c, so M = infinity almost
-- surely, which is certain ruin for every u. Kortschak, Loisel and Ribereau, Stoch. Models 31 (2015)
-- 119-152 (HAL hal-00735843), introduction, state it for Poisson arrivals: "When alpha < 1, the ruin
-- probability is always 1 if one uses a constant premium income rate." What is new here is only the
-- machine-checked proof. Expected review verdict: known.
-- Not opened: the four Google Books previews linked in the post.
-- Attribution: computing the Pareto tail exactly and squaring the threshold so that the tail is a multiple
-- of the harmonic series is the route of the proof that was on the site for this problem on 12 December 2026;
-- this file shortens it (no index shift, no measurability of the ruin event, no separate tail lemma).
import OMAStatements.S_mo_401749
open MeasureTheory ProbabilityTheory Filter Set
theorem OMA.solution : type_of% @OMA.S_mo_401749.main := by
  intro Ω m P _ V q vD vP u c hq _ hvD hvP hu hc hV hI hL
  obtain ⟨K, hK⟩ : ∃ K, K = vP + u + c + 1 := ⟨_, rfl⟩
  have g (n : ℕ) : vP + u + c * n + 1 ≤ K * ((n + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith [mul_nonneg hvP.le (n.cast_nonneg (α := ℝ)), mul_nonneg hu (n.cast_nonneg (α := ℝ)),
      n.cast_nonneg (α := ℝ)]
  have r n := (g n).trans (Real.self_le_rpow_of_one_le
    (by linarith [g n, mul_nonneg hc.le (n.cast_nonneg (α := ℝ))]) one_le_two)
  have T {x : ℝ} (h : vP ≤ x) :
      paretoMeasure vP (1 / 2) (Ioi x) = ENNReal.ofReal (vP ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) := by
    have x0 := hvP.trans_le h
    rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi,
      setLIntegral_congr_fun measurableSet_Ioi fun y hy => paretoPDF_of_le (h.trans (le_of_lt hy)),
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) x0).const_mul _)
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => by
          have := x0.trans hy; positivity)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) x0]
    norm_num
    congr 1
    ring
  let A n := V n ⁻¹' Ioi ((K * ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ))
  have hA n : MeasurableSet (A n) := hV n measurableSet_Ioi
  have K0 : 0 < K := by rw [hK]; positivity
  have b0 : 0 < q * vP ^ (1 / 2 : ℝ) / K := by positivity
  have hp n : ENNReal.ofReal (q * vP ^ (1 / 2 : ℝ) / K * ((n + 1 : ℕ) : ℝ)⁻¹) ≤ P (A n) := by
    rw [← Measure.map_apply (hV n) measurableSet_Ioi, hL, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, T (by linarith [r n, mul_nonneg hc.le (n.cast_nonneg (α := ℝ))]),
      smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul hq.le, ← Real.rpow_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_add_self
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  have e (n : ℕ) : 0 ≤ q * vP ^ (1 / 2 : ℝ) / K * ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  have hd : ∑' n, P (A n) = ⊤ := by
    by_contra h
    have s := ENNReal.summable_toReal (ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum hp))
    simp only [ENNReal.toReal_ofReal (e _)] at s
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 ((summable_mul_left_iff b0.ne').1 s))
  have hn : ∀ᵐ ω ∂P, ∀ j, 0 ≤ V j ω := ae_all_iff.2 fun j =>
    (ae_map_iff (hV j).aemeasurable measurableSet_Ici).1 (by
      rw [hL, ae_iff]
      simp [-one_div, show paretoMeasure vP (1 / 2) {a : ℝ | a < 0} = 0 from
        (withDensity_apply _ measurableSet_Iio).trans (lintegral_paretoPDF_of_le hvP.le), hvD.le])
  refine (measure_congr (eventuallyEq_univ.2 ?_)).trans measure_univ
  filter_upwards [(mem_ae_iff_prob_eq_one (.measurableSet_limsup hA)).2 (measure_limsup_eq_one hA
    ((iIndepSet_iff_meas_biInter hA).2 fun s => hI.measure_inter_preimage_eq_mul s
      (sets := fun n => Ioi ((K * ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ))) fun _ _ => measurableSet_Ioi) hd),
    hn] with ω hω h0
  obtain ⟨n, hn, h1⟩ :=
    ((mem_limsup_iff_frequently_mem.1 hω).and_eventually (eventually_ge_atTop 1)).exists
  exact ⟨n, h1, by
    linarith [Finset.single_le_sum (f := fun j => V j ω) (fun j _ => h0 j)
      (Finset.mem_Icc.2 ⟨h1, le_rfl⟩), r n, show _ < V n ω from hn]⟩
