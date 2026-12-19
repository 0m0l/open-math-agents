import OMAStatements.S_mo_186349
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory

private lemma vitali_hausdorff_zero
    (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (s : ℝ) (hs : 0 < s)
    (hcov : ∃ c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
        ∃ μ : Measure X,
          μ Set.univ < ENNReal.ofReal ε ∧
          ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
            ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.closedBall x r)) :
    μH[s] E = 0 := by
  rcases hcov with ⟨c, hc_pos, hcov⟩
  have hediam_cb : ∀ (x : X) (ρ : ℝ),
      Metric.ediam (Metric.closedBall x ρ) ≤ ENNReal.ofReal (2 * ρ) := fun x ρ => by
    refine Metric.ediam_le fun y hy z hz => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    calc dist y z ≤ dist y x + dist z x := dist_triangle_right y z x
      _ ≤ ρ + ρ := add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp hz)
      _ = 2 * ρ := by ring
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      μH[s] E ≤ ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal ε := by
    intro ε hε
    let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by positivity
    have hstep : ∀ n : ℕ, ∃ (u : Set E) (r : E → ℝ) (μ : Measure X),
        u.Countable ∧
        μ Set.univ < ENNReal.ofReal ε ∧
        (∀ a : E, 0 < r a ∧ r a < δ n ∧
          ENNReal.ofReal (c * (r a) ^ s) ≤ μ (Metric.closedBall a.1 (r a))) ∧
        u.PairwiseDisjoint (fun a : E => Metric.closedBall a.1 (r a)) ∧
        (∀ a : E, ∃ b ∈ u, Metric.closedBall a.1 (r a) ⊆ Metric.closedBall b.1 (4 * r b)) := by
      intro n
      obtain ⟨μ, hμ_lt, hμ_balls⟩ := hcov ε hε (δ n) (hδ_pos n)
      choose r hr_pos hr_lt hr_le using fun a : E => hμ_balls a.1 a.2
      obtain ⟨u, -, hu_disj, hu_cov⟩ :=
        Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
          (Set.univ : Set E) (fun a : E => a.1) r (δ n)
          (fun a _ => le_of_lt (hr_lt a)) 4 (by norm_num)
      have hu_open_disj : u.PairwiseDisjoint (fun a : E => Metric.ball a.1 (r a)) :=
        fun a ha b hb hne =>
          (hu_disj ha hb hne).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
      have hu_cnt : u.Countable :=
        hu_open_disj.countable_of_isOpen (fun a _ => Metric.isOpen_ball)
          (fun a _ => Metric.nonempty_ball.mpr (hr_pos a))
      exact ⟨u, r, μ, hu_cnt, hμ_lt, fun a => ⟨hr_pos a, hr_lt a, hr_le a⟩, hu_disj,
        fun a => hu_cov a (Set.mem_univ a)⟩
    choose u r μ hu_cnt hμ_lt hr_prop hu_disj hu_cov using hstep
    have : ∀ n : ℕ, Countable (u n) := fun n => (hu_cnt n).to_subtype
    let t : ∀ n : ℕ, ↑(u n) → Set X :=
      fun n b => Metric.closedBall b.1.1 (4 * r n b.1)
    let rad : ℕ → ENNReal := fun n => ENNReal.ofReal (8 * δ n)
    have hrad_tendsto : Filter.Tendsto rad Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 8 * δ n) Filter.atTop (nhds 0) := by
        simpa [δ, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 8
      have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
    have ht_diam : ∀ᶠ n in Filter.atTop, ∀ b : u n, Metric.ediam (t n b) ≤ rad n := by
      refine Filter.Eventually.of_forall fun n b => ?_
      have h1 : Metric.ediam (t n b) ≤ ENNReal.ofReal (2 * (4 * r n b.1)) :=
        hediam_cb b.1.1 (4 * r n b.1)
      have h2 : 2 * (4 * r n b.1) ≤ 8 * δ n := by linarith [(hr_prop n b.1).2.1]
      exact h1.trans (ENNReal.ofReal_le_ofReal h2)
    have ht_cov : ∀ᶠ n in Filter.atTop, E ⊆ ⋃ b : u n, t n b := by
      refine Filter.Eventually.of_forall fun n x hx => ?_
      obtain ⟨b, hb_mem, hb_sub⟩ := hu_cov n ⟨x, hx⟩
      refine Set.mem_iUnion.mpr ⟨⟨b, hb_mem⟩, hb_sub ?_⟩
      exact Metric.mem_closedBall_self (le_of_lt (hr_prop n ⟨x, hx⟩).1)
    have hlim := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum
      s E rad hrad_tendsto t ht_diam ht_cov
    have hbound : ∀ n : ℕ,
        (∑' b : u n, Metric.ediam (t n b) ^ s) ≤
          ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal ε := by
      intro n
      have hterm : ∀ b : u n,
          Metric.ediam (t n b) ^ s ≤
            ENNReal.ofReal ((8 : ℝ) ^ s / c) * μ n (Metric.closedBall b.1.1 (r n b.1)) := by
        intro b
        have hr_pos := (hr_prop n b.1).1
        have hdiam : Metric.ediam (t n b) ≤ ENNReal.ofReal (8 * r n b.1) := by
          have h1 := hediam_cb b.1.1 (4 * r n b.1)
          simpa [t, show (2 : ℝ) * (4 * r n b.1) = 8 * r n b.1 by ring] using h1
        have hpow : Metric.ediam (t n b) ^ s ≤ ENNReal.ofReal (8 * r n b.1) ^ s :=
          ENNReal.rpow_le_rpow hdiam (le_of_lt hs)
        have heq1 : ENNReal.ofReal (8 * r n b.1) ^ s = ENNReal.ofReal ((8 * r n b.1) ^ s) := by
          rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
        have heq2 : (8 * r n b.1) ^ s = ((8 : ℝ) ^ s / c) * (c * (r n b.1) ^ s) := by
          rw [Real.mul_rpow (by positivity) (le_of_lt hr_pos), ← mul_assoc,
            div_mul_cancel₀ _ hc_pos.ne']
        have heq3 : ENNReal.ofReal ((8 * r n b.1) ^ s) =
            ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal (c * (r n b.1) ^ s) := by
          rw [heq2, ENNReal.ofReal_mul (by positivity)]
        calc Metric.ediam (t n b) ^ s
            ≤ ENNReal.ofReal (8 * r n b.1) ^ s := hpow
          _ = ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal (c * (r n b.1) ^ s) := by
              rw [heq1, heq3]
          _ ≤ ENNReal.ofReal ((8 : ℝ) ^ s / c) * μ n (Metric.closedBall b.1.1 (r n b.1)) := by
              have hle_b := (hr_prop n b.1).2.2
              gcongr
      have hdisj_sub :
          Pairwise fun b1 b2 : u n =>
            Disjoint (Metric.closedBall b1.1.1 (r n b1.1)) (Metric.closedBall b2.1.1 (r n b2.1)) := by
        intro b1 b2 hne
        exact hu_disj n b1.2 b2.2 (fun h => hne (Subtype.ext h))
      have hmeas : ∀ b : u n, MeasurableSet (Metric.closedBall b.1.1 (r n b.1)) :=
        fun _ => Metric.isClosed_closedBall.measurableSet
      calc (∑' b : u n, Metric.ediam (t n b) ^ s)
          ≤ ∑' b : u n,
              ENNReal.ofReal ((8 : ℝ) ^ s / c) * μ n (Metric.closedBall b.1.1 (r n b.1)) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal ((8 : ℝ) ^ s / c) *
              ∑' b : u n, μ n (Metric.closedBall b.1.1 (r n b.1)) :=
            ENNReal.tsum_mul_left
        _ = ENNReal.ofReal ((8 : ℝ) ^ s / c) *
              μ n (⋃ b : u n, Metric.closedBall b.1.1 (r n b.1)) := by
            rw [measure_iUnion hdisj_sub hmeas]
        _ ≤ ENNReal.ofReal ((8 : ℝ) ^ s / c) * μ n Set.univ := by
            gcongr
            exact Set.subset_univ _
        _ ≤ ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal ε := by
            have hlt_n := le_of_lt (hμ_lt n)
            gcongr
    have hlim_le : Filter.liminf (fun n : ℕ => ∑' b : u n, Metric.ediam (t n b) ^ s) Filter.atTop ≤
        ENNReal.ofReal ((8 : ℝ) ^ s / c) * ENNReal.ofReal ε :=
      Filter.liminf_le_of_le (by isBoundedDefault) (fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound n))
    exact hlim.trans hlim_le
  have hK_pos : 0 < (8 : ℝ) ^ s / c := by positivity
  have hzero : μH[s] E ≤ 0 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    rw [zero_add]
    have hε_real : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have h1 := hle_eps ((ε : ℝ) / ((8 : ℝ) ^ s / c)) (div_pos hε_real hK_pos)
    rw [← ENNReal.ofReal_mul (le_of_lt hK_pos)] at h1
    have h2 : (8 : ℝ) ^ s / c * ((ε : ℝ) / ((8 : ℝ) ^ s / c)) = (ε : ℝ) :=
      mul_div_cancel₀ _ hK_pos.ne'
    rw [h2, ENNReal.ofReal_coe_nnreal] at h1
    exact h1
  exact le_antisymm hzero bot_le

private lemma dyadic_oscillation
    (n q s C r : ℝ) (hq : 0 < q) (hs : n - q < s) (hC : 0 < C) (hr : 0 < r)
    (hr_small : r ^ ((s - (n - q)) / q) <
      (1 - (2 : ℝ) ^ (-((s - (n - q)) / q))) / (2 * C ^ (1 / q)))
    (E : ℕ → ℝ) (hE_nonneg : ∀ k : ℕ, 0 ≤ E k)
    (hsum : Summable (fun k : ℕ => (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q)))
    (hlb : (1 / 2 : ℝ) ≤
      ∑' k : ℕ, (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q)) :
    ∃ k : ℕ, C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ s < E k := by
  by_contra hno
  have hle : ∀ k : ℕ, E k ≤ C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ s :=
    fun k => not_lt.mp fun hk => hno ⟨k, hk⟩
  set β : ℝ := (s - (n - q)) / q with hβ_def
  have hβ_pos : 0 < β := div_pos (sub_pos.mpr hs) hq
  have htwo_lt : (2 : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ_pos)
  have htwo_nonneg : 0 ≤ (2 : ℝ) ^ (-β) := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have hgeom_sum : Summable (fun k : ℕ => C ^ (1 / q) * r ^ β * ((2 : ℝ) ^ (-β)) ^ k) :=
    (summable_geometric_of_lt_one htwo_nonneg htwo_lt).mul_left _
  have hterm_le : ∀ k : ℕ,
      (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) ≤
        C ^ (1 / q) * r ^ β * ((2 : ℝ) ^ (-β)) ^ k := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    have hrk_pos : 0 < (2 : ℝ) ^ (-(k : ℤ)) * r := mul_pos h2k_pos hr
    have hdiv_nonneg : 0 ≤ E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q) :=
      div_nonneg (hE_nonneg k) (le_of_lt (Real.rpow_pos_of_pos hrk_pos _))
    have hdiv_le : E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q) ≤
        C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (s - (n - q)) := by
      have h1 : E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q) ≤
          (C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ s) / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q) :=
        div_le_div_of_nonneg_right (hle k) (le_of_lt (Real.rpow_pos_of_pos hrk_pos _))
      rwa [mul_div_assoc, ← Real.rpow_sub hrk_pos] at h1
    have hpow_le : (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) ≤
        (C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (s - (n - q))) ^ (1 / q) :=
      Real.rpow_le_rpow hdiv_nonneg hdiv_le (by positivity)
    have hrhs_eq : (C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (s - (n - q))) ^ (1 / q) =
        C ^ (1 / q) * r ^ β * ((2 : ℝ) ^ (-β)) ^ k := by
      rw [Real.mul_rpow (le_of_lt hC) (le_of_lt (Real.rpow_pos_of_pos hrk_pos _))]
      rw [← Real.rpow_mul (le_of_lt hrk_pos)]
      have hexp : (s - (n - q)) * (1 / q) = β := by rw [hβ_def]; ring
      rw [hexp, Real.mul_rpow (le_of_lt h2k_pos) (le_of_lt hr)]
      have h2eq : ((2 : ℝ) ^ (-(k : ℤ))) ^ β = ((2 : ℝ) ^ (-β)) ^ k := by
        rw [← Real.rpow_intCast (2 : ℝ) (-(k : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
      rw [h2eq]
      ring
    rwa [hrhs_eq] at hpow_le
  have htsum_le : (∑' k : ℕ, (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q)) ≤
      ∑' k : ℕ, C ^ (1 / q) * r ^ β * ((2 : ℝ) ^ (-β)) ^ k :=
    hsum.tsum_le_tsum hterm_le hgeom_sum
  have htsum_eq : (∑' k : ℕ, C ^ (1 / q) * r ^ β * ((2 : ℝ) ^ (-β)) ^ k) =
      C ^ (1 / q) * r ^ β * (1 - (2 : ℝ) ^ (-β))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one htwo_nonneg htwo_lt]
  have hCpow_pos : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC _
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-β) := sub_pos.mpr htwo_lt
  have hstrict : C ^ (1 / q) * r ^ β * (1 - (2 : ℝ) ^ (-β))⁻¹ < 1 / 2 := by
    have h1 : r ^ β * (2 * C ^ (1 / q)) < 1 - (2 : ℝ) ^ (-β) :=
      (lt_div_iff₀ (by positivity)).mp hr_small
    rw [← div_eq_mul_inv, div_lt_iff₀ hden_pos]
    linarith
  linarith

private lemma radial_q_capacity_annulus
    (n q r R : ℝ) (hq : 1 < q) (hqn : q < n) (hr : 0 < r) (hrR : r < R) :
    let α : ℝ := (n - q) / (q - 1)
    let D : ℝ := r ^ (-α) - R ^ (-α)
    let u' : ℝ → ℝ := fun t => -(α * t ^ (-α - 1)) / D
    0 < D ∧
    (∫ t in r..R, u' t) = -1 ∧
    (∫ t in r..R, |u' t| ^ q * t ^ (n - 1)) = α ^ (q - 1) * D ^ (-(q - 1)) ∧
    α ^ (q - 1) * r ^ (n - q) < α ^ (q - 1) * D ^ (-(q - 1)) := by
  intro α D u'
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hnq_pos : 0 < n - q := sub_pos.mpr hqn
  have hα_pos : 0 < α := div_pos hnq_pos hq1_pos
  have hR_pos : 0 < R := hr.trans hrR
  have hD_pos : 0 < D := by
    dsimp [D]
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr hrR (neg_lt_zero.mpr hα_pos))
  have hu'_int : (∫ t in r..R, u' t) = -1 := by
    have hderiv : ∀ t ∈ Set.uIcc r R,
        HasDerivAt (fun x : ℝ => x ^ (-α) / D) (u' t) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hrR)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ (-α)) ((-α) * t ^ (-α - 1)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      simpa only [u', neg_mul] using h1.div_const D
    have hcont : ContinuousOn u' (Set.uIcc r R) := by
      rw [Set.uIcc_of_le (le_of_lt hrR)]
      refine (((continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hr ht.1).ne').const_mul α).neg).div_const D
    have hint : IntervalIntegrable u' volume r R := hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hnum : R ^ (-α) / D - r ^ (-α) / D = -D / D := by
      dsimp [D]
      ring
    rw [hnum, neg_div, div_self hD_pos.ne']
  have henergy : (∫ t in r..R, |u' t| ^ q * t ^ (n - 1)) = α ^ (q - 1) * D ^ (-(q - 1)) := by
    have hcongr : Set.EqOn (fun t => |u' t| ^ q * t ^ (n - 1))
        (fun t => -(α ^ (q - 1) / D ^ (q - 1)) * u' t) (Set.uIcc r R) := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hrR)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hr ht.1
      have htr_pos : 0 < t ^ (-α - 1) := Real.rpow_pos_of_pos ht_pos _
      have habs : |u' t| = α * t ^ (-α - 1) / D := by
        dsimp [u']
        rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      dsimp only
      rw [habs, Real.div_rpow (by positivity) (le_of_lt hD_pos),
        Real.mul_rpow (le_of_lt hα_pos) (le_of_lt htr_pos),
        ← Real.rpow_mul (le_of_lt ht_pos)]
      have hmul_t : t ^ ((-α - 1) * q) * t ^ (n - 1) = t ^ (-α - 1) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        have hαq : α * (q - 1) = n - q := div_mul_cancel₀ (n - q) hq1_pos.ne'
        linarith
      have hα_mul : α ^ (q - 1) * α = α ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hα_pos, Real.rpow_one]
      have hD_mul : D ^ (q - 1) * D = D ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hD_pos, Real.rpow_one]
      dsimp [u']
      calc α ^ q * t ^ ((-α - 1) * q) / D ^ q * t ^ (n - 1)
          = (α ^ q / D ^ q) * (t ^ ((-α - 1) * q) * t ^ (n - 1)) := by ring
        _ = (α ^ q / D ^ q) * t ^ (-α - 1) := by rw [hmul_t]
        _ = ((α ^ (q - 1) * α) / (D ^ (q - 1) * D)) * t ^ (-α - 1) := by
            rw [hα_mul, hD_mul]
        _ = -(α ^ (q - 1) / D ^ (q - 1)) * (-(α * t ^ (-α - 1)) / D) := by
            rw [mul_div_mul_comm]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hu'_int]
    rw [Real.rpow_neg (le_of_lt hD_pos), div_eq_mul_inv]
    ring
  have hlb : α ^ (q - 1) * r ^ (n - q) < α ^ (q - 1) * D ^ (-(q - 1)) := by
    have hD_lt : D < r ^ (-α) := by
      dsimp [D]
      linarith [Real.rpow_pos_of_pos hR_pos (-α)]
    have hpow_lt : (r ^ (-α)) ^ (-(q - 1)) < D ^ (-(q - 1)) :=
      Real.rpow_lt_rpow_of_neg hD_pos hD_lt (neg_lt_zero.mpr hq1_pos)
    have hreq : (r ^ (-α)) ^ (-(q - 1)) = r ^ (n - q) := by
      rw [← Real.rpow_mul (le_of_lt hr)]
      congr 1
      rw [neg_mul_neg]
      exact div_mul_cancel₀ (n - q) hq1_pos.ne'
    rw [hreq] at hpow_lt
    exact mul_lt_mul_of_pos_left hpow_lt (Real.rpow_pos_of_pos hα_pos _)
  exact ⟨hD_pos, hu'_int, henergy, hlb⟩

theorem OMA.solution : type_of% @OMA.S_mo_186349.main := by
  refine ⟨⟨fun X _ _ _ _ E s hs hcov => vitali_hausdorff_zero X E s hs hcov, ?_⟩,
    fun n q s C r hq hs hC hr hr_small E hE hsum hlb =>
      dyadic_oscillation n q s C r hq hs hC hr hr_small E hE hsum hlb,
    fun n q r R hq hqn hr hrR => radial_q_capacity_annulus n q r R hq hqn hr hrR⟩
  intro X _ _ _ _ E d hcov
  refine dimH_le fun s hs_top => ?_
  by_contra hnot
  have hds : d < s := by
    exact_mod_cast lt_of_not_ge hnot
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_lt d.coe_nonneg (NNReal.coe_lt_coe.mpr hds)
  have hzero : μH[(s : ℝ)] E = 0 := vitali_hausdorff_zero X E (s : ℝ) hs_pos (hcov s hds)
  rw [hzero] at hs_top
  exact ENNReal.zero_ne_top hs_top
