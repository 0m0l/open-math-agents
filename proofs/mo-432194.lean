import OMAStatements.S_mo_432194

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_432194

private theorem eventually_pos : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), 0 < ε :=
  eventually_mem_nhdsWithin

/-- Passing the supporting inequalities through the limit traps the optimizing
expectations between the left and right secants of the limiting pressure. -/
private theorem convergence_from_support {V : ℝ → ℝ → ℝ} {P : ℝ → ℝ} {a : ℝ → ℝ}
    {d : ℝ} (hV : ∀ t, Tendsto (fun ε => V ε t) (𝓝[>] (0 : ℝ)) (𝓝 (P t)))
    (hs : ∀ t, ∀ᶠ ε in (𝓝[>] (0 : ℝ)), V ε 1 + (t - 1) * a ε ≤ V ε t)
    (hd : HasDerivAt P d 1) : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  have secant (t : ℝ) (ht : t ≠ 1) :
      Tendsto (fun ε => (V ε t - V ε 1) / (t - 1)) (𝓝[>] (0 : ℝ)) (𝓝 (slope P 1 t)) := by
    rw [slope_def_field]
    exact ((hV t).sub (hV 1)).div_const _
  have hl := hd.tendsto_slope.mono_left
    (nhdsWithin_mono 1 (show Iio (1 : ℝ) ⊆ {1}ᶜ from fun _ hx => ne_of_lt hx))
  have hr := hd.tendsto_slope.mono_left
    (nhdsWithin_mono 1 (show Ioi (1 : ℝ) ⊆ {1}ᶜ from fun _ hx => ne_of_gt hx))
  apply tendsto_order.2
  constructor
  · intro l hld
    obtain ⟨t, htt, hlt⟩ :=
      ((eventually_mem_nhdsWithin (s := Iio (1 : ℝ))).and ((tendsto_order.1 hl).1 l hld)).exists
    have ht : t < 1 := htt
    filter_upwards [(tendsto_order.1 (secant t ht.ne)).1 l hlt, hs t] with ε hlo hε
    apply hlo.trans_le
    exact (div_le_iff_of_neg (sub_neg.mpr ht)).2 (by linarith)
  · intro u hdu
    obtain ⟨t, htt, htu⟩ :=
      ((eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))).and ((tendsto_order.1 hr).2 u hdu)).exists
    have ht : 1 < t := htt
    filter_upwards [(tendsto_order.1 (secant t (ne_of_gt ht))).2 u htu, hs t] with ε hhi hε
    apply lt_of_le_of_lt _ hhi
    exact (le_div_iff₀ (sub_pos.mpr ht)).2 (by linarith)

private theorem prove_general : generalAnswer := by
  intro Ω _ ν μ f I hbounded _ _ hDV hLP hopt
  let V (ε t : ℝ) := logMoment (ν ε) f ε t
  let P := limitingPressure f I
  let a (ε : ℝ) := expectation f (μ ε)
  let c (ε : ℝ) := cost (ν ε) (μ ε) ε
  have hvalue : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), a ε - c ε = V ε 1 := by
    filter_upwards [eventually_pos] with ε hε
    simpa [objective, a, c, V] using (hopt ε hε).2
  have hs (t : ℝ) : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), V ε 1 + (t - 1) * a ε ≤ V ε t := by
    filter_upwards [eventually_pos, hvalue] with ε hε hv
    have hbound := (hDV ε hε t).2
      (mem_range_self ⟨μ ε, (hopt ε hε).1⟩)
    change t * a ε - c ε ≤ V ε t at hbound
    linarith
  have hcost (m : ℝ) : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 m) ↔
      Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (m - P 1)) := by
    constructor
    · intro ha
      apply (ha.sub (hLP 1)).congr'
      filter_upwards [hvalue] with ε hv
      show a ε - V ε 1 = c ε
      linarith
    · intro hc
      have hh := (hLP 1).add hc
      change Tendsto (fun ε => V ε 1 + c ε) (𝓝[>] (0 : ℝ)) (𝓝 (P 1 + (m - P 1))) at hh
      rw [show P 1 + (m - P 1) = m by ring] at hh
      apply hh.congr'
      filter_upwards [hvalue] with ε hv
      show V ε 1 + c ε = a ε
      linarith
  refine ⟨?_, hcost, ?_, ?_⟩
  · intro t
    apply (hLP t).congr'
    filter_upwards [eventually_pos] with ε hε
    exact (hDV ε hε t).csSup_eq.symm
  · intro m hm t
    exact le_of_tendsto_of_tendsto
      ((hLP 1).add (tendsto_const_nhds.mul hm)) (hLP t) (hs t)
  · intro x hx hmax hd
    have hpoint (t : ℝ) : P 1 + (t - 1) * f x ≤ P t := by
      obtain ⟨C, hC⟩ := hbounded.exists_norm_le
      have hB : BddAbove (range (fun y : {y // I y ≠ ⊤} => t * f y - (I y).toReal)) := by
        refine ⟨|t| * C, ?_⟩
        rintro _ ⟨y, rfl⟩
        have hy : |f y| ≤ C := by simpa only [Real.norm_eq_abs] using hC (f y) (mem_range_self y.val)
        calc
          t * f y - (I y).toReal ≤ t * f y := sub_le_self _ ENNReal.toReal_nonneg
          _ ≤ |t * f y| := le_abs_self _
          _ = |t| * |f y| := abs_mul _ _
          _ ≤ |t| * C := mul_le_mul_of_nonneg_left hy (abs_nonneg t)
      calc
        P 1 + (t - 1) * f x = t * f x - (I x).toReal := by
          change limitingPressure f I 1 + _ = _
          rw [← hmax]
          ring
        _ ≤ P t := le_csSup hB ⟨⟨x, hx⟩, rfl⟩
    have hp : Tendsto (fun _ : ℝ => f x) (𝓝[>] (0 : ℝ)) (𝓝 (deriv P 1)) :=
      convergence_from_support (V := fun _ t => P t) (fun _ => tendsto_const_nhds)
        (fun t => Eventually.of_forall (fun _ => hpoint t)) hd.hasDerivAt
    have heq : deriv P 1 = f x := tendsto_nhds_unique hp tendsto_const_nhds
    have ha := convergence_from_support hLP hs hd.hasDerivAt
    change Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 (deriv P 1)) at ha
    rw [heq] at ha
    have hc := (hcost (f x)).1 ha
    change Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 (f x - limitingPressure f I 1)) at hc
    rw [← hmax, sub_sub_cancel] at hc
    exact ⟨ha, hc⟩

private noncomputable def normalizer (ε : ℝ) : ℝ := 1 + Real.exp (-1 / ε)

private theorem normalizer_pos (ε : ℝ) : 0 < normalizer ε := by
  unfold normalizer
  positivity

private theorem reference_false (ε : ℝ) : 1 - referenceMass ε = 1 / normalizer ε := by
  change 1 - Real.exp (-1 / ε) / normalizer ε = 1 / normalizer ε
  field_simp [(normalizer_pos ε).ne']
  unfold normalizer
  ring

private theorem reference_mem (ε : ℝ) : referenceMass ε ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · exact div_pos (Real.exp_pos _) (normalizer_pos ε)
  · have h := div_pos one_pos (normalizer_pos ε)
    rw [← reference_false] at h
    linarith

private theorem kl_half_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ binaryKL p (1 / 2) := by
  obtain ⟨hp₀, hp₁⟩ := hp
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  have logbound (u : ℝ) (hu : 0 < u) : u - 1 / 2 ≤ u * Real.log (u / (1 / 2)) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hu)
    have heq : Real.log ((1 / 2) / u) = - Real.log (u / (1 / 2)) := by
      rw [Real.log_div (by norm_num : (1 / 2 : ℝ) ≠ 0) hu.ne',
        Real.log_div hu.ne' (by norm_num : (1 / 2 : ℝ) ≠ 0)]
      ring
    rw [heq] at h
    have hm := mul_le_mul_of_nonneg_left h hu.le
    have hc : u * ((1 / 2) / u - 1) = 1 / 2 - u := by
      rw [mul_sub, mul_one, mul_comm u, div_mul_cancel₀ _ hu.ne']
    rw [hc, mul_neg] at hm
    linarith
  have ha := logbound (1 - p) hq
  have hb := logbound p hp₀
  unfold binaryKL
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  linarith

private theorem score_eq {ε p : ℝ} (he : 0 < ε) (hp : p ∈ Ioo (0 : ℝ) 1) :
    binaryScore ε p = ε * (Real.log 2 - Real.log (normalizer ε) - binaryKL p (1 / 2)) := by
  obtain ⟨hp₀, hp₁⟩ := hp
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  have hz := (normalizer_pos ε).ne'
  have h₀ : Real.log ((1 - p) / (1 - referenceMass ε)) =
      Real.log (1 - p) + Real.log (normalizer ε) := by
    rw [reference_false, Real.log_div hq.ne' (div_ne_zero one_ne_zero hz),
      Real.log_div one_ne_zero hz, Real.log_one]
    ring
  have h₁ : Real.log (p / referenceMass ε) =
      Real.log p + Real.log (normalizer ε) + 1 / ε := by
    change Real.log (p / (Real.exp (-1 / ε) / normalizer ε)) = _
    rw [Real.log_div hp₀.ne' (div_ne_zero (Real.exp_ne_zero _) hz),
      Real.log_div (Real.exp_ne_zero _) hz, Real.log_exp]
    ring
  have half_log (u : ℝ) (hu : u ≠ 0) : Real.log (u / (1 / 2)) = Real.log u + Real.log 2 := by
    rw [Real.log_div hu (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div, Real.log_inv]
    ring
  unfold binaryScore binaryKL binaryExpectation
  simp only [binaryRate, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add]
  rw [h₀, h₁, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, half_log (1 - p) hq.ne', half_log p hp₀.ne']
  field_simp [he.ne']
  ring

private noncomputable def logSum (ε a b : ℝ) : ℝ :=
  ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))

private theorem pressure_eq (ε : ℝ) (g : Bool → ℝ) :
    binaryPressure ε g = logSum ε (g false) (g true - 1) - logSum ε 0 (-1) := by
  have hz := (normalizer_pos ε).ne'
  have hsum : 0 < Real.exp (g false / ε) + Real.exp ((g true - 1) / ε) := by positivity
  have hm : binaryExpectation (referenceMass ε) (fun x => Real.exp (g x / ε)) =
      (Real.exp (g false / ε) + Real.exp ((g true - 1) / ε)) / normalizer ε := by
    unfold binaryExpectation
    rw [reference_false]
    change 1 / normalizer ε * Real.exp (g false / ε) +
      (Real.exp (-1 / ε) / normalizer ε) * Real.exp (g true / ε) = _
    have hexp : Real.exp (-1 / ε) * Real.exp (g true / ε) = Real.exp ((g true - 1) / ε) := by
      rw [← Real.exp_add, sub_div]
      congr 1
      ring
    field_simp [hz]
    rw [neg_div] at hexp
    rw [hexp]
  unfold binaryPressure logSum
  rw [hm, Real.log_div hsum.ne' hz, zero_div, Real.exp_zero]
  change ε * (_ - Real.log (normalizer ε)) = ε * _ - ε * Real.log (normalizer ε)
  ring

private theorem logSum_bounds {ε : ℝ} (he : 0 < ε) (a b : ℝ) :
    max a b ≤ logSum ε a b ∧ logSum ε a b ≤ max a b + ε * Real.log 2 := by
  let m := max a b
  have hlo : Real.exp (m / ε) ≤ Real.exp (a / ε) + Real.exp (b / ε) := by
    dsimp [m]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.exp_pos (a / ε)]
    · rw [max_eq_left hba]
      linarith [Real.exp_pos (b / ε)]
  have ha := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) he.le)
  have hb := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) he.le)
  have hhi : Real.exp (a / ε) + Real.exp (b / ε) ≤ 2 * Real.exp (m / ε) := by
    change _ ≤ 2 * Real.exp (max a b / ε)
    linarith
  have hlo' := (Real.log_le_log (Real.exp_pos _) hlo)
  have hhi' := Real.log_le_log (by positivity) hhi
  rw [Real.log_exp] at hlo'
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hhi'
  have hm : ε * (m / ε) = m := by field_simp [he.ne']
  constructor
  · simpa only [hm, logSum] using mul_le_mul_of_nonneg_left hlo' he.le
  · simpa only [mul_add, hm, add_comm, logSum] using mul_le_mul_of_nonneg_left hhi' he.le

private theorem logSum_limit (a b : ℝ) :
    Tendsto (fun ε => logSum ε a b) (𝓝[>] (0 : ℝ)) (𝓝 (max a b)) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hhi : Tendsto (fun ε : ℝ => max a b + ε * Real.log 2) (𝓝[>] (0 : ℝ)) (𝓝 (max a b)) := by
    simpa using tendsto_const_nhds.add (ht.mul_const (Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
  · filter_upwards [eventually_pos] with ε he using (logSum_bounds he a b).1
  · filter_upwards [eventually_pos] with ε he using (logSum_bounds he a b).2

private theorem binary_laplace (g : Bool → ℝ) :
    Tendsto (fun ε => binaryPressure ε g) (𝓝[>] (0 : ℝ))
      (𝓝 (max (g false - binaryRate false) (g true - binaryRate true))) := by
  simp only [binaryRate, Bool.false_eq_true, ↓reduceIte, sub_zero]
  have h := (logSum_limit (g false) (g true - 1)).sub (logSum_limit 0 (-1))
  norm_num at h
  exact h.congr (fun ε => (pressure_eq ε g).symm)

private theorem half_in : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

private theorem kl_half_self : binaryKL (1 / 2) (1 / 2) = 0 := by
  norm_num [binaryKL]

private theorem optimal_value {ε : ℝ} (he : 0 < ε) :
    binaryScore ε (1 / 2) = binaryPressure ε binaryRate := by
  rw [score_eq he half_in, kl_half_self, sub_zero, pressure_eq]
  norm_num [binaryRate, logSum, normalizer, ← mul_sub]

private theorem prove_counterexample : counterexample := by
  have hmean : binaryExpectation (1 / 2) binaryRate = 1 / 2 := by
    norm_num [binaryExpectation, binaryRate]
  have hlim : Tendsto (fun ε => binaryPressure ε binaryRate) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using binary_laplace binaryRate
  have hcost : Tendsto (fun ε => ε * binaryKL (1 / 2) (referenceMass ε))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    have h : Tendsto (fun ε => 1 / 2 - binaryPressure ε binaryRate) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub hlim
    apply h.congr'
    filter_upwards [eventually_pos] with ε he
    rw [← optimal_value he, binaryScore, hmean, sub_sub_cancel]
  refine ⟨?_, binary_laplace, hmean, hcost, ?_⟩
  · intro ε he
    refine ⟨reference_mem ε, ?_, optimal_value he⟩
    constructor
    · exact ⟨⟨1 / 2, half_in⟩, rfl⟩
    · rintro _ ⟨p, rfl⟩
      change binaryScore ε (p : ℝ) ≤ binaryScore ε (1 / 2)
      rw [score_eq he p.property, score_eq he half_in, kl_half_self]
      have hp := kl_half_nonneg p.property
      exact mul_le_mul_of_nonneg_left (by linarith) he.le
  · intro x
    refine ⟨by simp, ?_, ?_⟩
    · intro h
      have hh := tendsto_nhds_unique h
        (show Tendsto (fun _ : ℝ => binaryExpectation (1 / 2) binaryRate) (𝓝[>] (0 : ℝ))
          (𝓝 (binaryExpectation (1 / 2) binaryRate)) from tendsto_const_nhds)
      rw [hmean] at hh
      cases x <;> norm_num [binaryRate] at hh
    · intro h
      have hh := tendsto_nhds_unique h hcost
      cases x <;> norm_num [binaryRate] at hh

end OMA.S_mo_432194

theorem OMA.solution : type_of% @OMA.S_mo_432194.main :=
  ⟨OMA.S_mo_432194.prove_general, OMA.S_mo_432194.prove_counterexample⟩
