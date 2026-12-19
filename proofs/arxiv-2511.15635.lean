import OMAStatements.S_arxiv_2511_15635

open Filter Set Asymptotics
open scoped Topology BigOperators

namespace OMA.S_arxiv_2511_15635

/-- A convergent reciprocal sum would bound the Dirichlet series along the real axis. -/
private theorem not_summable_reciprocals {P : Set ℕ} {α : ℝ}
    (h : IsRegularOfDensity P α) : ¬ Summable (fun q : P => ((q : ℕ) : ℝ)⁻¹) := by
  obtain ⟨hα, hprime, θ, U, hU, hhalf, hθ, hseries⟩ := h
  intro hsum
  have hθcont : ContinuousAt θ (1 : ℂ) :=
    (hθ.continuousOn 1 (hhalf (by simp))).continuousAt (hU.mem_nhds (hhalf (by simp)))
  have hpath : Tendsto (fun t : ℝ => 1 + (t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    exact (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ)) 0 by fun_prop).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by simp)
  have hrem : Tendsto (fun t : ℝ => (θ (1 + (t : ℂ))).re) (𝓝[>] 0) (𝓝 (θ 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hθcont.tendsto.comp hpath)
  have hlog : Tendsto (fun t : ℝ => α * (-Real.log t)) (𝓝[>] 0) atTop := by
    simpa only [mul_comm α] using
      (tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero).atTop_mul_const hα
  have hlim := hlog.atTop_add hrem
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlarge⟩ := (hpos.and (hlim.eventually_gt_atTop
    (∑' q : P, ((q : ℕ) : ℝ)⁻¹))).exists
  let term (q : P) : ℝ := ((q : ℕ) : ℝ) ^ (-(1 + t))
  have hle (q : P) : term q ≤ ((q : ℕ) : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (hprime q q.2).one_lt.le)
      (by linarith)
  have hterm : Summable term :=
    hsum.of_nonneg_of_le (fun q => Real.rpow_nonneg (Nat.cast_nonneg _) _) hle
  have hbound := Summable.tsum_le_tsum hle hterm hsum
  have heq := hseries (1 + (t : ℂ)) (by simpa using ht)
  have hcast (q : P) : (term q : ℂ) = ((q : ℕ) : ℂ) ^ (-(1 + (t : ℂ))) := by
    dsimp only [term]
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  simp_rw [← hcast, ← Complex.ofReal_tsum] at heq
  have hsub : 1 + (t : ℂ) - 1 = (t : ℂ) := by ring
  rw [hsub, ← Complex.ofReal_one, ← Complex.ofReal_div,
    ← Complex.ofReal_log (by positivity : 0 ≤ 1 / t), Real.log_div one_ne_zero ht.ne',
    Real.log_one, zero_sub, ← Complex.ofReal_mul] at heq
  have hreal := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.add_re] at hreal
  exact (not_lt_of_ge (hreal.symm.trans_le hbound)) hlarge

/-- The leading terms give asymptotic bounds for the quotient of consecutive degrees. -/
private theorem eventual_ratio_bounds (f g : Polynomial ℝ) (hf : f.Monic) (hg : g.Monic)
    (hd : g.natDegree = f.natDegree + 1) :
    ∀ᶠ x : ℝ in atTop, x⁻¹ / 2 ≤ f.eval x / g.eval x ∧ f.eval x / g.eval x ≤ 1 := by
  have hnum := (Polynomial.X * f).isEquivalent_atTop_lead
  rw [(Polynomial.monic_X.mul hf).leadingCoeff, Polynomial.natDegree_X_mul hf.ne_zero,
    ← hd] at hnum
  simp only [one_mul, Polynomial.eval_mul, Polynomial.eval_X] at hnum
  have hden := g.isEquivalent_atTop_lead
  simp only [hg.leadingCoeff, one_mul] at hden
  have hequiv : (fun x : ℝ => x * f.eval x / g.eval x) ~[atTop] (fun _ => (1 : ℝ)) := by
    have hquot : (fun x : ℝ => x * f.eval x / g.eval x) ~[atTop]
        (fun x : ℝ => x ^ g.natDegree / x ^ g.natDegree) := by
      exact hnum.div hden
    refine hquot.congr_right ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
    exact div_self (pow_ne_zero _ hx)
  have hlim := hequiv.symm.tendsto_nhds (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_order.mp hlim).1 (1 / 2) (by norm_num),
    (tendsto_order.mp hlim).2 2 (by norm_num)] with x hx hlo hhi
  have hxpos : 0 < x := by linarith
  rw [mul_div_assoc] at hlo hhi
  constructor
  · rw [inv_eq_one_div, div_div, div_le_iff₀ (by positivity)]
    linarith
  · exact (mul_le_mul_iff_right₀ hxpos).mp (by linarith)

end OMA.S_arxiv_2511_15635

open OMA.S_arxiv_2511_15635

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_15635.main := by
  intro p hp hregular f g hf hg hdegree _hdenom
  obtain ⟨α, _, hα⟩ := hregular
  have hsum : ¬ Summable (fun i : ℕ => (p i : ℝ)⁻¹) := by
    intro hs
    exact not_summable_reciprocals hα ((Equiv.ofInjective p hp).summable_iff.mp hs)
  have hptop : Tendsto (fun i : ℕ => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp.nat_tendsto_atTop
  let a (i : ℕ) : ℝ := f.eval (p i : ℝ) / g.eval (p i : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hptop.eventually
    (eventual_ratio_bounds f g hf hg hdegree))
  have htail (i : ℕ) : (p (i + N) : ℝ)⁻¹ / 2 ≤ a (i + N) ∧ a (i + N) ≤ 1 :=
    hN (i + N) (by omega)
  have hnonneg (i : ℕ) : 0 ≤ a (i + N) := (by positivity : 0 ≤ (p (i + N) : ℝ)⁻¹ / 2)
    |>.trans (htail i).1
  have hdiverges : ¬ Summable (fun i : ℕ => a (i + N)) := by
    intro hs
    have hle (i : ℕ) : (p (i + N) : ℝ)⁻¹ ≤ 2 * a (i + N) := by linarith [(htail i).1]
    exact hsum ((summable_nat_add_iff N).mp
      ((hs.mul_left 2).of_nonneg_of_le (fun _ => by positivity) hle))
  have hpartial := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hdiverges
  have hexp : Tendsto (fun k : ℕ => Real.exp (-(∑ i ∈ Finset.range k, a (i + N))))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hpartial)
  have hprod : Tendsto (fun k : ℕ => ∏ i ∈ Finset.range k, (1 - a (i + N))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp ?_ ?_
    · intro k
      exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (htail i).2
    · intro k
      -- adapted from `scoreRowKernel_le_exp` in proofs/LennonPittel.lennon_pittel_conjecture.R3.H1.lean
      dsimp only
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (htail i).2)
        (fun i _ => Real.one_sub_le_exp_neg _)
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  change Tendsto (fun k : ℕ => ∏ i ∈ Finset.range (k + N), (1 - a i)) atTop (𝓝 0)
  have hsplit (k : ℕ) : (∏ i ∈ Finset.range (k + N), (1 - a i)) =
      (∏ i ∈ Finset.range N, (1 - a i)) * ∏ i ∈ Finset.range k, (1 - a (i + N)) := by
    rw [Nat.add_comm k N, Finset.prod_range_add]
    simp only [Nat.add_comm N]
  simpa only [hsplit, mul_zero] using
    (tendsto_const_nhds (x := ∏ i ∈ Finset.range N, (1 - a i))).mul hprod
