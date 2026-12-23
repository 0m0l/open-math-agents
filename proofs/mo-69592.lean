import OMAStatements.S_mo_69592
import Mathlib

-- Problem: mo-69592
-- Upstream: https://mathoverflow.net/questions/69592
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory
namespace OMA.Aux_mo_69592

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
  (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

omit [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]] in
lemma small (x : ℤ_[p]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

lemma mean : (∫ x : ℤ_[p], ‖x‖ ∂μ) = (p : ℝ) / (p + 1 : ℝ) := by
  let I := ∫ x : ℤ_[p], ‖x‖ ∂μ
  let F (i : ZMod p) (x y : ℤ_[p]) := ‖(i.val + (p : ℤ_[p]) * y) + x‖
  have hi (i : ZMod p) : Integrable (Function.uncurry (F i)) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    unfold Function.uncurry F
    fun_prop
  have hav (i : ZMod p) : (∫ x, ∫ y, F i x y ∂μ ∂μ) = I := by
    rw [integral_integral_swap (hi i)]
    unfold F
    simp_rw [integral_add_left_eq_self (μ := μ) (fun x : ℤ_[p] => ‖x‖)]
    simp [I]
  have hval (x : ℤ_[p]) (i : ZMod p) :
      (∫ y, F i x y ∂μ) = 1 + if i = -PadicInt.toZMod x then (p : ℝ)⁻¹ * I - 1 else 0 := by
    have hz : PadicInt.toZMod ((i.val : ℤ_[p]) + x) = i + PadicInt.toZMod x := by simp
    split_ifs with h
    · obtain ⟨z, hz'⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp
        ((small _).mpr (hz.trans (eq_neg_iff_add_eq_zero.mp h)))
      have e (y : ℤ_[p]) : F i x y = (p : ℝ)⁻¹ * ‖z + y‖ := by
        unfold F
        rw [show (i.val : ℤ_[p]) + p * y + x = (p : ℤ_[p]) * (z + y) by
              rw [mul_add, ← hz']; ring, norm_mul, PadicInt.norm_p]
      simp_rw [e]
      rw [integral_const_mul, integral_add_left_eq_self (fun x : ℤ_[p] => ‖x‖)]
      unfold I
      ring
    · have e (y : ℤ_[p]) : F i x y = 1 := by
        apply le_antisymm (PadicInt.norm_le_one _)
        apply le_of_not_gt
        rw [small]
        simpa [eq_neg_iff_add_eq_zero] using h
      simp [e]
  have hs (x : ℤ_[p]) : (∑ i : ZMod p, ∫ y, F i x y ∂μ) =
      (p : ℝ) + ((p : ℝ)⁻¹ * I - 1) := by
    simp [hval, Finset.sum_add_distrib, ZMod.card]
  have he := integral_finsetSum (μ := μ) Finset.univ
    (f := fun i x => ∫ y, F i x y ∂μ) (fun i _ => (hi i).integral_prod_left)
  simp only [hs, hav, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul] at he
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  change I = _
  field_simp at he ⊢
  apply mul_left_cancel₀ (ne_of_gt (sub_pos.mpr hp'))
  linarith

lemma quadratic (h : p ≠ 2) :
    (∫ x : ℤ_[p], ‖x ^ 2 - 1‖ ∂μ) = ((p : ℝ) - 1) / (p + 1 : ℝ) := by
  have two : ¬ ‖(2 : ℤ_[p])‖ < 1 := by
    have nd : ¬ p ∣ 2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)
    simpa using (PadicInt.norm_int_lt_one_iff_dvd (p := p) 2).not.mpr
      (by exact_mod_cast nd)
  have e (x : ℤ_[p]) : ‖x ^ 2 - 1‖ = ‖-1 + x‖ + ‖1 + x‖ - 1 := by
    rw [show x ^ 2 - 1 = (-1 + x) * (1 + x) by ring, norm_mul]
    rcases (PadicInt.norm_le_one (-1 + x)).eq_or_lt with a | a
    · rw [a]; ring
    have b : ‖1 + x‖ = 1 := by
      refine (PadicInt.norm_le_one _).eq_or_lt.resolve_right fun b => two ?_
      rw [show (2 : ℤ_[p]) = (1 + x) + -(-1 + x) by ring]
      exact PadicInt.norm_lt_one_add b (by rwa [norm_neg])
    rw [b]; ring
  have hi (a : ℤ_[p]) : Integrable (fun x => ‖a + x‖) μ :=
    (continuous_const.add continuous_id).norm.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [e]
  rw [integral_sub (show Integrable (fun x => ‖-1 + x‖ + ‖1 + x‖) μ from (hi (-1)).add (hi 1)) (integrable_const _), integral_add (hi _) (hi _),
    integral_add_left_eq_self (fun x : ℤ_[p] => ‖x‖),
    integral_add_left_eq_self (fun x : ℤ_[p] => ‖x‖), mean μ]
  simp
  field_simp
  ring

end OMA.Aux_mo_69592

theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  refine ⟨?_, fun p _ h _ _ μ _ _ => OMA.Aux_mo_69592.quadratic μ h, ?_, ?_, by norm_num⟩
  · intro f
    let P (p : ℕ) (r : ℝ) := ∃ (_ : Fact p.Prime) (_ : MeasurableSpace ℤ_[p])
      (_ : BorelSpace ℤ_[p]) (μ : Measure ℤ_[p]) (_ : μ.IsAddHaarMeasure)
      (_ : IsProbabilityMeasure μ), (∫ x : ℤ_[p], Polynomial.aeval ‖x‖ f ∂μ) = r
    classical
    let r (p : ℕ) := if h : ∃ v, P p v then Classical.choose h else 0
    let c := (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f
    refine ⟨fun t => if t < 2 then c else r ⌊t⌋₊, ?_, ?_⟩
    · intro p hp m b μ hm hμ
      have h : ∃ v, P p v := ⟨_, hp, m, b, μ, hm, hμ, rfl⟩
      dsimp only
      rw [if_neg (show ¬ (p : ℝ) < 2 from not_lt.mpr (by exact_mod_cast hp.out.two_le)), Nat.floor_natCast]
      have hr : P p (r p) := by
        unfold r
        rw [dif_pos h]
        exact Classical.choose_spec h
      obtain ⟨hp', m', b', ν, hn, hν, he⟩ := hr
      have em : m' = m := b'.measurable_eq.trans b.measurable_eq.symm
      subst m'
      rw [Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure μ ν]
      exact he
    · apply (tendsto_const_nhds (x := c)).congr'
      filter_upwards [gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with t ht
      exact (if_pos ht).symm
  · have hc : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 := by fun_prop (disch := norm_num)
    simpa using hc.tendsto
  · have he : (∫ x in (-1 : ℝ)..1, |x ^ 2 - 1|) = ∫ x in (-1 : ℝ)..1, 1 - x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      change |x ^ 2 - 1| = 1 - x ^ 2
      rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
      ring
    rw [he, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _), integral_pow, intervalIntegral.integral_const]
    norm_num
